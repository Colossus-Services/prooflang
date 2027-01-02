// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// ProofLang IR terms (`doc/ir_spec.md` §2).
///
/// Representation: *locally nameless*. Bound variables inside a closed term
/// are de Bruijn indices ([IrBVar]); while the elaborator works under a
/// binder it uses named free variables ([IrFVar]) and abstracts them back to
/// indices when the binder is closed. Substituting a closed value therefore
/// never needs index shifting (see `ir_ops.dart`).
///
/// Equality is structural and ignores display names and spans, so
/// alpha-equivalent terms are equal (invariant I4) and provenance never
/// affects identity (invariant I5).
library;

import 'package:collection/collection.dart';
import 'package:meta/meta.dart';

import '../source/source_file.dart';

/// Deep, not shallow: some terms' [IrTerm.props] contain lists (a match's
/// arms, a set literal's elements), which must compare element-wise rather
/// than by identity.
const DeepCollectionEquality _listEquality = DeepCollectionEquality();

/// A universe level. Edition 1 only produces concrete levels, but the shape
/// matches Lean's `Level` so the importer can be lossless (type_system §5).
@immutable
sealed class IrLevel {
  const IrLevel();

  /// The concrete value of this level, or null if it mentions a parameter.
  int? get concrete;

  static const IrLevel zero = LevelNat(0);
  static const IrLevel one = LevelNat(1);

  /// The larger of two levels, folding concrete ones, and since 0.73.0 a
  /// side already among the other's `max` operands: `max(max(1, u+1),
  /// u+1)` is `max(1, u+1)` (a Π over `α: Type(u)` into `Sort(max(1,
  /// u+1))`, `DecidableRel`'s, met as the extern's declared sort).
  static IrLevel max(IrLevel a, IrLevel b) {
    final ca = a.concrete, cb = b.concrete;
    if (ca != null && cb != null) return LevelNat(ca > cb ? ca : cb);
    if (a == b) return a;
    if (_maxOperands(a).contains(b)) return a;
    if (_maxOperands(b).contains(a)) return b;
    return LevelMax(a, b);
  }

  /// Whether [a] and [b] are the same level at every value of their
  /// parameters (since 0.73.0 up to the order and grouping of `max`
  /// operands: `max(max(1, v), u)` is `max(max(1, u), v)`, a Π's sort
  /// computed binder by binder against the one Lean declares
  /// (`DecidableRel`'s); since 0.142.0 exactly, by [normal]: `max(u, v) +
  /// 1` is `max(u + 1, v + 1)`). For the unifier.
  static bool equivalent(IrLevel a, IrLevel b) =>
      a == b || a.normal == b.normal;

  /// The one spelling of this level among its equals (since 0.142.0): its
  /// parameters, each at its largest offset, in the order of their names,
  /// after a number none of them reaches, as `max(3, max(u + 1, v))`. Every
  /// level is such a `max`, and two equal at every value of their
  /// parameters have the same one. For [equivalent] and the hash of a
  /// constant's levels.
  IrLevel get normal {
    final (:number, :offsets) = _summands;
    final names = offsets.keys.toList()..sort();
    final operands = [
      // `u + k` is at least `k`.
      if (offsets.values.every((k) => k < number)) LevelNat(number),
      for (final name in names) _plus(LevelParam(name), offsets[name]!),
    ];
    return operands.reversed.reduce((tail, l) => LevelMax(l, tail));
  }

  /// This level less [n], or null when it is not `l + n` for a level `l`:
  /// `max(u + 1, 2)` less 1 is `max(u, 1)`, and `u` less 1 is none (it may
  /// be 0). Since 0.142.0, for the unifier's `?u + n = l`.
  IrLevel? minus(int n) {
    final (:number, :offsets) = _summands;
    if (offsets.values.any((k) => k < n)) return null;
    // A number the parameters outgrow (`max(0, u + 1)`) says nothing.
    final outgrown = offsets.values.any((k) => k >= number);
    if (!outgrown && number < n) return null;
    return [
      if (!outgrown) LevelNat(number - n),
      for (final MapEntry(key: name, value: k) in offsets.entries)
        _plus(LevelParam(name), k - n),
    ].reduce(IrLevel.max);
  }

  /// The parameters this level mentions (since 0.142.0).
  Set<String> get parameters => _summands.offsets.keys.toSet();

  /// This level with each parameter [of] gives a value for replaced (since
  /// 0.142.0). For `substituteLevels`.
  IrLevel replacing(IrLevel? Function(String parameter) of) => switch (this) {
    LevelNat() => this,
    LevelParam(:final name) => of(name) ?? this,
    LevelSucc(of: final l) => l.replacing(of).succ(),
    LevelMax(:final a, :final b) => max(a.replacing(of), b.replacing(of)),
  };

  /// This level as the largest of [number] and of each parameter plus its
  /// offset. For [normal], [minus] and [parameters].
  ({int number, Map<String, int> offsets}) get _summands => switch (this) {
    LevelNat(:final value) => (number: value, offsets: const {}),
    LevelParam(:final name) => (number: 0, offsets: {name: 0}),
    LevelSucc(:final of) => switch (of._summands) {
      (:final number, :final offsets) => (
        number: number + 1,
        offsets: {for (final e in offsets.entries) e.key: e.value + 1},
      ),
    },
    LevelMax(:final a, :final b) => switch ((a._summands, b._summands)) {
      (final x, final y) => (
        number: x.number > y.number ? x.number : y.number,
        offsets: {
          ...x.offsets,
          for (final MapEntry(key: name, value: k) in y.offsets.entries)
            name: switch (x.offsets[name]) {
              final j? when j > k => j,
              _ => k,
            },
        },
      ),
    },
  };

  /// [l] plus [n]. For [normal] and [minus].
  static IrLevel _plus(IrLevel l, int n) {
    var result = l;
    for (var i = 0; i < n; i++) {
      result = result.succ();
    }
    return result;
  }

  /// [l]'s operands as a nested `max` (itself when it is none). For [max].
  static Set<IrLevel> _maxOperands(IrLevel l) => switch (l) {
    LevelMax(:final a, :final b) => {..._maxOperands(a), ..._maxOperands(b)},
    _ => {l},
  };

  IrLevel succ() {
    final c = concrete;
    return c != null ? LevelNat(c + 1) : LevelSucc(this);
  }
}

final class LevelNat extends IrLevel {
  final int value;

  const LevelNat(this.value);

  @override
  int? get concrete => value;

  @override
  bool operator ==(Object other) => other is LevelNat && other.value == value;

  @override
  int get hashCode => value.hashCode;

  @override
  String toString() => '$value';
}

final class LevelSucc extends IrLevel {
  final IrLevel of;

  const LevelSucc(this.of);

  @override
  int? get concrete => null;

  @override
  bool operator ==(Object other) => other is LevelSucc && other.of == of;

  @override
  int get hashCode => Object.hash('succ', of);

  @override
  String toString() => '($of+1)';
}

final class LevelMax extends IrLevel {
  final IrLevel a;
  final IrLevel b;

  const LevelMax(this.a, this.b);

  @override
  int? get concrete => null;

  @override
  bool operator ==(Object other) =>
      other is LevelMax && other.a == a && other.b == b;

  @override
  int get hashCode => Object.hash('max', a, b);

  @override
  String toString() => 'max($a, $b)';
}

final class LevelParam extends IrLevel {
  final String name;

  const LevelParam(this.name);

  @override
  int? get concrete => null;

  @override
  bool operator ==(Object other) => other is LevelParam && other.name == name;

  @override
  int get hashCode => name.hashCode;

  @override
  String toString() => name;
}

/// A reference to a declared constant: a std prelude entry (module
/// [stdModule]) or a user declaration (`Foundations.Sets` + `Disjoint`).
@immutable
final class ConstRef {
  static const stdModule = 'std';

  final String module;
  final String name;

  const ConstRef(this.module, this.name);

  const ConstRef.std(this.name) : module = stdModule;

  bool get isStd => module == stdModule;

  String get qualified => '$module.$name';

  @override
  bool operator ==(Object other) =>
      other is ConstRef && other.module == module && other.name == name;

  @override
  int get hashCode => Object.hash(module, name);

  @override
  String toString() => qualified;
}

/// How a binder's argument is supplied (Lean's `BinderInfo`).
enum BinderInfo {
  explicit,

  /// `{α : Type}` — inferred from other arguments.
  implicit,

  /// `[Group G]` — found by typeclass search (in Lean).
  instance,

  /// `⦃x : α⦄` — inferred once an explicit argument after it is given
  /// (since 0.77.0, `∀ ⦃x: α⦄:`). Stored by name (`ir_spec.md`), so
  /// appending it changes no existing hash or serialization.
  strictImplicit,
}

/// A binder: display name, type and how its argument is passed. The name is
/// for printing only and is excluded from equality.
@immutable
final class IrBinder {
  final String name;
  final IrTerm type;
  final BinderInfo info;

  const IrBinder(this.name, this.type, {this.info = BinderInfo.explicit});

  IrBinder withType(IrTerm newType) => IrBinder(name, newType, info: info);

  @override
  bool operator ==(Object other) =>
      other is IrBinder && other.info == info && other.type == type;

  @override
  int get hashCode => Object.hash(info, type);
}

/// Base of all terms. [span] is provenance only (excluded from equality).
@immutable
sealed class IrTerm {
  final SourceSpan? span;

  const IrTerm({this.span});

  /// The term's content for equality and hashing: excludes names and spans.
  List<Object?> get props;

  /// Whether some metavariable ([IrMVar]) is in this term (since 0.149.0, as
  /// the next two: [_contentsOf], cheap to ask for any term).
  bool get holdsMVar => _contentsOf(this) & _mvarBit != 0;

  /// Whether some free variable ([IrFVar]) is in this term.
  bool get holdsFVar => _contentsOf(this) & _fvarBit != 0;

  /// Whether some universe level that is not a number is in this term, in a sort
  /// or stated for a constant (since 0.160.0): what `mapLevels` may change.
  bool get holdsLevel => _contentsOf(this) & _levelBit != 0;

  /// Whether some part of this term is a λ applied to an argument (since
  /// 0.160.0): what `betaReduce` reduces.
  bool get holdsRedex => _contentsOf(this) & _redexBit != 0;

  /// One more than the greatest index of this term's loose bound variables, 0
  /// where it has none: under this many binders or more, all are bound.
  int get looseBound => _contentsOf(this) >> _looseShift;

  @override
  bool operator ==(Object other) =>
      identical(this, other) ||
      (other is IrTerm &&
          other.runtimeType == runtimeType &&
          _listEquality.equals(props, other.props));

  @override
  int get hashCode => Object.hash(runtimeType, _listEquality.hash(props));
}

/// The parts of a [_contentsOf] value: four flags, and [IrTerm.looseBound]
/// above them.
const _mvarBit = 1;
const _fvarBit = 2;
const _levelBit = 4;
const _redexBit = 8;
const _flagBits = _mvarBit | _fvarBit | _levelBit | _redexBit;
const _looseShift = 4;

/// What [term] holds: whether a metavariable and a free variable are in it, and
/// how far its loose bound variables reach, packed in one number
/// ([_mvarBit], [_fvarBit], [_looseShift]). An application stores its own
/// ([IrApp._contents]), so this visits no deeper than the first ones. For
/// [IrTerm]'s getters.
int _contentsOf(IrTerm term) => switch (term) {
  IrApp() => term._contents,
  IrBVar(:final index) => (index + 1) << _looseShift,
  IrMVar() => _mvarBit,
  IrFVar() => _fvarBit,
  IrSort(:final level) => level.concrete == null ? _levelBit : 0,
  IrConst(:final levels) => levels.isEmpty ? 0 : _levelBit,
  IrHole() || IrStrLit() || IrBoolProp() => 0,
  IrLam(:final binder, :final body) ||
  IrPi(:final binder, :final body) ||
  IrSigma(
    :final binder,
    :final body,
  ) => _joined(_contentsOf(binder.type), _outside(_contentsOf(body))),
  IrNatLit(:final type) || IrDecLit(:final type) => _contentsOf(type),
  IrProj(:final target) => _contentsOf(target),
  IrIte(:final condition, :final thenBranch, :final elseBranch) => _joined(
    _contentsOf(condition),
    _joined(_contentsOf(thenBranch), _contentsOf(elseBranch)),
  ),
  IrMatch(:final scrutinees, :final arms, :final resultType) => _joined(
    _contentsOfAll(scrutinees),
    _joined(
      arms.fold(0, (all, arm) => _joined(all, _contentsOfArm(arm))),
      _contentsOf(resultType),
    ),
  ),
  IrQuant(:final binder, :final bound, body: final body) ||
  IrSetOf(:final binder, :final bound, predicate: final body) => _joined(
    _contentsOf(binder.type),
    _joined(
      bound == null ? 0 : _contentsOf(bound),
      _outside(_contentsOf(body)),
    ),
  ),
  IrBinary(:final left, :final right, :final at) => _joined(
    _joined(_contentsOf(left), _contentsOf(right)),
    at == null ? 0 : _contentsOf(at),
  ),
  IrUnary(:final operand) => _contentsOf(operand),
  IrSetLit(:final elementType, :final elements) => _joined(
    _contentsOf(elementType),
    _contentsOfAll(elements),
  ),
  IrTuple(:final elements) => _contentsOfAll(elements),
  IrCoe(:final term, :final targetType) => _joined(
    _contentsOf(term),
    _contentsOf(targetType),
  ),
};

/// What two terms with the contents [a] and [b] hold together. For
/// [_contentsOf].
int _joined(int a, int b) {
  final reach = a > b ? a : b;
  return (reach & ~_flagBits) | ((a | b) & _flagBits);
}

/// [contents], of a term under [binders] binders, seen from outside them. For
/// [_contentsOf].
int _outside(int contents, [int binders = 1]) {
  final loose = (contents >> _looseShift) - binders;
  return (contents & _flagBits) | ((loose < 0 ? 0 : loose) << _looseShift);
}

/// What the terms of [terms] hold together. For [_contentsOf].
int _contentsOfAll(List<IrTerm> terms) =>
    terms.fold(0, (all, t) => _joined(all, _contentsOf(t)));

/// What [arm] holds, seen from outside its pattern variables, each of which is
/// bound over the types of those after it. For [_contentsOf].
int _contentsOfArm(IrMatchArm arm) {
  final count = arm.vars.length;
  var all = _outside(
    _joined(_contentsOfAll(arm.patterns), _contentsOf(arm.body)),
    count,
  );
  for (var i = 0; i < count; i++) {
    all = _joined(all, _outside(_contentsOf(arm.vars[i].type), i));
  }
  return all;
}

/// `Sort u`: `Prop` is `Sort 0`, `Type` is `Sort 1`.
final class IrSort extends IrTerm {
  final IrLevel level;

  const IrSort(this.level, {super.span});

  static const prop = IrSort(IrLevel.zero);
  static const type = IrSort(IrLevel.one);

  bool get isProp => level.concrete == 0;

  @override
  List<Object?> get props => [level];
}

/// A bound variable: de Bruijn [index] (0 = innermost binder).
final class IrBVar extends IrTerm {
  final int index;
  final String name;

  const IrBVar(this.index, this.name, {super.span});

  @override
  List<Object?> get props => [index];
}

/// A free variable of the elaborator's local context, compared by [id].
final class IrFVar extends IrTerm {
  final int id;
  final String name;

  const IrFVar(this.id, this.name, {super.span});

  @override
  List<Object?> get props => [id];
}

/// A metavariable: an unknown the type checker solves by unification. None
/// remain in an elaborated module (invariant: see `IrValidator`).
final class IrMVar extends IrTerm {
  final int id;

  const IrMVar(this.id, {super.span});

  @override
  List<Object?> get props => [id];
}

/// An explicit `_`: something the Dart checker could not determine and
/// deliberately leaves to Lean's elaborator (`doc/type_system.md` §1).
final class IrHole extends IrTerm {
  const IrHole({super.span});

  @override
  List<Object?> get props => const [];
}

final class IrConst extends IrTerm {
  final ConstRef ref;

  /// The universe levels stated for it, `Cardinal.{u}` (since 0.142.0), one
  /// for each of the extern's (`IrExtern.levelParams`); empty where none is
  /// stated, and Lean infers them.
  final List<IrLevel> levels;

  const IrConst(this.ref, {this.levels = const [], super.span});

  @override
  List<Object?> get props => [ref, levels];
}

/// Curried application `fn arg`.
final class IrApp extends IrTerm {
  final IrTerm fn;
  final IrTerm arg;

  const IrApp(this.fn, this.arg, {super.span});

  /// The same term, which keeps what it holds (since 0.149.0): for the
  /// functions that build most terms (`transformTerm`, `mkApps`). Terms are
  /// mostly applications, and what is asked of one is most often whether it
  /// holds any variable to replace.
  factory IrApp.indexed(IrTerm fn, IrTerm arg, {SourceSpan? span}) =
      _IndexedApp;

  /// What this application holds ([_contentsOf]), asked of its parts each time.
  int get _contents => _joinedApp(fn, _contentsOf(fn), _contentsOf(arg));

  /// This application's hash where it is known without being computed.
  int? get _hashKnown => null;

  @override
  List<Object?> get props => [fn, arg];

  @override
  int get hashCode => Object.hash(IrApp, fn, arg);

  @override
  bool operator ==(Object other) {
    if (identical(this, other)) return true;
    if (other is! IrApp) return false;
    final hash = _hashKnown;
    final otherHash = other._hashKnown;
    if (hash != null && otherHash != null && hash != otherHash) return false;
    return fn == other.fn && arg == other.arg;
  }
}

/// What an application of [fn] holds, its parts holding [ofFn] and [ofArg]. For
/// [IrApp]'s.
int _joinedApp(IrTerm fn, int ofFn, int ofArg) =>
    _joined(ofFn, ofArg) | (fn is IrLam ? _redexBit : 0);

/// An application that keeps what it holds and its hash ([IrApp.indexed]), which
/// a class with a `const` constructor cannot. Equal as [IrApp]s are; only what
/// is already told of it changes, never what it is.
// ignore: must_be_immutable
final class _IndexedApp extends IrApp {
  _IndexedApp(super.fn, super.arg, {super.span})
    : _contents = _joinedApp(fn, _contentsOf(fn), _contentsOf(arg));

  /// Told once when it is built. Lean's `Expr` keeps the same.
  @override
  final int _contents;

  /// This application's hash, kept once asked for (since 0.160.0; in 0.159.0
  /// computed for every one built): two of another hash are two terms, without
  /// a look inside, and one may be the key of a cache.
  int? _hashResolved;

  @override
  int? get _hashKnown => _hashResolved;

  // The same hash, kept, so `==` stays [IrApp]'s.
  @override
  // ignore: hash_and_equals
  int get hashCode => _hashResolved ??= Object.hash(IrApp, fn, arg);

  /// One term with [IrApp]'s, which what compares two by their type reads so.
  @override
  Type get runtimeType => IrApp;
}

final class IrLam extends IrTerm {
  final IrBinder binder;
  final IrTerm body;

  const IrLam(this.binder, this.body, {super.span});

  @override
  List<Object?> get props => [binder, body];
}

/// Dependent function type `(x : A) → B`; non-dependent when [body] does not
/// mention bound variable 0.
final class IrPi extends IrTerm {
  final IrBinder binder;
  final IrTerm body;

  const IrPi(this.binder, this.body, {super.span});

  @override
  List<Object?> get props => [binder, body];
}

/// Dependent pair type `(x : A) × B`.
final class IrSigma extends IrTerm {
  final IrBinder binder;
  final IrTerm body;

  const IrSigma(this.binder, this.body, {super.span});

  @override
  List<Object?> get props => [binder, body];
}

/// A natural-number literal elaborated at [type] (`OfNat` in Lean).
final class IrNatLit extends IrTerm {
  final BigInt value;
  final IrTerm type;

  const IrNatLit(this.value, this.type, {super.span});

  @override
  List<Object?> get props => [value, type];
}

/// A decimal literal kept exactly as written, at [type].
final class IrDecLit extends IrTerm {
  final String text;
  final IrTerm type;

  const IrDecLit(this.text, this.type, {super.span});

  @override
  List<Object?> get props => [text, type];
}

final class IrStrLit extends IrTerm {
  final String value;

  const IrStrLit(this.value, {super.span});

  @override
  List<Object?> get props => [value];
}

/// Projection of [field] out of [target], whose type is [structure].
final class IrProj extends IrTerm {
  final ConstRef structure;
  final String field;
  final IrTerm target;

  const IrProj(this.structure, this.field, this.target, {super.span});

  @override
  List<Object?> get props => [structure, field, target];
}

final class IrIte extends IrTerm {
  final IrTerm condition;
  final IrTerm thenBranch;
  final IrTerm elseBranch;

  const IrIte(this.condition, this.thenBranch, this.elseBranch, {super.span});

  @override
  List<Object?> get props => [condition, thenBranch, elseBranch];
}

/// One arm of an [IrMatch]. [vars] are the pattern variables, bound (in
/// order) over [patterns] and [body]: the last variable is BVar 0.
@immutable
final class IrMatchArm {
  final List<IrBinder> vars;
  final List<IrTerm> patterns;
  final IrTerm body;

  IrMatchArm(List<IrBinder> vars, List<IrTerm> patterns, this.body)
    : vars = List.unmodifiable(vars),
      patterns = List.unmodifiable(patterns);

  @override
  bool operator ==(Object other) =>
      other is IrMatchArm &&
      _listEquality.equals(vars, other.vars) &&
      _listEquality.equals(patterns, other.patterns) &&
      other.body == body;

  @override
  int get hashCode =>
      Object.hash(_listEquality.hash(vars), _listEquality.hash(patterns), body);
}

final class IrMatch extends IrTerm {
  final List<IrTerm> scrutinees;
  final List<IrMatchArm> arms;

  /// The type of every arm's body.
  final IrTerm resultType;

  IrMatch(
    List<IrTerm> scrutinees,
    List<IrMatchArm> arms,
    this.resultType, {
    super.span,
  }) : scrutinees = List.unmodifiable(scrutinees),
       arms = List.unmodifiable(arms);

  @override
  List<Object?> get props => [scrutinees, arms, resultType];
}

enum IrQuantKind {
  forall('∀'),
  exists('∃'),
  existsUnique('∃!');

  final String symbol;

  const IrQuantKind(this.symbol);
}

/// A quantified proposition. When [bound] is set, the quantifier ranges over
/// that set (`∀ x ∈ S, P`); [bound] lives *outside* the binder (it cannot
/// mention the bound variable).
final class IrQuant extends IrTerm {
  final IrQuantKind kind;
  final IrBinder binder;
  final IrTerm? bound;
  final IrTerm body;

  const IrQuant(this.kind, this.binder, this.bound, this.body, {super.span});

  @override
  List<Object?> get props => [kind, binder, bound, body];
}

/// Binary operators. Logic and relations produce propositions; arithmetic,
/// set and function operators produce values; [prod] builds a type.
enum IrBinaryOp {
  and('∧', IrOpClass.logic),
  or('∨', IrOpClass.logic),
  implies('→', IrOpClass.logic),
  iff('↔', IrOpClass.logic),
  eq('=', IrOpClass.relation),
  ne('≠', IrOpClass.relation),
  lt('<', IrOpClass.relation),
  le('≤', IrOpClass.relation),
  gt('>', IrOpClass.relation),
  ge('≥', IrOpClass.relation),
  mem('∈', IrOpClass.relation),
  notMem('∉', IrOpClass.relation),
  subset('⊆', IrOpClass.relation),
  dvd('∣', IrOpClass.relation),
  add('+', IrOpClass.arithmetic),
  sub('-', IrOpClass.arithmetic),
  mul('*', IrOpClass.arithmetic),
  div('/', IrOpClass.arithmetic),
  mod('%', IrOpClass.arithmetic),
  pow('^', IrOpClass.arithmetic),
  union('∪', IrOpClass.set),
  inter('∩', IrOpClass.set),
  setMinus('\\', IrOpClass.set),
  compose('∘', IrOpClass.function),
  prod('×', IrOpClass.type);

  final String symbol;
  final IrOpClass opClass;

  const IrBinaryOp(this.symbol, this.opClass);

  /// Whether this is an order relation, `<`, `≤`, `>` or `≥`: reversed at
  /// `OrderDual`, so kept with its type ([IrBinary.at], since 0.115.0).
  bool get isOrder => this == lt || this == le || this == gt || this == ge;
}

enum IrOpClass { logic, relation, arithmetic, set, function, type }

final class IrBinary extends IrTerm {
  final IrBinaryOp op;
  final IrTerm left;
  final IrTerm right;

  /// The type an order relation (`≤`, `<`, `≥`, `>`) compares its operands
  /// at, where known (since 0.115.0): Lean's `@LE.le α _ a b` keeps its
  /// `α`, and the order at `OrderDual(α)` is the reverse of the one at `α`,
  /// though the checker unfolds the one type to the other. A relation
  /// substituted into (`h: (x: α) → (y: α) → x ≤ y` applied to `a, b:
  /// OrderDual(α)`) keeps the parameter's `α` here, where its operands'
  /// own types say `OrderDual(α)`: the unifier compares two relations'
  /// [at]s ([Unifier]'s order-dual shape), and the elaborator refuses a
  /// relation Lean would read at another type than its [at] (the
  /// elaborator's `_checkOrderRelations`). Null for other operators, and
  /// where no type was recorded (a relation the native layer or a proof
  /// plan builds): then the operands' types are read, as before.
  ///
  /// Not part of [props], nor of the semantic hash: Lean's term states the
  /// type through the operands and its instance argument, which the
  /// relation's meaning already depends on, and a relation built without
  /// an [at] must still equal one elaborated with it.
  final IrTerm? at;

  const IrBinary(this.op, this.left, this.right, {this.at, super.span});

  @override
  List<Object?> get props => [op, left, right];
}

enum IrUnaryOp {
  not('¬'),
  neg('-'),
  abs('|·|');

  final String symbol;

  const IrUnaryOp(this.symbol);
}

final class IrUnary extends IrTerm {
  final IrUnaryOp op;
  final IrTerm operand;

  const IrUnary(this.op, this.operand, {super.span});

  @override
  List<Object?> get props => [op, operand];
}

/// `{x : α | P}` or, with [bound], `{x ∈ S | P}`.
final class IrSetOf extends IrTerm {
  final IrBinder binder;
  final IrTerm? bound;
  final IrTerm predicate;

  const IrSetOf(this.binder, this.bound, this.predicate, {super.span});

  @override
  List<Object?> get props => [binder, bound, predicate];
}

/// `{a, b, …}` of element type [elementType].
final class IrSetLit extends IrTerm {
  final IrTerm elementType;
  final List<IrTerm> elements;

  IrSetLit(this.elementType, List<IrTerm> elements, {super.span})
    : elements = List.unmodifiable(elements);

  @override
  List<Object?> get props => [elementType, elements];
}

/// `(a, b, …)`: right-nested pairs.
final class IrTuple extends IrTerm {
  final List<IrTerm> elements;

  IrTuple(List<IrTerm> elements, {super.span})
    : elements = List.unmodifiable(elements);

  @override
  List<Object?> get props => [elements];
}

/// A numeric coercion `↑term : targetType`: inserted along ℕ → ℤ → ℚ → ℝ → ℂ,
/// or, since 0.136.0, ascribed from ℕ or ℤ to a type with a cast from it
/// (`(n: R)` at a ring). It is Lean's `Nat.cast` or `Int.cast` by the type of
/// [term]; the instance is left to search.
final class IrCoe extends IrTerm {
  final IrTerm term;
  final IrTerm targetType;

  const IrCoe(this.term, this.targetType, {super.span});

  @override
  List<Object?> get props => [term, targetType];
}

/// The propositions `True` and `False`.
final class IrBoolProp extends IrTerm {
  final bool value;

  const IrBoolProp(this.value, {super.span});

  @override
  List<Object?> get props => [value];
}
