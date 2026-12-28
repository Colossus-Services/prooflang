// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:typed_data';

import 'package:crypto/crypto.dart';

import 'ir_decl.dart';
import 'ir_ops.dart';
import 'ir_term.dart';

/// Canonical form and semantic hashing (`doc/semantic_model.md` §5).
///
/// The canonical form erases what does not change meaning:
/// - the context/∀ split: a context `[x : T, h : P] ⊢ Q` becomes `∀ x : T, P → Q`
/// - bound-variable names (already de Bruijn indices; display names are
///   never encoded)
/// - definitional sugar: `∀ x ∈ S, P` ↦ `∀ x, x ∈ S → P`, and
///   `∃ x ∈ S, P` ↦ `∃ x, x ∈ S ∧ P` (Mathlib's own unfolding)
/// - `≠` ↦ `¬ =`, `∉` ↦ `¬ ∈`, `a > b` ↦ `b < a`, `a ≥ b` ↦ `b ≤ a`
/// - η (since 0.69.0, in the hash: [_Writer.term]): `λ x ↦ f(x)` ↦ `f`
///
/// It deliberately normalizes nothing further: `a + b` and `b + a` are
/// different statements, because their equality is a theorem, not an
/// identity.
abstract final class Canonical {
  /// Hoists a telescope into the statement: variables and instances become
  /// `∀`, hypotheses become `→` (or `∀` if something later depends on the
  /// hypothesis itself).
  static IrTerm closeTelescope(List<IrContextEntry> entries, IrTerm body) {
    var result = body;
    for (final entry in entries.reversed) {
      // Only an explicit hypothesis is an implication: an implicit one
      // (`{h: P}`, or Lean's `∀ {h : P}, Q` read back as a parameter) keeps
      // its binder kind, as `∀ {h: P}: Q` written in the statement does
      // (since 0.77.0, when binder kinds became part of the meaning).
      if (entry.kind == ContextKind.hypothesis &&
          entry.binder.info == BinderInfo.explicit &&
          !hasLooseBVar(result, 0)) {
        result = IrBinary(
          IrBinaryOp.implies,
          entry.binder.type,
          shiftLooseBVars(result, -1),
        );
      } else {
        result = IrQuant(IrQuantKind.forall, entry.binder, null, result);
      }
    }
    return result;
  }

  /// The canonical form of [term] (bottom-up rewrite).
  static IrTerm term(IrTerm term) {
    final withCanonicalChildren = transformTerm(
      term,
      (t, depth) => identical(t, term) ? null : Canonical.term(t),
    );
    return _rewriteTop(withCanonicalChildren);
  }

  static final _bvar0 = const IrBVar(0, 'x');

  static IrTerm _rewriteTop(IrTerm t) {
    switch (t) {
      case IrQuant(
        :final kind,
        :final binder,
        bound: final bound?,
        :final body,
      ):
        // The set moves from outside the binder to inside it: shift it.
        final mem = IrBinary(IrBinaryOp.mem, _bvar0, shiftLooseBVars(bound, 1));
        final joined = kind == IrQuantKind.forall
            ? IrBinary(IrBinaryOp.implies, mem, body)
            : IrBinary(IrBinaryOp.and, mem, body);
        return IrQuant(kind, binder, null, joined);
      case IrSetOf(:final binder, bound: final bound?, :final predicate):
        final mem = IrBinary(IrBinaryOp.mem, _bvar0, shiftLooseBVars(bound, 1));
        return IrSetOf(binder, null, IrBinary(IrBinaryOp.and, mem, predicate));
      case IrBinary(op: IrBinaryOp.ne, :final left, :final right):
        return IrUnary(IrUnaryOp.not, IrBinary(IrBinaryOp.eq, left, right));
      case IrBinary(op: IrBinaryOp.notMem, :final left, :final right):
        return IrUnary(IrUnaryOp.not, IrBinary(IrBinaryOp.mem, left, right));
      // Their type kept (since 0.115.0): `a > b` at `α` is `b < a` at `α`.
      case IrBinary(op: IrBinaryOp.gt, :final left, :final right, :final at):
        return IrBinary(IrBinaryOp.lt, right, left, at: at);
      case IrBinary(op: IrBinaryOp.ge, :final left, :final right, :final at):
        return IrBinary(IrBinaryOp.le, right, left, at: at);
      // `outParam(T)` is `T` (since 0.95.0): Lean's mark on a class's
      // output parameter, which tells instance search, not the meaning.
      // An extern class keeps it in its parameters' types; erased here,
      // no hash changes from it.
      case IrApp(fn: IrConst(:final ref), :final arg) when ref == _outParam:
        return arg;
      default:
        return t;
    }
  }

  /// The prelude's `outParam` (`Prelude.outParam.ref`), for [_rewriteTop];
  /// spelled here because the IR layer may not import the prelude's.
  static const _outParam = ConstRef.std('outParam');
}

/// Resolves a referenced constant to its identity string for hashing: a std
/// constant by its name, a user constant by its own semantic hash (so that
/// renaming a definition does not change the identity of what uses it).
typedef ConstIdentity = String Function(ConstRef ref);

/// Computes semantic hashes, written `pl2:<sha-256 hex>`. The prefix
/// versions the encoding: a change to the encoding itself (a tag, the
/// layout) must change the prefix. `pl2` since 0.69.0, when λs began to be
/// η-reduced (a term without an η-redex keeps its `pl1` digest); `pl1`
/// before. A change to what is canonicalized, where two meanings already
/// equal only begin to hash alike, keeps it (0.85.0's projections, 0.94.0's
/// parameter types, [_Writer.telescope], 0.148.0's β-reduction of an applied
/// λ): no hash of one meaning becomes
/// another's, so a stored record only goes stale and is verified again.
final class SemanticHasher {
  static const prefix = 'pl2:';

  final ConstIdentity identity;

  /// Projection externs (since 0.85.0): a projection applied to its
  /// constructor is hashed as its field ([projectionReduct]), as Lean's
  /// definitional equality has it and as the η-reduction is. Only an
  /// extern with a `projects` clause is one, and none existed before
  /// 0.85.0, so no earlier hash changes: the [prefix] stays. Null: none is.
  final ProjectionLookup? projectionOf;

  const SemanticHasher(this.identity, {this.projectionOf});

  String hashTerm(IrTerm term) => _digest((w) => w.term(Canonical.term(term)));

  /// Hash of a closed proposition under a context, e.g. an obligation goal.
  String hashSequent(List<IrContextEntry> context, IrTerm goal) =>
      hashTerm(Canonical.closeTelescope(context, goal));

  String hashDecl(IrDecl decl) => _digest((w) => _writeDecl(w, decl));

  /// The types the order relations of [decl] compare at ([IrBinary.at]), in
  /// the order the hash's encoding writes the relations; null where none
  /// was recorded (since 0.125.0). The hash leaves them out; two
  /// declarations of one hash have the same encoding, so their relations
  /// correspond one to one, in this order. For the import self-check
  /// (`OrderTypeCheck`).
  List<IrTerm?> orderTypesOfDecl(IrDecl decl) =>
      _orderTypes((w) => _writeDecl(w, decl));

  /// [orderTypesOfDecl], for a term ([hashTerm]'s encoding).
  List<IrTerm?> orderTypesOfTerm(IrTerm term) =>
      _orderTypes((w) => w.term(Canonical.term(term)));

  List<IrTerm?> _orderTypes(void Function(_Writer w) write) {
    final types = <IrTerm?>[];
    write(_Writer(identity, projectionOf, orderTypes: types));
    return types;
  }

  /// Writes [decl]'s encoding. For [hashDecl] and [orderTypesOfDecl].
  void _writeDecl(_Writer w, IrDecl decl) {
    switch (decl) {
      case IrTheorem(:final context, :final statement):
        w.tag(_Tag.declTheorem);
        w.term(Canonical.term(Canonical.closeTelescope(context, statement)));
      case IrAxiom(:final context, :final statement):
        w.tag(_Tag.declAxiom);
        w.term(Canonical.term(Canonical.closeTelescope(context, statement)));
      case IrLaw(:final params, :final statement):
        w.tag(_Tag.declLaw);
        w.term(Canonical.term(Canonical.closeTelescope(params, statement)));
      case IrDefinition(:final params, :final type, :final value):
        w.tag(_Tag.declDefinition);
        w.telescope(params);
        w.term(Canonical.term(type));
        w.term(Canonical.term(value));
      case IrStructure(
        :final params,
        :final parents,
        :final fields,
        :final isClass,
      ):
        w.tag(isClass ? _Tag.declClass : _Tag.declStructure);
        w.telescope(params);
        w.list(parents, (p) => w.term(Canonical.term(p)));
        // Field names are part of a structure's interface (projections are
        // by name), so unlike bound variables they are hashed.
        w.list(fields, (f) {
          w.string(f.name);
          w.string(f.kind.name);
          w.term(Canonical.term(f.type));
        });
      case IrInductive(:final params, :final constructors, :final type):
        // Constructor names are its interface (matched and applied by
        // name), so like structure field names they are hashed.
        w.tag(_Tag.declInductive);
        w.telescope(params);
        // A plain inductive's hash is unchanged by the indexed form.
        if (type != IrSort.type) {
          w.tag(_Tag.inductiveType);
          w.term(Canonical.term(type));
        }
        w.list(constructors, (c) {
          w.string(c.name);
          w.telescope(c.fields);
          if (c.result case final r?) {
            w.tag(_Tag.constructorResult);
            w.term(Canonical.term(r));
          }
        });
      case IrCoercion(:final function, :final source, :final target):
        w.tag(_Tag.declCoercion);
        w.term(Canonical.term(IrConst(function)));
        w.term(Canonical.term(source));
        w.term(Canonical.term(target));
      case IrExtern(:final params, :final type, :final leanName):
        // Identity is the Lean constant plus its declared type — not the
        // ProofLang name — so two externs naming `Nat.Prime` are one
        // constant, like any other renaming. Its unfolding (`value`, since
        // 0.65.0) is left out: a fact about that constant, which Lean
        // checks, not a part of what it is (and a bulk import may drop it
        // without changing any dependent's hash). Its projection (since
        // 0.85.0) likewise.
        w.tag(_Tag.declExtern);
        w.string(leanName);
        // Which of its levels a use states first (since 0.142.0); an extern
        // that declares none keeps its hash.
        if (decl case IrExtern(:final levelParams)
            when levelParams.isNotEmpty) {
          w.tag(_Tag.externLevels);
          w.list(levelParams, w.string);
        }
        w.telescope(params);
        w.term(Canonical.term(type));
      case IrInstance(:final target, :final fieldValues):
        w.tag(_Tag.declInstance);
        w.term(Canonical.term(target));
        w.list(fieldValues, (fv) {
          w.string(fv.$1);
          w.term(Canonical.term(fv.$2));
        });
    }
  }

  /// The hashes of the members of a mutual group [group] (since 0.53.0),
  /// in its order. A member's hash depends on every member, its own
  /// meaning being the group's: the members are hashed with a reference to
  /// one of them written as its position (`mutual:1`), not its name (so
  /// renaming one changes nothing), and each member's hash is the digest
  /// of all of theirs with its own position. [hashDecl] alone would give
  /// an earlier member's call to a later one the later one's *name* (its
  /// hash does not exist yet), so editing the later one would not change
  /// the earlier one's hash.
  List<String> hashGroup(List<IrDecl> group) {
    final position = {for (final (i, d) in group.indexed) d.ref: i};
    final inner = SemanticHasher(
      (r) => position.containsKey(r) ? 'mutual:${position[r]}' : identity(r),
      projectionOf: projectionOf,
    );
    final members = [for (final d in group) inner.hashDecl(d)].join('\n');
    return [
      for (var i = 0; i < group.length; i++)
        '$prefix${sha256.convert(utf8.encode('group\n$members\n$i'))}',
    ];
  }

  String _digest(void Function(_Writer w) write) {
    final w = _Writer(identity, projectionOf);
    write(w);
    return '$prefix${sha256.convert(w.bytes())}';
  }
}

/// Node tags of the canonical encoding. **Append-only**: never renumber or
/// reuse a value (`doc/ir_spec.md` §7); a change here changes every hash and
/// must bump [SemanticHasher.prefix].
abstract final class _Tag {
  static const sort = 1;
  static const bvar = 2;
  static const hole = 3;
  static const constant = 4;
  static const app = 5;
  static const lam = 6;
  static const pi = 7;
  static const sigma = 8;
  static const natLit = 9;
  static const decLit = 10;
  static const strLit = 11;
  static const proj = 12;
  static const ite = 13;
  static const match = 14;
  static const quant = 15;
  static const binary = 16;
  static const unary = 17;
  static const setOf = 18;
  static const setLit = 19;
  static const tuple = 20;
  static const coe = 21;
  static const boolProp = 22;
  static const levelNat = 23;
  static const levelSucc = 24;
  static const levelMax = 25;
  static const levelParam = 26;
  static const declTheorem = 40;
  static const declAxiom = 41;
  static const declLaw = 42;
  static const declDefinition = 43;
  static const declStructure = 44;
  static const declInstance = 45;
  static const declExtern = 46;

  /// A `class`: hashed like a structure under its own tag, because being
  /// found by instance search is part of its meaning.
  static const declClass = 47;
  static const declInductive = 48;

  /// An inductive's type after its parameters, when it is not `Type`.
  static const inductiveType = 49;

  /// A constructor's explicit result type (indexed families).
  static const constructorResult = 50;
  static const declCoercion = 51;

  /// A constant at stated universe levels (since 0.142.0). One with none
  /// stated keeps [constant], so no earlier hash changes.
  static const constantAtLevels = 52;

  /// An extern's declared universe parameters (since 0.142.0).
  static const externLevels = 53;
}

/// Deterministic binary pre-order writer: tags and lengths as unsigned
/// LEB128, strings as UTF-8 with a length prefix, enums by *name* (so
/// reordering an enum never changes a hash).
final class _Writer {
  final ConstIdentity identity;

  /// [SemanticHasher.projectionOf]: an application it reduces is written
  /// as its field ([term]).
  final ProjectionLookup? projectionOf;

  /// Where [term] adds each order relation's type as it writes the relation
  /// ([SemanticHasher.orderTypesOfDecl]), never written itself; null when
  /// only the encoding is wanted.
  final List<IrTerm?>? orderTypes;
  final BytesBuilder _out = BytesBuilder(copy: false);

  _Writer(this.identity, this.projectionOf, {this.orderTypes});

  List<int> bytes() => _out.takeBytes();

  void uint(int value) {
    assert(value >= 0);
    var v = value;
    while (true) {
      final byte = v & 0x7F;
      v >>= 7;
      if (v == 0) {
        _out.addByte(byte);
        return;
      }
      _out.addByte(byte | 0x80);
    }
  }

  void tag(int t) => uint(t);

  void string(String s) {
    final b = utf8.encode(s);
    uint(b.length);
    _out.add(b);
  }

  void list<T>(List<T> items, void Function(T) write) {
    uint(items.length);
    items.forEach(write);
  }

  void level(IrLevel l) {
    switch (l) {
      case LevelNat(:final value):
        tag(_Tag.levelNat);
        uint(value);
      case LevelSucc(:final of):
        tag(_Tag.levelSucc);
        level(of);
      case LevelMax(:final a, :final b):
        tag(_Tag.levelMax);
        level(a);
        level(b);
      case LevelParam(:final name):
        tag(_Tag.levelParam);
        string(name);
    }
  }

  void binder(IrBinder b) {
    string(b.info.name);
    term(b.type);
  }

  /// A declaration's parameters: each one's kind and binder, its type
  /// canonical ([Canonical.term]) since 0.94.0, as a theorem's context and
  /// every result type already were. Before, a definition's, structure's,
  /// inductive's or extern's parameter was hashed as written, so `∀ x ∈ s:
  /// p(x)` and its Lean form `∀ x: α: x ∈ s → p(x)` gave one meaning two
  /// hashes (`Equiv.Set.union'`'s premises). A canonical type is its own
  /// canonical form, so only a declaration with a parameter that was not
  /// canonical (a bounded `∀`, `>`, `≥`, `≠`, `∉`, …) changes its hash, and
  /// with it, its dependents' (a constant's identity is its hash); the
  /// prefix stays ([SemanticHasher]'s rule). (A binder inside a term needs
  /// nothing: the term is canonical.)
  void telescope(List<IrContextEntry> entries) {
    list(entries, (e) {
      string(e.kind.name);
      binder(e.binder.withType(Canonical.term(e.binder.type)));
    });
  }

  void optional(IrTerm? t) {
    if (t == null) {
      uint(0);
    } else {
      uint(1);
      term(t);
    }
  }

  /// [t] η-reduced: `λ x ↦ f(x)`, `x` not in `f`, is `f`; inner λs first,
  /// so `λ x y ↦ f(x, y)` is `f`. For [term]'s λs.
  static IrTerm _etaReduced(IrTerm t) {
    if (t is! IrLam) return t;
    final body = _etaReduced(t.body);
    if (body case IrApp(:final fn, arg: IrBVar(index: 0))
        when !hasLooseBVar(fn, 0)) {
      return shiftLooseBVars(fn, -1);
    }
    return identical(body, t.body) ? t : IrLam(t.binder, body, span: t.span);
  }

  /// Writes the application of [fn] to [arg] (tag, function, argument),
  /// the function's own applications likewise: the rest of a spine whose
  /// outermost application [term] checked for a projection redex already
  /// (a partial application of a projection is never one: it lacks the
  /// structure value, or the outermost application would have reduced).
  /// The encoding is [term]'s for an application, unchanged.
  void _spine(IrTerm fn, IrTerm arg) {
    tag(_Tag.app);
    if (fn is IrApp) {
      _spine(fn.fn, fn.arg);
    } else {
      term(fn);
    }
    term(arg);
  }

  void term(IrTerm t) {
    switch (t) {
      case IrSort(level: final l):
        tag(_Tag.sort);
        level(l);
      case IrBVar(:final index):
        tag(_Tag.bvar);
        uint(index);
      case IrFVar() || IrMVar():
        throw StateError(
          'cannot hash an open term (${t.runtimeType}); close it first',
        );
      case IrHole():
        tag(_Tag.hole);
      case IrConst(:final ref, :final levels):
        tag(levels.isEmpty ? _Tag.constant : _Tag.constantAtLevels);
        string(identity(ref));
        // Equal levels alike (`max(u, v)` and `max(v, u)`).
        if (levels.isNotEmpty) list(levels, (l) => level(l.normal));
      case IrApp(:final fn, :final arg):
        // A projection at its constructor is its field (since 0.85.0): no
        // tag of its own, so the redex and its field hash alike.
        // Checked once per spine, at its outermost application: the head is
        // found with no list built, so an application headed by anything
        // but a projection extern (nearly all) costs one walk down its
        // spine and one lookup; [_spine] writes the inner applications
        // without checking again.
        var head = fn;
        while (head is IrApp) {
          head = head.fn;
        }
        // β-reduced (since 0.148.0), as Lean's definitional equality has it:
        // the type of a morphism's map in a concrete category is `(λ X Y ↦
        // MonoidHom(X, Y))(X, X)` in Lean's term, and `MonoidHom(X, X)` read
        // back.
        if (head is IrLam) {
          term(betaReduce(t));
          return;
        }
        if (projectionOf case final lookup?) {
          if (head is IrConst && lookup(head.ref) != null) {
            if (projectionReduct(t, lookup) case final field?) {
              term(field);
              return;
            }
          }
        }
        _spine(fn, arg);
      case IrLam():
        // η-reduced (since 0.69.0): `λ i ↦ β(i)` is `β`, as Lean's
        // definitional equality has it, and as an elaboration may solve it
        // (`Sigma(β)` against Lean's `Sigma(fun i => β i)`).
        final reduced = _etaReduced(t);
        if (reduced is! IrLam) {
          term(reduced);
        } else {
          tag(_Tag.lam);
          binder(reduced.binder);
          term(reduced.body);
        }
      case IrPi(binder: final b, :final body):
        tag(_Tag.pi);
        binder(b);
        term(body);
      case IrSigma(binder: final b, :final body):
        tag(_Tag.sigma);
        binder(b);
        term(body);
      case IrNatLit(:final value, :final type):
        tag(_Tag.natLit);
        string(value.toString());
        term(type);
      case IrDecLit(:final text, :final type):
        tag(_Tag.decLit);
        string(text);
        term(type);
      case IrStrLit(:final value):
        tag(_Tag.strLit);
        string(value);
      case IrProj(:final structure, :final field, :final target):
        tag(_Tag.proj);
        string(identity(structure));
        string(field);
        term(target);
      case IrIte(:final condition, :final thenBranch, :final elseBranch):
        tag(_Tag.ite);
        term(condition);
        term(thenBranch);
        term(elseBranch);
      case IrMatch(:final scrutinees, :final arms, :final resultType):
        tag(_Tag.match);
        list(scrutinees, term);
        list(arms, (arm) {
          list(arm.vars, binder);
          list(arm.patterns, term);
          term(arm.body);
        });
        term(resultType);
      case IrQuant(:final kind, binder: final b, :final bound, :final body):
        tag(_Tag.quant);
        string(kind.name);
        binder(b);
        optional(bound);
        term(body);
      case IrBinary(:final op, :final left, :final right, :final at):
        tag(_Tag.binary);
        string(op.name);
        if (op.isOrder) orderTypes?.add(at);
        term(left);
        term(right);
      case IrUnary(:final op, :final operand):
        tag(_Tag.unary);
        string(op.name);
        term(operand);
      case IrSetOf(binder: final b, :final bound, :final predicate):
        tag(_Tag.setOf);
        binder(b);
        optional(bound);
        term(predicate);
      case IrSetLit(:final elementType, :final elements):
        tag(_Tag.setLit);
        term(elementType);
        list(elements, term);
      case IrTuple(:final elements):
        tag(_Tag.tuple);
        list(elements, term);
      case IrCoe(term: final inner, :final targetType):
        tag(_Tag.coe);
        term(inner);
        term(targetType);
      case IrBoolProp(:final value):
        tag(_Tag.boolProp);
        uint(value ? 1 : 0);
    }
  }
}
