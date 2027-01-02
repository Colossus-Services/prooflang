// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';
import '../ir/lean_maps.dart';

/// Why a metavariable was created; drives defaulting at the end of a
/// declaration (`doc/type_system.md` §4).
enum MVarOrigin {
  /// The type of an untyped binder or an omitted argument.
  general,

  /// The type of a numeric literal with no expected type. Defaults to ℕ, as
  /// in Lean, if nothing else determines it.
  numeral,

  /// The type of a decimal literal. Defaults to ℝ (Lean itself would pick
  /// `Float`, which is not what a mathematician means; Phase 3 therefore
  /// emits an explicit `(3.14 : ℝ)`).
  decimal,
}

/// Metavariable store: creation, assignment and instantiation. One per
/// declaration being elaborated, so unsolved unknowns never leak between
/// declarations.
final class MetaContext {
  int _nextId = 0;

  /// Solved metavariables: id → value (which may itself mention mvars).
  final Map<int, IrTerm> _assignments = {};

  /// Origin of each metavariable, for defaulting.
  final Map<int, MVarOrigin> _origins = {};

  /// The type of each metavariable created with one (since 0.69.0: an
  /// implicit argument's, its binder's type at the earlier arguments), for
  /// [typeOf].
  final Map<int, IrTerm> _types = {};

  /// A new metavariable, of [type] when known (an implicit argument's):
  /// [Unifier]'s constant approximation reads a function's binder types
  /// from it.
  IrMVar fresh([MVarOrigin origin = MVarOrigin.general, IrTerm? type]) {
    final id = _nextId++;
    _origins[id] = origin;
    if (type != null) _types[id] = type;
    return IrMVar(id);
  }

  /// The type metavariable [id] was created with ([fresh]), or null.
  IrTerm? typeOf(int id) => _types[id];

  /// The metavariables created with a type ([fresh]), in creation order.
  Iterable<int> get typed => _types.keys;

  bool isAssigned(int id) => _assignments.containsKey(id);

  /// The assigned metavariables' ids, and since 0.142.0 the solved level
  /// variables' names, in assignment order: what [rollback] undoes, last
  /// first.
  final List<Object> _assignmentOrder = [];

  /// How many metavariables and level variables are assigned: a mark
  /// [rollback] returns to.
  int get assignmentCount => _assignmentOrder.length;

  void assign(int id, IrTerm value) {
    assert(!isAssigned(id), 'mvar ?m$id assigned twice');
    _assignments[id] = value;
    _assignmentOrder.add(id);
  }

  /// Solved level variables ([atUse]): name → level, which may mention
  /// others (since 0.142.0).
  final Map<String, IrLevel> _levelAssignments = {};

  /// Numbers the uses [atUse] gave level variables of their own.
  int _nextUse = 0;

  /// [type], a constant's, at one use: its universe parameters flexible
  /// ([flexibleLevels]); and since 0.142.0 those it states of another
  /// constant (`Cardinal.mk: (α: Type(u)) → Cardinal.{u}`'s `u`) variables of
  /// this use alone (`?u#3`, [isLevelVariable]), which the unifier solves:
  /// what the use's own terms state of that constant depends on it. No type
  /// had such a parameter before, so other constants' uses are as they were.
  IrTerm atUse(IrTerm type) {
    final stated = <String>{};
    visitTerm(type, (t, _) {
      if (t is IrConst) {
        for (final l in t.levels) {
          stated.addAll(l.parameters);
        }
      }
    });
    if (stated.isEmpty) return flexibleLevels(type);
    final use = _nextUse++;
    return mapLevels(
      type,
      (l) => l.replacing(
        (name) => name.startsWith(flexibleLevelPrefix)
            ? null
            : LevelParam(
                '$flexibleLevelPrefix$name'
                '${stated.contains(name) ? '$_useMark$use' : ''}',
              ),
      ),
    );
  }

  /// Solves the level variable [name] as [value], which must not mention it.
  void assignLevel(String name, IrLevel value) {
    assert(!_levelAssignments.containsKey(name), '$name solved twice');
    _levelAssignments[name] = value;
    _assignmentOrder.add(name);
  }

  /// [level] with its solved variables replaced by their levels.
  IrLevel instantiateLevel(IrLevel level) => _levelAssignments.isEmpty
      ? level
      : level.replacing((name) {
          final value = _levelAssignments[name];
          return value == null ? null : instantiateLevel(value);
        });

  /// [term] with its solved level variables replaced by their levels. A
  /// constant with a level still unknown loses them all: stated by nobody,
  /// they are left for Lean to infer, as an unstated constant's are. For
  /// what the elaborator stores.
  IrTerm instantiateLevels(IrTerm term) => mapLevels(
    term,
    instantiateLevel,
    constant: (c) {
      final levels = [for (final l in c.levels) instantiateLevel(l)];
      return IrConst(
        c.ref,
        levels: levels.any(mentionsFlexibleLevel) ? const [] : levels,
        span: c.span,
      );
    },
  );

  /// Undoes the assignments made since [mark] (an [assignmentCount]), so
  /// [Unifier.unify] tries its next way on the state before a failed one,
  /// as Lean's unifier backtracks (since 0.69.0; before, a failed
  /// attempt's assignments stayed, and stopped the other ways).
  void rollback(int mark) {
    while (_assignmentOrder.length > mark) {
      switch (_assignmentOrder.removeLast()) {
        case final int id:
          _assignments.remove(id);
        case final String name:
          _levelAssignments.remove(name);
      }
    }
  }

  /// Unassigned metavariables with the given origin, in creation order.
  Iterable<int> unassigned(MVarOrigin origin) => _origins.entries
      .where((e) => e.value == origin && !isAssigned(e.key))
      .map((e) => e.key);

  /// Every metavariable with the given origin, assigned or not, in
  /// creation order (since 0.54.0: a numeral's type unified with another
  /// unsolved metavariable is still a numeral's, to default).
  Iterable<int> withOrigin(MVarOrigin origin) =>
      _origins.entries.where((e) => e.value == origin).map((e) => e.key);

  /// Replaces every assigned metavariable in [term] by its (instantiated)
  /// value. An assigned metavariable applied (`?C(f, y, x)`, `?C := λ f y
  /// x ↦ φ(x, y)`) is β-reduced into its value's body, as Lean's
  /// `instantiateMVars` does (since 0.97.0): a pattern's solution is a λ,
  /// and the redex would otherwise stay in the term and its hash.
  IrTerm instantiate(IrTerm term) {
    if (!containsMVar(term)) return term;
    return transformTerm(term, (t, _) {
      if (t is IrMVar) {
        final v = _assignments[t.id];
        return v == null ? t : instantiate(v);
      }
      if (t is IrApp) {
        if (!t.holdsMVar) return t;
        final (head, args) = appSpine(t);
        if (head is IrMVar && _assignments[head.id] != null) {
          return _headBeta(instantiate(head), [
            for (final a in args) instantiate(a),
          ]);
        }
      }
      return null;
    });
  }
}

/// [fn] applied to [args], each λ of [fn] taking its argument (head β, not
/// under binders): `(λ a b ↦ φ(b, a))(x, y)` is `φ(y, x)`. For
/// [MetaContext.instantiate]'s applied metavariables.
IrTerm _headBeta(IrTerm fn, List<IrTerm> args) {
  var body = fn;
  var i = 0;
  while (body is IrLam && i < args.length) {
    body = instantiate(body.body, args[i]);
    i++;
  }
  return mkApps(body, args.skip(i));
}

/// The prefix of a used constant's universe variable at a use
/// ([flexibleLevels]): no ProofLang universe name starts with it.
const flexibleLevelPrefix = '?';

/// Sets off the number of its use in a level variable's name, `?u#3`
/// ([MetaContext.atUse], since 0.142.0).
const _useMark = '#';

/// Whether [name] is a level variable the unifier may solve
/// ([MetaContext.atUse]), not merely a flexible level ([flexibleLevels]).
bool isLevelVariable(String name) =>
    name.startsWith(flexibleLevelPrefix) && name.contains(_useMark);

/// [type] (a constant's, at a use) with its level parameters renamed
/// flexible (`u` to `?u`), so that [Unifier] tells them from the using
/// declaration's own even when Mathlib names both `u_1`. The elaborator
/// never stores such a name: a declaration whose IR still mentions one is
/// an error ([hasFlexibleLevel]).
IrTerm flexibleLevels(IrTerm type) {
  IrLevel flex(IrLevel l) => switch (l) {
    LevelParam(:final name) when !name.startsWith(flexibleLevelPrefix) =>
      LevelParam('$flexibleLevelPrefix$name'),
    LevelSucc(:final of) => LevelSucc(flex(of)),
    LevelMax(:final a, :final b) => LevelMax(flex(a), flex(b)),
    _ => l,
  };
  return mapLevels(type, flex);
}

/// Whether [level] mentions one renamed by [flexibleLevels] or a level
/// variable ([MetaContext.atUse]).
bool mentionsFlexibleLevel(IrLevel level) =>
    level.parameters.any((name) => name.startsWith(flexibleLevelPrefix));

/// Whether [term] mentions a level [test] holds of, by default one renamed
/// by [flexibleLevels]. For the elaborator's check of what it stores.
bool hasFlexibleLevel(
  IrTerm term, [
  bool Function(IrLevel level) test = mentionsFlexibleLevel,
]) {
  var found = false;
  visitTerm(term, (t, _) {
    switch (t) {
      case IrSort(:final level):
        found = found || test(level);
      case IrConst(:final levels):
        found = found || levels.any(test);
      default:
    }
  });
  return found;
}

/// Whether [term] mentions a level variable ([MetaContext.atUse], since
/// 0.142.0). For the elaborator, which then solves by assignments' types.
bool hasLevelVariable(IrTerm term) =>
    hasFlexibleLevel(term, (l) => l.parameters.any(isLevelVariable));

/// One case of a [_CaseAnalysis]: how many arguments the case takes, and the
/// pattern, under them, of each value that decides it, by that value's
/// position among the constant's arguments.
typedef _Case = ({int fields, Map<int, IrTerm> patterns});

/// How a constant tells cases apart ([Unifier._caseAnalysisOf]): the position
/// among its [arity] arguments of each of its [cases], in order, and the Lean
/// names of all the [constructors] in their patterns.
typedef _CaseAnalysis = ({
  int arity,
  Set<String> constructors,
  Map<int, _Case> cases,
});

/// Whether [l] is at least 1 whatever its parameters are (`u + 1`,
/// `max(1, u)`): never `Prop`'s level. For [Unifier._levelsMayUnify].
bool _atLeastOne(IrLevel l) => switch (l) {
  LevelNat(:final value) => value >= 1,
  LevelSucc() => true,
  LevelMax(:final a, :final b) => _atLeastOne(a) || _atLeastOne(b),
  _ => false,
};

/// First-order unification with metavariable assignment, plus weak-head
/// normalization (β-reduction only: definitions are never unfolded, which
/// is what keeps the Dart checker an *under*-approximation of Lean's).
///
/// The exceptions: a *transparent extern* (`extern … unfolds to body`,
/// since 0.65.0) and a non-recursive `definition` (since 0.78.0). When two
/// terms do not unify as they are, one headed by such a constant is
/// unfolded and they are tried again, as Lean's unifier unfolds the
/// constant (`Function.RightInverse g f` against `LeftInverse f g`). The
/// Lean backend checks each extern's unfolding (`rfl`); a definition's is
/// its Lean `def`'s own body, which needs no check. Lean's elaborator
/// unfolds whatever this does, so the checker still accepts nothing Lean
/// rejects — except where it stands in for instance search, which unfolds
/// no `def`: [unifyReducible] leaves definitions out there.
///
/// Since 0.85.0, likewise a projection extern (`extern … projects field N
/// of Ctor`) applied to its constructor reduces to the field, as Lean's
/// projections do; the Lean backend checks the claim (`rfl`).
///
/// Since 0.150.0, what Lean makes of a definition by cases (`T.casesOn`, a
/// `match`'s `f.match_1`) reduces at a constructor to that case.
final class Unifier {
  final MetaContext meta;

  /// A transparent extern's unfolding, closed as `λ params, body` (null:
  /// the constant does not unfold). Supplied by the elaborator from the
  /// environment, and by the IR validator from the same.
  final IrTerm? Function(ConstRef ref)? unfoldingOf;

  /// A non-recursive definition's unfolding (since 0.78.0), closed as
  /// [unfoldingOf]'s are: unfolded as Lean's elaborator unfolds a `def` at
  /// default transparency, but not by [unifyReducible] (instance search,
  /// which sees through reducible constants only). Supplied by the
  /// elaborator; null unfolds no definition.
  final IrTerm? Function(ConstRef ref)? definitionUnfoldingOf;

  /// A local (free) variable's type, by id: what a pattern's λ binder over
  /// it is typed as ([_assignPattern], since 0.65.0). Supplied by the
  /// elaborator; without it, such a binder is a hole.
  final IrTerm? Function(int id)? localType;

  /// A projection extern's constructor, its structure's parameter count
  /// and the field's index from 0 (`extern … projects field N of Ctor`,
  /// since 0.85.0; null: the constant is no projection). Supplied by the
  /// elaborator and the IR validator from the environment: such a
  /// projection applied to its constructor reduces to the field
  /// ([_projectionReduct]), as Lean's does at any transparency.
  final ProjectionLookup? projectionOf;

  /// A constant's Lean name (an extern's, or a prelude entry's), since
  /// 0.87.0: the fallbacks that stand for one of Lean's definitions tell
  /// its constants by it ([_optionMembershipAs]'s `Option.some`).
  /// Supplied by the elaborator and the IR validator; null: none applies.
  final String? Function(ConstRef ref)? leanNameOf;

  /// The extern of Lean name [leanName] that the module of [beside]
  /// declares, or null (`Environment.siblingNamed`, since 0.144.0): a
  /// constant a rule's result needs and neither side mentions
  /// (`Opposite.unop`, beside `Opposite`). Supplied by the elaborator and
  /// the IR validator; null: such a rule does not apply. For
  /// [_oppositeArrow].
  final ConstRef? Function(ConstRef beside, String leanName)? siblingNamed;

  /// A term's type where it is cheap to tell (a local's, a constant's, an
  /// application of one: the elaborator's `_shallowType`), or null; since
  /// 0.91.0. The unifier has no types of its own: this tells a `Set`'s
  /// `∪`, `∩` and `\` from a `Finset`'s or a function's
  /// ([_isSetValued]). Supplied by the elaborator and the IR validator;
  /// null: no such operation is read.
  final IrTerm? Function(IrTerm term)? typeOfTerm;

  /// The universe parameters an extern declares (`IrExtern.levelParams`,
  /// since 0.142.0), empty for any other constant: an unfolding is read at
  /// the levels the unfolded use states. Supplied by the elaborator; null:
  /// none is stated.
  final List<String> Function(ConstRef ref)? levelParamsOf;

  /// Whether a local instance other than [root] that Lean's search may take
  /// for [operatorClass] (Lean's `LE`, `LT`, `Min`, `Max`) at [carrier] is
  /// in scope (`o: LinearOrder(α)` beside `l: Lattice(α)`, or a second
  /// `Lattice(α)`), since 0.102.0: Lean's `min(a, b)`, `a ≤ b` then takes
  /// whichever search finds first, which need not be [root]'s, so
  /// [_operatorOfForm] reads no form at [root] as the operator. The unifier
  /// sees no local context and no classes (its layer imports neither the
  /// prelude nor the environment): supplied by the elaborator from its
  /// locals. Null (the IR validator, which re-checks the IR the elaborator
  /// accepted) asks nothing. A null [root] (since 0.103.0,
  /// [_dualLatticeReduct]: search's own instance at `OrderDual(α)`) asks
  /// about every local instance.
  final bool Function(IrFVar? root, IrTerm carrier, String operatorClass)?
  competingInstance;

  /// Whether a local instance may provide [operatorClass] (`LE`, `Max`,
  /// `Min`) at [collection], a `Set(T)` or `Finset(T)`, in place of the
  /// type's own, which is `⊆`, `∪` or `∩` (since 0.132.0): one at that type
  /// ([competingInstance]), or a family of them (`(β: Type) → LE(β)`).
  /// Supplied by the elaborator from its locals; null (the IR validator) is
  /// no. For [_setOrderAsSubset] and [_latticeAsSetOperator].
  final bool Function(IrTerm collection, String operatorClass)?
  setOperatorCompetes;

  /// Whether a local instance may give `∈` at the collection type
  /// [collection] another meaning than its `SetLike`'s, by which `a ∈ ↑s` is
  /// `a ∈ s` (since 0.135.0): a local `Membership`, or a second `SetLike`,
  /// of which `↑s` may be at the other. Supplied by the elaborator from its
  /// locals; null (the IR validator) is no. For [_coercedCollection].
  final bool Function(IrTerm collection)? membershipCompetes;

  /// Whether a local instance may give the arrows of the type [objects]
  /// another meaning than its global category's (since 0.144.0): a local
  /// `Category`, `CategoryStruct` or `Quiver` there; with `monoidal`, whether
  /// one may give its `⊗` another meaning (since 0.151.0), a local
  /// `MonoidalCategory`; with `acting`, whether one gives an action of a
  /// monoidal category (since 0.157.0). Supplied by the elaborator from its
  /// locals; null (the IR validator) is no. For [_isCategory], [_tensorAt] and
  /// [_selfActionReduct].
  final bool Function(IrTerm objects, {bool monoidal, bool acting})?
  categoryCompetes;

  /// Whether Lean's search takes for an instance of [instanceClass] (a Lean
  /// name, `Preorder`) at [carrier] left to it (`_` in `Preorder.toLE _`)
  /// the one it takes for [operatorClass]'s operator there (since 0.129.0).
  /// Supplied by the elaborator from its locals, beside
  /// [competingInstance]; null (the IR validator) is yes. For
  /// [_searchFinds].
  final bool Function(
    IrTerm carrier,
    String operatorClass,
    String instanceClass,
  )?
  searchAgrees;

  Unifier(
    this.meta, {
    this.unfoldingOf,
    this.definitionUnfoldingOf,
    this.localType,
    this.projectionOf,
    this.leanNameOf,
    this.siblingNamed,
    this.typeOfTerm,
    this.levelParamsOf,
    this.competingInstance,
    this.setOperatorCompetes,
    this.membershipCompetes,
    this.categoryCompetes,
    this.searchAgrees,
  });

  /// Set by [unifyReducible] for its call: definitions do not unfold.
  bool _reducibleOnly = false;

  /// [unify] where the checker stands in for Lean's instance search (a
  /// `Membership` instance's collection type against `∈`'s): only what
  /// unfolds at reducible transparency, transparent externs, not
  /// definitions ([definitionUnfoldingOf]), as Lean finds no instance
  /// through a plain `def`.
  bool unifyReducible(IrTerm a, IrTerm b) {
    final outer = _reducibleOnly;
    _reducibleOnly = true;
    try {
      return unify(a, b);
    } finally {
      _reducibleOnly = outer;
    }
  }

  /// The unfolding of [ref] here: a transparent extern's, or a
  /// definition's unless [_reducibleOnly]. For [_unfoldableHead] and
  /// [_unfold].
  IrTerm? _unfoldingOf(ConstRef ref) =>
      unfoldingOf?.call(ref) ??
      (_reducibleOnly ? null : definitionUnfoldingOf?.call(ref));

  /// The most unfoldings one [unify] call makes, across its recursion. A
  /// non-recursive unfolding mentions only earlier declarations, so it
  /// terminates anyway, and the bound keeps a long chain cheap. A
  /// recursive extern's (since 0.88.0) unfolds only where its match
  /// reduces, but an arm need not shrink its argument (`k + 1 ↦ F(k + 1)`
  /// passes Lean's check): this bound is then what stops it. 256 since 0.155.0,
  /// from 128, for the homology data of an opposite short complex, whose last
  /// field's type unfolds the kernel and the cokernel both; with 2048 one check
  /// of `AlgebraicGeometry.Modules.Sheaf` took minutes.
  static const _maxUnfoldings = 256;

  /// Unfoldings left in the outermost [unify] call in progress (null when
  /// none is). For [_unfoldAndRetry].
  int? _unfoldingsLeft;

  /// The universe variables the declaration being elaborated writes itself
  /// (its `Type(u)`, `Sort(v)`), which the elaborator records as it reads
  /// them. Any other level parameter (since 0.52.0) is a used constant's
  /// own (`Setoid`'s `u` at `Setoid(α)`, renamed `?u` at its use by
  /// [flexibleLevels]), which Lean instantiates at each use and this
  /// checker does not track: *flexible*, it takes another level
  /// ([_levelsMayUnify]). The checker may then accept a level mismatch
  /// Lean rejects (one `u` used at two levels), never reject what Lean
  /// accepts.
  final Set<String> ownLevels = {};

  /// Whether [l] mentions a flexible level parameter ([ownLevels]). For
  /// [_levelsMayUnify].
  bool _flexible(IrLevel l) => switch (l) {
    LevelParam(:final name) =>
      name.startsWith(flexibleLevelPrefix) || !ownLevels.contains(name),
    LevelSucc(:final of) => _flexible(of),
    LevelMax(:final a, :final b) => _flexible(a) || _flexible(b),
    _ => false,
  };

  /// Whether the sort levels [a] and [b] may be equal, one of them
  /// flexible ([ownLevels]): unless one is `Prop` (0) and the other is at
  /// least 1 (`max(1, u)` is never `Prop`). For [unify]'s sorts.
  bool _levelsMayUnify(IrLevel a, IrLevel b) {
    if (!_flexible(a) && !_flexible(b)) return false;
    if (a.concrete == 0 && _atLeastOne(b)) return false;
    if (b.concrete == 0 && _atLeastOne(a)) return false;
    return true;
  }

  /// Whether the levels [a] and [b] are equal, or may be ([_levelsMayUnify]),
  /// solving a level variable they fix (since 0.142.0, [_solveLevel]). Where
  /// a solved one then differs from another level, they still may be, as
  /// before any was solved: this checker rejects no level Lean might take.
  /// For [unify]'s sorts and stated constants.
  bool _unifyLevels(IrLevel a, IrLevel b) {
    final x = meta.instantiateLevel(a);
    final y = meta.instantiateLevel(b);
    if (IrLevel.equivalent(x, y)) return true;
    if (!_levelsMayUnify(x, y)) return _levelsMayUnify(a, b);
    if (!_solveLevel(x, y)) _solveLevel(y, x);
    return true;
  }

  /// Solves [variable], `?u#3 + n` for a level variable, as [level] less `n`,
  /// the one solution there is; false when it is none, or [level] mentions
  /// it, is not at least `n`, or has a level never solved (`?u`). For
  /// [_unifyLevels].
  bool _solveLevel(IrLevel variable, IrLevel level) {
    var base = variable;
    var n = 0;
    while (base is LevelSucc) {
      base = base.of;
      n++;
    }
    if (base is! LevelParam || !isLevelVariable(base.name)) return false;
    final value = level.minus(n);
    if (value == null) return false;
    final mentioned = value.parameters;
    if (mentioned.contains(base.name) ||
        mentioned.any(
          (name) =>
              name.startsWith(flexibleLevelPrefix) && !isLevelVariable(name),
        )) {
      return false;
    }
    meta.assignLevel(base.name, value);
    return true;
  }

  /// The types of the binders [unify] is under (outermost first), each
  /// under the ones before it: a Miller pattern's variables take their
  /// types from it ([_assignPattern]).
  final List<IrTerm> _binderTypes = [];

  /// [body] with the binder type of [a] or [b] (the two binders [unify]
  /// matched: the one that is no hole, instantiated) pushed onto
  /// [_binderTypes] for its duration. For [unify]'s Π, Σ and λ cases.
  T _under<T>(IrTerm a, IrTerm b, T Function() body) {
    _binderTypes.add(meta.instantiate(a is IrHole ? b : a));
    _projectionReductsCache.add({});
    try {
      return body();
    } finally {
      _binderTypes.removeLast();
      _projectionReductsCache.removeLast();
    }
  }

  /// What [_projectionReduct] gave for each term, and how much of the unfolding
  /// budget that spent (since 0.159.0), while one outermost [unify] runs: a
  /// comparison that fails tries many ways, each reading the same terms again.
  /// Only for terms with nothing left to solve. One map for the closed terms,
  /// then one for each binder [unify] is under, whose type a term that mentions
  /// it may be read by.
  final List<Map<IrTerm, ({IrTerm? reduct, int spent})>>
  _projectionReductsCache = [{}];

  /// The prelude's `outParam` (`Prelude.outParam.ref`), which [whnf] reads
  /// through (since 0.95.0); spelled here because the types layer may not
  /// import the prelude's.
  static const _outParam = ConstRef.std('outParam');

  /// Weak-head normal form: resolves assigned metavariables at the head and
  /// β-reduces `(λ x ↦ b) a`; since 0.95.0 also `outParam(T)` to `T`.
  IrTerm whnf(IrTerm term) {
    var t = term;
    while (true) {
      if (t is IrMVar && meta.isAssigned(t.id)) {
        t = meta.instantiate(t);
        continue;
      }
      if (t is IrApp) {
        final fn = whnf(t.fn);
        if (fn is IrLam) {
          t = instantiate(fn.body, t.arg);
          continue;
        }
        // `outParam(T)` is `T` (since 0.95.0): Lean's `outParam` is a
        // reducible identity, a class parameter's mark only, so a
        // parameter `α: outParam(Sort(v))` is a type wherever it is used.
        if (fn case IrConst(:final ref) when ref == _outParam) {
          t = t.arg;
          continue;
        }
        if (!identical(fn, t.fn)) t = IrApp.indexed(fn, t.arg, span: t.span);
      }
      return t;
    }
  }

  /// [term]'s weak-head normal form with the transparent externs (and,
  /// since 0.78.0, unfoldable definitions: `r: Rel(α)` applied) at its head
  /// unfolded (at most [_maxUnfoldings] times), and, when one was, an
  /// unbounded `∀` it unfolds to read as the Π it is (since 0.73.0): the
  /// shape of a type where one is needed, not compared. `h : Surjective(f)`
  /// applied to `y` is `h : ∀ b, ∃ a, f(a) = b` applied, as in Lean, whose
  /// elaborator unfolds the type of a function it applies (`whnf`). Lean
  /// unfolds whatever this does. A hypothesis stated as a `∀` is not made
  /// applicable by it: only what unfolds to one.
  ///
  /// The elaborator calls it only where [whnf] gave no such shape, so a
  /// type that has one is never unfolded.
  IrTerm whnfUnfolded(IrTerm term) {
    var t = whnf(term);
    var unfolded = false;
    for (var n = 0; n < _maxUnfoldings && _unfoldableHead(t) != null; n++) {
      t = whnf(_unfold(t));
      unfolded = true;
    }
    // An arrow between families of objects is a family of arrows (since
    // 0.157.0), which an index is given to.
    if (_familyArrow(t) case final family?) return family;
    if (!unfolded) return t;
    if (t case IrQuant(
      kind: IrQuantKind.forall,
      bound: null,
      :final binder,
      :final body,
    )) {
      return IrPi(binder, body, span: t.span);
    }
    return t;
  }

  /// Makes [a] and [b] equal by assigning metavariables, or returns false.
  /// Since 0.69.0 a failure leaves no assignment: each failed attempt is
  /// rolled back before the next way is tried, and the last way assigns
  /// nothing when it fails (`f(?a, x)` against `f(b, y)` keeps no `?a :=
  /// b`). So a caller may go on after a failure (the elaborator's `?A → ?B`
  /// attempt, its assignment types); before, a failure could leave partial
  /// assignments, and callers abandoned the declaration.
  bool unify(IrTerm a, IrTerm b) {
    // The outermost call sets the unfolding budget its recursion shares.
    if ((unfoldingOf == null &&
            definitionUnfoldingOf == null &&
            projectionOf == null) ||
        _unfoldingsLeft != null) {
      return _unify(a, b);
    }
    _unfoldingsLeft = _maxUnfoldings;
    try {
      return _unify(a, b);
    } finally {
      _unfoldingsLeft = null;
      _projectionReductsCache.first.clear();
    }
  }

  /// [unify]'s work, under the unfolding budget [unify] set.
  bool _unify(IrTerm a, IrTerm b) {
    final x = _naturalSum(whnf(a));
    final y = _naturalSum(whnf(b));
    // Equal as written, but their order relations' types are no part of
    // equality ([IrBinary.at]): those must agree too (since 0.115.0).
    if (x == y) return !_orderTypesDifferWithin(x, y);
    // `_` is deliberately compatible with anything: it is Lean's to decide.
    if (x is IrHole || y is IrHole) return true;
    if (x is IrMVar) return _assign(x, y);
    if (y is IrMVar) return _assign(y, x);
    // A metavariable applied to distinct bound variables (a Miller pattern,
    // since 0.52.0: `?φ x y` against `Prop`, `Function.swap`'s dependent
    // codomain): it is the other side abstracted over them.
    if (_pattern(x) case (final m, final vars)) {
      if (_assignPattern(m, vars, y) case final ok?) return ok;
    }
    if (_pattern(y) case (final m, final vars)) {
      if (_assignPattern(m, vars, x) case final ok?) return ok;
    }
    // Natural-number numerals (since 0.54.0), as Lean's unifier takes
    // them: closed arithmetic is its value (`0 + 1` is `1`, a written-out
    // vector's length against its declared one), and a numeral against
    // `t + c` is `t` against the numeral minus `c` (`Vec(ℕ, 1)` against
    // `Vec(ℕ, ?n + 1)`: `?n := 0`).
    final xv = _natValue(x), yv = _natValue(y);
    if (xv != null && yv != null) return xv == yv;
    if (_offset(x, y) ?? _offset(y, x) case final ok?) return ok;
    if (_successorsMeet(x, y) || _successorsMeet(y, x)) return true;
    if (_finNumeral(x) case final numeral?) return _unify(numeral, y);
    if (_finNumeral(y) case final numeral?) return _unify(x, numeral);
    if (y is IrNatLit) {
      final numeral = _statedZeroArrow(x) ?? _openNumeral(x);
      if (numeral != null) return _unify(numeral, y);
    }
    if (x is IrNatLit) {
      final numeral = _statedZeroArrow(y) ?? _openNumeral(y);
      if (numeral != null) return _unify(x, numeral);
    }
    if (y case IrUnary(op: IrUnaryOp.neg)) {
      if (_openNegation(x) case final negation?) return _unify(negation, y);
    }
    if (x case IrUnary(op: IrUnaryOp.neg)) {
      if (_openNegation(y) case final negation?) return _unify(x, negation);
    }
    if (_finSuccNumeral(x, y) ?? _finSuccNumeral(y, x) case final ok?) {
      return ok;
    }
    // `max` at `OrderDual(α)` is not `max` at `α` (since 0.103.0,
    // [_dualParityDiffers]), though the type arguments unify by unfolding.
    if (_dualParityDiffers(x, y)) return false;
    // `a ∈ ↑s` against `a ∈ ?t`, `?t` no set (since 0.135.0): `a ∈ s`, which
    // the structural comparison would take for `?t := ↑s`.
    if (_coercedMembershipAgainst(x, y) case final read?) {
      return _unify(read, y);
    }
    if (_coercedMembershipAgainst(y, x) case final read?) {
      return _unify(x, read);
    }
    // `F ⟶ G` against the type Mathlib defines it as (since 0.144.0), as
    // `NatTrans F G`: their heads differ, so nothing below would meet them.
    if (_arrowAs(x, y) case final read?) return _unify(read, y);
    if (_arrowAs(y, x) case final read?) return _unify(x, read);
    final mark = meta.assignmentCount;
    if (_structuresMeet(x, y)) return true;
    meta.rollback(mark);
    // `Over X`'s category is that of the comma objects it is (since 0.147.0).
    if (_commaCategoriesMeet(x, y)) return true;
    meta.rollback(mark);
    if (_structural(x, y)) return true;
    meta.rollback(mark);
    if (_sumsMeet(x, y)) return true;
    // The fallbacks below (since 0.65.0) each start from the state before
    // the failed attempt (since 0.69.0, by [MetaContext.rollback]; before,
    // they ran only when it had assigned nothing): `?b p` against
    // `EquivPerm(β')` first assigns `?b := EquivPerm`, then fails on `p`
    // against `β'`, which must not stop the pattern below.
    meta.rollback(mark);
    // A pattern over local variables (`?β x` against `α`: a coercion's
    // dependent result type at a parameter), after first-order
    // unification, so what that solved keeps its solution (and hash).
    if (_pattern(x, locals: true) case (final m, final vars)) {
      if (_assignPattern(m, vars, y) case final ok?) return ok;
    }
    if (_pattern(y, locals: true) case (final m, final vars)) {
      if (_assignPattern(m, vars, x) case final ok?) return ok;
    }
    // Not yet against a metavariable applied to arguments (since 0.74.0):
    // its approximation below takes the other side as written, as Lean's
    // does. Unfolding first solved `?β (e x)` against `OrderDual(α)` as `λ
    // _ ↦ α` (`toDual_sup`'s `⇑toDual (a ⊔ b)`), another family than
    // Lean's. Where the approximation does not apply, unfolding is still
    // tried, last.
    final flex = _isFlex(x) || _isFlex(y);
    if (!flex && _unfoldAndRetry(x, y)) return true;
    meta.rollback(mark);
    // Membership in a set builder is its predicate (since 0.71.0): `a ∈ {x
    // | P}` is `P[a]` in Lean by unfolding (`Set.mem_setOf_eq` is `rfl`), as
    // a decidability instance's type meets it (`Decidable (p a)` against
    // `Decidable (a ∈ {x | p x})`). A fallback, not [whnf]: a term built
    // from a normal form keeps the membership a statement wrote.
    // Reading the collections may spend unfoldings ([_headUnfolded]):
    // refunded when neither membership is one it reduces, so a reading
    // that found nothing leaves the later fallbacks their budget. Not after
    // a failed retry, whose own unfoldings bound the search.
    // Against a flex term (since 0.91.0) only after the approximation
    // below, which must take the membership as written, as Lean's does
    // (`?β (e a)` against `a ∈ s ∪ t` is `λ _ ↦ a ∈ s ∪ t`); before it
    // against any other.
    bool viaMembership() {
      final budget = _unfoldingsLeft;
      final xMember = _memberOfBuilder(x);
      final yMember = xMember == null ? _memberOfBuilder(y) : null;
      if (xMember != null || yMember != null) {
        if (_unify(xMember ?? x, yMember ?? y)) return true;
        meta.rollback(mark);
      } else {
        _unfoldingsLeft = budget;
      }
      return false;
    }

    // `a ∉ s` is `¬a ∈ s` (since 0.91.0), Lean's notation for it: a
    // statement's `∉` meets the negated membership another side has (`a ∈
    // s \ t` read as `a ∈ s ∧ ¬a ∈ t`, against `h: a ∈ s ∧ a ∉ t`). Ordered
    // against a flex term as [viaMembership] is.
    //
    // And `a ≠ b` is `¬a = b` (since 0.147.0), as in `{j // j ≠ i}` against
    // `{j // ¬j = i}` (`Homeomorph.piSplitAt`). Only against a negation: two
    // `≠` were compared as they are.
    bool viaNotMem() {
      IrTerm? negated(IrTerm t, IrTerm other) => switch (t) {
        IrBinary(op: IrBinaryOp.notMem, :final left, :final right) => IrUnary(
          IrUnaryOp.not,
          IrBinary(IrBinaryOp.mem, left, right),
        ),
        IrBinary(op: IrBinaryOp.ne, :final left, :final right)
            when other is! IrBinary =>
          IrUnary(IrUnaryOp.not, IrBinary(IrBinaryOp.eq, left, right)),
        _ => null,
      };
      final xNegated = negated(x, y);
      final yNegated = xNegated == null ? negated(y, x) : null;
      if (xNegated == null && yNegated == null) return false;
      if (_unify(xNegated ?? x, yNegated ?? y)) return true;
      meta.rollback(mark);
      return false;
    }

    // A coercion of `Equiv.refl` is the identity (since 0.94.0), as
    // Lean's `Equiv.refl_apply` is `rfl`: `⇑(Equiv.refl α) x` meets `x`
    // ([_reflCoercionReduct]). Ordered against a flex term as
    // [viaMembership] is.
    // So is an equivalence inverted twice (since 0.97.0): Lean's
    // `Equiv.symm_symm` is `rfl` ([_symmSymmReduct]).
    // So is a coercion of an equivalence written out (since 0.100.0): its
    // `toFun` applied, or its `invFun` ([_literalCoercionReduct]).
    // So is a composition of functions applied (since 0.150.0).
    bool viaReflCoercion() {
      IrTerm? reduct(IrTerm t) =>
          _reflCoercionReduct(t) ??
          _symmSymmReduct(t) ??
          _literalCoercionReduct(t) ??
          _baseOfCompositionApplied(t) ??
          _composedMapApplied(t) ??
          _compositionApplied(t);
      final xReduct = reduct(x);
      final yReduct = xReduct == null ? reduct(y) : null;
      if (xReduct == null && yReduct == null) return false;
      if (_unify(xReduct ?? x, yReduct ?? y)) return true;
      meta.rollback(mark);
      return false;
    }

    if (!flex && viaReflCoercion()) return true;
    // A coercion of a forgetful map's image is the coercion of its
    // argument (since 0.99.0, [_forgetfulCoercionsMeet]).
    // A failure may have assigned part of the way: undone.
    if (!flex) {
      if (_forgetfulCoercionsMeet(x, y)) return true;
      meta.rollback(mark);
    }
    // A map's coercion is its `toFun` (since 0.103.0, [_coercionAsToFun]).
    if (!flex) {
      if (_coercionAsToFun(x, y) || _coercionAsToFun(y, x)) return true;
      meta.rollback(mark);
    }
    // Two proofs of one proposition are equal (since 0.103.0,
    // [_proofsMeet]).
    if (!flex) {
      if (_proofsMeet(x, y)) return true;
      meta.rollback(mark);
    }
    // A type of one element has no two different ones (since 0.147.0).
    if (!flex) {
      if (_onlyElementsMeet(x, y)) return true;
      meta.rollback(mark);
    }
    // Structures equal field by field, and an opposite category's arrows (since
    // 0.149.0). Each reads what it unfolds from the budget, given back where
    // the two are of no such form.
    if (!flex) {
      if (_compositionsMeet(x, y) || _restrictionsMeet(x, y)) return true;
      meta.rollback(mark);
      if (_functorsMeet(x, y) || _pairsMeet(x, y)) return true;
      meta.rollback(mark);
      if (_oppositeArrowsMeet(x, y) || _oppositeArrowsMeet(y, x)) return true;
      meta.rollback(mark);
      if (_finOrderMeets(x, y) || _finOrderMeets(y, x)) return true;
      meta.rollback(mark);
      if (_quotientsMeet(x, y) || _quotientsMeet(y, x)) return true;
      meta.rollback(mark);
      if (_tangentInstanceMeets(x, y) || _tangentInstanceMeets(y, x)) {
        return true;
      }
      meta.rollback(mark);
    }
    if (!flex && viaMembership()) return true;
    // A bounded quantifier is its unbounded form (since 0.87.0), as the
    // binder notation is defined and the semantic hash reads it
    // (`Canonical`): `∀ a ∈ x: p(a)` meets `∀ a: α: a ∈ x → p(a)`
    // (`Option.mem_pmem`'s hypothesis), `∃ a ∈ s: p(a)` meets `∃ a: α: a ∈
    // s ∧ p(a)`. Only when the other side is unbounded: two bounded ones
    // compare as they are.
    final xUnbounded = _unboundedAgainst(x, y);
    final yUnbounded = xUnbounded == null ? _unboundedAgainst(y, x) : null;
    if (xUnbounded != null || yUnbounded != null) {
      if (_unify(xUnbounded ?? x, yUnbounded ?? y)) return true;
      meta.rollback(mark);
    }
    // Membership in an `Option` is an equation (since 0.87.0): Lean's
    // instance is `a ∈ x ↔ x = some a` by definition, so `h: g(a) =
    // OptionSome(b)` meets an expected `b ∈ g(a)` (`Option.pmap_bind`).
    final xOption = _optionMembershipAs(x, y);
    final yOption = xOption == null ? _optionMembershipAs(y, x) : null;
    if (xOption != null || yOption != null) {
      if (_unify(xOption ?? x, yOption ?? y)) return true;
      meta.rollback(mark);
    }
    if (!flex && viaNotMem()) return true;
    // `a < b` at ℕ is `a + 1 ≤ b` (since 0.147.0), Lean's definition of it
    // ([_natLessAsSuccessor]).
    final xSuccessor = _natLessAsSuccessor(x, y);
    final ySuccessor = xSuccessor == null ? _natLessAsSuccessor(y, x) : null;
    if (xSuccessor != null || ySuccessor != null) {
      if (_unify(xSuccessor ?? x, ySuccessor ?? y)) return true;
      meta.rollback(mark);
    }
    // An operator meets its form at a stated instance (since 0.101.0):
    // `a ≤ b` leaves its instance to Lean's search, so it meets
    // `le{i}(a, b)` at an `i` search finds from the context
    // ([_operatorOfForm]: `OrderIso`'s unfolding, `RelIso(x ≤ y, …)`,
    // against `OrderIso.ofUnique`'s `le{PreorderToLE{p}}`). Only against
    // the operator itself: two forms meet as they are, their instances
    // compared.
    final xOperator = _operatorOfForm(x, y);
    final yOperator = xOperator == null ? _operatorOfForm(y, x) : null;
    if (xOperator != null || yOperator != null) {
      if (_unify(xOperator ?? x, yOperator ?? y)) return true;
      meta.rollback(mark);
    }
    // `max` at `OrderDual(α)` is `min` at `α`, and `min` `max` (since
    // 0.103.0): Mathlib's instances on the order dual swap them
    // ([_dualLatticeReduct]: `SupHom.map_sup'` of an `f: SupHom(αᵒᵈ, βᵒᵈ)`
    // where `InfHom.dual`'s inverse expects an `InfHom(α, β)`'s `map_inf'`).
    final xDual = _dualLatticeReduct(x, y);
    final yDual = xDual == null ? _dualLatticeReduct(y, x) : null;
    if (xDual != null || yDual != null) {
      if (_unify(xDual ?? x, yDual ?? y)) return true;
      meta.rollback(mark);
    }
    // `a ≤ b` at `Set(T)` is `a ⊆ b` (since 0.116.0, [_setOrderAsSubset]):
    // `OrderIso(Set(α), β)` unfolds to a `RelIso` of `≤` at `Set(α)`, where
    // an imported statement has `⊆` (`Set.memOrderIso_apply`).
    // And `max(a, b)` there is `a ∪ b`, `min(a, b)` `a ∩ b` (since 0.131.0,
    // [_latticeAsSetOperator]).
    final xSubset = _setOrderAsSubset(x, y) ?? _latticeAsSetOperator(x, y);
    final ySubset = xSubset == null
        ? _setOrderAsSubset(y, x) ?? _latticeAsSetOperator(y, x)
        : null;
    if (xSubset != null || ySubset != null) {
      if (_unify(xSubset ?? x, ySubset ?? y)) return true;
      meta.rollback(mark);
    }
    // `¬p` is `p → False` (since 0.78.0), Lean's definition of `Not`, as a
    // hypothesis of either type meets the other (`NonemptyElim(H)`, a
    // `(∀ x: α: False) → False`, where `¬(∀ x: α: False)` is expected).
    final xArrow = _negationAs(x, y);
    final yArrow = xArrow == null ? _negationAs(y, x) : null;
    if (xArrow != null || yArrow != null) {
      if (_unify(xArrow ?? x, yArrow ?? y)) return true;
      meta.rollback(mark);
    }
    // An implication is a non-dependent Π (since 0.79.0), as Lean has one
    // `→`: `propext`'s `(?a ↔ ?b) → ?a = ?b` (a Π) meets `(a ↔ b) → a = b`
    // (an implication, `Iff.eq`'s). So is a bounded `∀` (since 0.114.0):
    // `∀ a ∈ S: P` is Lean's `(a: α) → a ∈ S → P`, which a λ proving it
    // has as its type (`λ x ↦ λ h: x ∈ S ↦ ExistsFst(h)`, a subtype's proof
    // in `Equiv.setSubtypeComm_apply`). The unbounded `∀` meets a Π in
    // [_unify]'s structural cases.
    bool arrowProposition(IrTerm t) =>
        (t is IrBinary && t.op == IrBinaryOp.implies) ||
        (t is IrQuant && t.kind == IrQuantKind.forall && t.bound != null);
    if ((arrowProposition(x) && y is IrPi) ||
        (arrowProposition(y) && x is IrPi)) {
      final xPi = x is IrPi ? x : propositionAsFunction(x)!;
      final yPi = y is IrPi ? y : propositionAsFunction(y)!;
      if (_unify(xPi, yPi)) return true;
      meta.rollback(mark);
    }
    // Lean's first-order approximation of a membership (since 0.93.0):
    // `?p(t)` against `t ∈ s` is `?p := λ x ↦ x ∈ s`, as Lean's `t ∈ s` is
    // `Membership.mem s t`, its element last.
    if (_membershipApproximation(x, y) || _membershipApproximation(y, x)) {
      return true;
    }
    meta.rollback(mark);
    // A last resort (since 0.69.0): Lean's constant approximation.
    if (_constantApproximation(x, y) || _constantApproximation(y, x)) {
      return true;
    }
    // Against a flex term the approximation could not solve (the other
    // side has bound variables outside its pattern: `?φ x` against `K(b)`,
    // `K` unfolding to `ℕ`), unfolding, as before 0.74.0.
    if (flex && _unfoldAndRetry(x, y)) return true;
    meta.rollback(mark);
    // Likewise the membership readings (since 0.91.0), as before it.
    if (flex && (viaReflCoercion() || viaMembership() || viaNotMem())) {
      return true;
    }
    meta.rollback(mark);
    return false;
  }

  /// [quant] (`∀ a ∈ S: P` or `∃ a ∈ S: P`) in its unbounded form (`∀ a:
  /// T: a ∈ S → P`, `∃ a: T: a ∈ S ∧ P`, as `Canonical` rewrites it) when
  /// [other] is the same quantifier unbounded; null otherwise. For
  /// [_unify]'s fallback (since 0.87.0).
  static IrTerm? _unboundedAgainst(IrTerm quant, IrTerm other) {
    if (quant case IrQuant(
      :final kind,
      :final binder,
      bound: final bound?,
      :final body,
    )) {
      if (other case IrQuant(kind: final k, bound: null) when k == kind) {
        final mem = IrBinary(
          IrBinaryOp.mem,
          IrBVar(0, binder.name),
          shiftLooseBVars(bound, 1),
        );
        return IrQuant(
          kind,
          binder,
          null,
          IrBinary(
            kind == IrQuantKind.forall ? IrBinaryOp.implies : IrBinaryOp.and,
            mem,
            body,
          ),
          span: quant.span,
        );
      }
    }
    return null;
  }

  /// The Lean names of `Option`'s constructor: its own, and the root
  /// alias Lean exports it as (`some`), either of which an extern may
  /// write. For [_optionMembershipAs].
  static const _optionSomeNames = {'Option.some', 'some'};

  /// [member] (`a ∈ x`) as the equation `x = OptionSome(T, a)` when
  /// [other] is an equation whose right side is Lean's `Option.some`
  /// applied (`y = OptionSome(T, b)`, its `T` reused); null otherwise. For
  /// [_unify]'s fallback (since 0.87.0): Lean's `Option` membership is that
  /// equation by definition (`Option.mem_def` is `rfl`).
  ///
  /// The collection's type is not inferred (the unifier has no types):
  /// the equation fixes it, since `x = OptionSome(T, a)` is well typed
  /// only at `x: Option(T)`. So the collection must be no metavariable
  /// (whose type it would not fix). [leanNameOf] tells `Option.some` apart
  /// (by either of its Lean names, [_optionSomeNames]); without it, null.
  ///
  /// Known limit: the fallback reads `∈` as Lean's global `Option`
  /// instance. Under a local `Membership` instance on `Option` (which the
  /// elaborator tries first) `a ∈ x` means another thing, and this would
  /// accept what Lean then rejects; no module of the suite declares one.
  IrTerm? _optionMembershipAs(IrTerm member, IrTerm other) {
    if (member case IrBinary(
      op: IrBinaryOp.mem,
      left: final element,
      right: final collection,
    )) {
      // Not at an open collection (`a ∈ ?s`, `?s` of `Set(α)`): the
      // equation would assign it the other side, of whatever type, and the
      // unifier checks no types.
      final (collectionHead, _) = appSpine(whnf(collection));
      if (collectionHead is IrMVar) return null;
      if (other case IrBinary(op: IrBinaryOp.eq, :final right)) {
        final (head, args) = appSpine(whnf(right));
        if (head is IrConst &&
            args.length == 2 &&
            _optionSomeNames.contains(leanNameOf?.call(head.ref))) {
          return IrBinary(
            IrBinaryOp.eq,
            collection,
            mkApps(head, [args[0], element]),
            span: member.span,
          );
        }
      }
    }
    return null;
  }

  /// The prelude's operator forms at an instance (`le{i}(a, b)`, `lt{i}(a,
  /// b)`: Lean's `LE.le`, `LT.lt`, [Prelude.instanceForms]' relations), by
  /// the operator each is. For [_operatorOfForm].
  static final _operatorForms = {
    ConstRef.std('LE.le'): IrBinaryOp.le,
    ConstRef.std('LT.lt'): IrBinaryOp.lt,
  };

  /// The prelude's function forms at an instance (`max{i}(a, b)`,
  /// `min{i}(a, b)`: Lean's `Max.max`, `Min.min`), by the prelude function
  /// each is written as without one (since 0.102.0). For
  /// [_operatorOfForm].
  static final _functionForms = {
    ConstRef.std('Max.max'): ConstRef.std('max'),
    ConstRef.std('Min.min'): ConstRef.std('min'),
  };

  /// The Lean class each form of [_operatorForms] and [_functionForms]
  /// takes its instance of, as [competingInstance] is asked about it. For
  /// [_operatorOfForm].
  static final _formClasses = {
    ConstRef.std('LE.le'): 'LE',
    ConstRef.std('LT.lt'): 'LT',
    ConstRef.std('Max.max'): 'Max',
    ConstRef.std('Min.min'): 'Min',
  };

  /// [form] (`le{i}(a, b)`: an operator's form applied to its type, its
  /// instance and both operands, [_operatorForms]) as the operator when
  /// [other] is it (`a ≤ b`; `b ≥ a`, Lean's `GE.ge b a`, which unfolds to
  /// `LE.le a b`, as `b ≥ a`), since 0.101.0. Since 0.102.0 also a
  /// function's form (`min{i}(a, b)`, `max{i}(a, b)`: [_functionForms]) as
  /// the prelude function's application (`min(a, b)`, the same type and
  /// operands) when [other] applies that function. Null otherwise.
  ///
  /// The operator (or function) leaves its instance to Lean's search,
  /// which the checker does not run; the form is read as it only at an
  /// instance search finds ([_searchFinds]): one projected from a local
  /// instance, by a class's parent projections (`Preorder.toLE p`), while
  /// no other local instance may provide the operator at its type. Not at a
  /// constant instance (`OrderDual`'s, which reverses the order). The
  /// form's type must be the operands' where it is known ([typeOfTerm]).
  /// For [_unify]'s fallback.
  IrTerm? _operatorOfForm(IrTerm form, IrTerm other) {
    final (head, args) = appSpine(form);
    // {α} [self] (a) (b)
    if (head is! IrConst || args.length != 4) return null;
    // `min{i}(a, b)`, `max{i}(a, b)` (since 0.102.0): the prelude's `min`
    // and `max` (`{α} → α → α → α`, their instance left to search), as
    // `a ≤ b` is `≤`'s.
    if (_functionForms[head.ref] case final function?) {
      final (otherHead, otherArgs) = appSpine(other);
      if (otherHead is! IrConst ||
          otherHead.ref != function ||
          otherArgs.length != 3 ||
          !_searchFinds(args[1], args[0], _formClasses[head.ref]!)) {
        return null;
      }
      final operandType = typeOfTerm?.call(meta.instantiate(args[2]));
      if (operandType != null && !_unify(args[0], operandType)) return null;
      return mkApps(IrConst(function, span: head.span), [
        args[0],
        args[2],
        args[3],
      ]);
    }
    if (other is! IrBinary) return null;
    final op = _operatorForms[head.ref];
    if (op == null) return null;
    final IrBinaryOp written;
    final bool swapped;
    switch (other.op) {
      case final o when o == op:
        (written, swapped) = (op, false);
      case IrBinaryOp.ge when op == IrBinaryOp.le:
        (written, swapped) = (IrBinaryOp.ge, true);
      case IrBinaryOp.gt when op == IrBinaryOp.lt:
        (written, swapped) = (IrBinaryOp.gt, true);
      default:
        return null;
    }
    if (!_searchFinds(args[1], args[0], _formClasses[head.ref]!)) {
      return null;
    }
    final operandType = typeOfTerm?.call(meta.instantiate(args[2]));
    if (operandType != null && !_unify(args[0], operandType)) return null;
    // With its type recorded (since 0.129.0): at `OrderDual(α)` it is not
    // `other` at `α`, though the operands unify ([_orderTypesDiffer]).
    final at = args[0];
    return swapped
        ? IrBinary(written, args[3], args[2], at: at, span: form.span)
        : IrBinary(written, args[2], args[3], at: at, span: form.span);
  }

  /// The prelude's `max` and `min` (their instance left to search), each
  /// by its dual: what the other is at the order dual. For
  /// [_dualLatticeReduct].
  static final _dualFunctions = {
    ConstRef.std('max'): ConstRef.std('min'),
    ConstRef.std('min'): ConstRef.std('max'),
  };

  /// [t], `max(a, b)` at `OrderDual(α)` (the prelude's `max` applied to
  /// that type and two operands), as `min(a, b)` at `α`, and `min` as
  /// `max`; null otherwise (since 0.103.0). Mathlib's `OrderDual.instMax`
  /// is `⟨min⟩` at `α` (and `instMin` `⟨max⟩`), and Lean's search at
  /// `αᵒᵈ` finds it, its `Min α` the one search at `α` finds, unless a
  /// local instance at `αᵒᵈ` may provide the function ([competingInstance],
  /// asked with no root): then which one search takes is not known, and
  /// nothing is read. `OrderDual` is told by Lean name ([leanNameOf], by
  /// [_isOrderDual]), and only as written: the type argument is not
  /// reduced first.
  ///
  /// Only when [other] applies the dual function at a known type that is
  /// no order dual itself (`min` at `α`): the checker unfolds
  /// `OrderDual(α)` to `α` where it compares types, so the reduct `min` at
  /// `α` would meet `min` at `OrderDual(α)` too, and `max(a, b)` would
  /// meet `min(a, b)` at one type, which Lean rejects; a type still
  /// unknown would be solved at `α` and could be fixed at `OrderDual(α)`
  /// later by the same unfolding. For [_unify]'s fallback.
  IrTerm? _dualLatticeReduct(IrTerm t, IrTerm other) {
    final (head, args) = appSpine(t);
    if (head is! IrConst || args.length != 3) return null;
    final dual = _dualFunctions[head.ref];
    if (dual == null) return null;
    final type = meta.instantiate(args[0]);
    final (typeHead, typeArgs) = appSpine(type);
    if (!_isOrderDual(typeHead) || typeArgs.length != 1) return null;
    final (otherHead, otherArgs) = appSpine(other);
    if (otherHead is! IrConst ||
        otherHead.ref != dual ||
        otherArgs.length != 3) {
      return null;
    }
    // The other side's type, known and no order dual: one still unknown
    // would be solved at `α`, and a later constraint could fix it at
    // `OrderDual(α)` by unfolding.
    final (otherTypeHead, _) = appSpine(meta.instantiate(otherArgs[0]));
    if (otherTypeHead is IrMVar || _isOrderDual(otherTypeHead)) return null;
    final operatorClass = head.ref == ConstRef.std('max') ? 'Max' : 'Min';
    if (competingInstance?.call(null, type, operatorClass) ?? false) {
      return null;
    }
    return mkApps(IrConst(dual, span: head.span), [
      typeArgs.single,
      args[1],
      args[2],
    ]);
  }

  /// Whether [head] is Mathlib's `OrderDual`, told by Lean name
  /// ([leanNameOf]). For [_dualLatticeReduct] and [_dualParityDiffers].
  bool _isOrderDual(IrTerm head) =>
      head is IrConst && leanNameOf?.call(head.ref) == 'OrderDual';

  /// Whether [x] and [y] apply the same prelude `max` (or `min`) at type
  /// arguments written under a different parity of `OrderDual`s (`max` at
  /// `OrderDual(α)` against `max` at `α`; at `OrderDual(OrderDual(α))` it
  /// is `max` at `α` again), since 0.103.0. Mathlib's dual instances swap
  /// `max` and `min`, so the two differ, though structural unification
  /// would unfold `OrderDual(α)` to `α` and accept them. Only the
  /// `OrderDual`s written (after instantiation) are counted: a type still
  /// unknown is not read. For [_unify], before structural unification.
  bool _dualParityDiffers(IrTerm x, IrTerm y) {
    final (xHead, xArgs) = appSpine(x);
    final (yHead, yArgs) = appSpine(y);
    if (xHead is! IrConst ||
        yHead is! IrConst ||
        xHead.ref != yHead.ref ||
        !_dualFunctions.containsKey(xHead.ref) ||
        xArgs.isEmpty ||
        yArgs.isEmpty) {
      return false;
    }
    return dualParityDiffers(xArgs[0], yArgs[0]);
  }

  /// Whether the types [a] and [b] are written under a different parity of
  /// `OrderDual`s (`OrderDual(α)` against `α`; `OrderDual(OrderDual(α))`
  /// against `α` is the same parity), counting only the `OrderDual`s
  /// written after instantiation: a type still unknown counts none.
  /// Mathlib's dual instances reverse the order and swap `max` and `min`,
  /// so an operator at one is not the operator at the other, though
  /// unification unfolds `OrderDual(α)` to `α`. Since 0.115.0 inside
  /// compound types too, where their order is built from a part's: a Π's
  /// codomain (`α → OrderDual(α)` against `α → α`, whose pointwise orders
  /// differ; not its domain, which the pointwise order does not read) and
  /// a product's components (ordered componentwise). Another type
  /// constructor's arguments are not read (`Set(α)`'s order, `⊆`, does not
  /// depend on `α`'s). 0.103.0 compared only the outermost. For
  /// [_dualParityDiffers] (since 0.103.0), two order relations' types
  /// ([_orderTypesDiffer], since 0.115.0), and the elaborator's check of a
  /// relation Lean would read at another type (since 0.115.0; 0.106.0's
  /// check of an argument before).
  bool dualParityDiffers(IrTerm a, IrTerm b) {
    final (x, xDepth) = _withoutDuals(a);
    final (y, yDepth) = _withoutDuals(b);
    // The `OrderDual`s written outside count even around a type still
    // unknown (`OrderDual(?β)` against `α`, as since 0.103.0)…
    if (xDepth.isOdd != yDepth.isOdd) return true;
    // …but what such a type stands for is not read.
    if (appSpine(x).$1 is IrMVar || appSpine(y).$1 is IrMVar) return false;
    switch ((x, y)) {
      case (IrPi p, IrPi q):
        return dualParityDiffers(p.body, q.body);
      case (
        IrBinary(op: IrBinaryOp.prod, left: final xl, right: final xr),
        IrBinary(op: IrBinaryOp.prod, left: final yl, right: final yr),
      ):
        return dualParityDiffers(xl, yl) || dualParityDiffers(xr, yr);
      default:
        return false;
    }
  }

  /// [type] without the `OrderDual`s written outermost, each instantiated
  /// before it is read, and their number. For [dualParityDiffers].
  (IrTerm, int) _withoutDuals(IrTerm type) {
    var t = meta.instantiate(type);
    var n = 0;
    while (true) {
      final (head, args) = appSpine(t);
      if (!_isOrderDual(head) || args.length != 1) return (t, n);
      n++;
      t = meta.instantiate(args.single);
    }
  }

  /// Whether two order relations, [x] and [y], each with its type recorded
  /// ([IrBinary.at]), compare at types written under different `OrderDual`s
  /// ([dualParityDiffers]), since 0.115.0: `a ≤ b` at `α` is not `a ≤ b` at
  /// `OrderDual(α)`, the reverse order, though their operands unify, and
  /// their types too, by unfolding the synonym. A relation with no type
  /// recorded is not read. For [_unify]'s structural case.
  bool _orderTypesDiffer(IrBinary x, IrBinary y) {
    final xAt = x.at;
    final yAt = y.at;
    if (!x.op.isOrder || xAt == null || yAt == null) return false;
    return dualParityDiffers(xAt, yAt);
  }

  /// Whether two casts' operands, [x] and [y], are or may be of two number
  /// types (since 0.136.0), so solving one's metavariable by the other could
  /// give a natural number an integer's value. Where a type is not known,
  /// only operands with nothing to solve are compared. For [_unify]'s
  /// structural case.
  bool _castOperandsDiffer(IrTerm x, IrTerm y) {
    final a = meta.instantiate(x);
    final b = meta.instantiate(y);
    final aType = _castOperandType(a);
    final bType = _castOperandType(b);
    return aType == null || bType == null
        ? containsMVar(a) || containsMVar(b)
        : aType != bType;
  }

  /// The number type of a cast's operand [t], as far as its form tells it;
  /// null otherwise. For [_castOperandsDiffer] and [_finOrderMeets].
  IrTerm? _castOperandType(IrTerm t) {
    final type = switch (t) {
      IrMVar(:final id) => meta.typeOf(id),
      IrNatLit(:final type) => type,
      IrCoe(:final targetType) => targetType,
      IrBinary(:final op, :final left)
          when op.opClass == IrOpClass.arithmetic =>
        _castOperandType(left),
      IrUnary(:final operand) => _castOperandType(operand),
      _ => typeOfTerm?.call(t),
    };
    final known = type == null ? null : whnf(meta.instantiate(type));
    return known is IrConst ? known : null;
  }

  /// Whether [x] and [y], equal as written (`==`, which leaves
  /// [IrBinary.at] out), have order relations at the same positions whose
  /// types differ ([_orderTypesDiffer]): `a ≤ c` at `α` against `a ≤ c` at
  /// `OrderDual(α)`, which equality alone would accept (since 0.115.0). For
  /// [_unify]'s first test.
  bool _orderTypesDifferWithin(IrTerm x, IrTerm y) {
    final xs = _orderRelationsIn(x);
    if (xs.isEmpty) return false;
    final ys = _orderRelationsIn(y);
    // Equal terms have their relations at the same positions, as long as
    // the walk does not enter the recorded types, which one side may lack.
    if (xs.length != ys.length) return false;
    for (var i = 0; i < xs.length; i++) {
      if (_orderTypesDiffer(xs[i], ys[i])) return true;
    }
    return false;
  }

  /// The order relations in [t], pre-order, not those inside their own
  /// recorded types ([IrBinary.at]). For [_orderTypesDifferWithin].
  static List<IrBinary> _orderRelationsIn(IrTerm t) {
    final found = <IrBinary>[];
    void walk(IrTerm term) => transformTerm(term, (s, _) {
      if (s is IrBinary && s.op.isOrder) {
        found.add(s);
        // Its operands, not its type: returning the node stops the walk
        // from entering it.
        walk(s.left);
        walk(s.right);
        return s;
      }
      return null;
    });
    walk(t);
    return found;
  }

  /// Whether Lean's search for [operatorClass] at [carrier] finds
  /// [instance] (since 0.102.0): it is a local instance's
  /// ([_instanceRoot]), and no other local instance may provide
  /// [operatorClass] at [carrier] ([competingInstance]; search takes the
  /// most recent, which the checker does not track). For
  /// [_operatorOfForm].
  ///
  /// Also an instance left to search itself (since 0.129.0): `Mono(f)`,
  /// whose `Preorder(α)` is a hole, unfolds to `le{PreorderToLE{_}}(…)`,
  /// where search takes the same instance for both ([searchAgrees]).
  bool _searchFinds(IrTerm instance, IrTerm carrier, String operatorClass) {
    final (:root, :searchedClass) = _instanceRoot(instance);
    final type = meta.instantiate(carrier);
    return switch (root) {
      IrFVar() =>
        !(competingInstance?.call(root, type, operatorClass) ?? false),
      IrHole() =>
        searchAgrees?.call(
              type,
              operatorClass,
              searchedClass ?? operatorClass,
            ) ??
            true,
      // ℕ's own order (since 0.157.0), unless a local instance gives another.
      IrConst() =>
        _isNat(type) &&
            !(competingInstance?.call(null, type, operatorClass) ?? false),
      _ => false,
    };
  }

  /// Mathlib's and Lean's instances of ℕ's order, by Lean name: all one `≤` and
  /// one `<`, by `rfl`. For [_instanceRoot].
  static const _naturalOrders = {
    'instLENat',
    'instLTNat',
    'Nat.instPreorder',
    'Nat.instPartialOrder',
    'Nat.instLinearOrder',
  };

  /// What [instance] is projected from: a local or a hole (an instance left
  /// to search), itself or under a class's parent projections (`Preorder.toLE
  /// p`, `PartialOrder.toPreorder q`: an extern whose Lean name's last part
  /// is `to` and a class name, its structure value last), told by Lean name
  /// ([leanNameOf]), or (since 0.157.0) one of [_naturalOrders]; a null root for
  /// anything else. A free variable only:
  /// one bound inside the terms unified (an instance binder of a Π) has
  /// competitors [competingInstance] cannot see. `searchedClass` is the
  /// class the innermost projection projects from (`Preorder`), which a hole
  /// there is an instance of; null with no projection. For [_searchFinds].
  ({IrTerm? root, String? searchedClass}) _instanceRoot(IrTerm instance) {
    var t = whnf(meta.instantiate(instance));
    String? searchedClass;
    while (true) {
      if (t is IrFVar || t is IrHole) {
        return (root: t, searchedClass: searchedClass);
      }
      const none = (root: null, searchedClass: null);
      final (head, args) = appSpine(t);
      if (head is! IrConst) return none;
      final lean = leanNameOf?.call(head.ref);
      if (args.isEmpty) {
        return _naturalOrders.contains(lean)
            ? (root: head, searchedClass: searchedClass)
            : none;
      }
      if (lean == null) return none;
      // Not a projection, but the lattice of a linear order, whose `≤`, `<`,
      // `min` and `max` are that order's own (since 0.153.0).
      if (lean == 'instDistribLatticeOfLinearOrder') {
        searchedClass = 'LinearOrder';
        t = whnf(args.last);
        continue;
      }
      final dot = lean.lastIndexOf('.');
      if (dot < 0 || !_parentProjectionName.hasMatch(lean.substring(dot + 1))) {
        return none;
      }
      searchedClass = lean.substring(0, dot);
      t = whnf(args.last);
    }
  }

  /// The last part of a class's parent projection's Lean name (`toLE`,
  /// `toPreorder`). For [_instanceRoot].
  static final _parentProjectionName = RegExp(r'^to[A-Z]');

  /// [negation] (`¬p`) as the arrow `p → False` in [other]'s form — an
  /// implication, or a non-dependent Π (a hypothesis's type, `(h: p) →
  /// False`) — when [other] is such an arrow into `False`; null otherwise.
  /// For [_unify]'s `Not` fallback (since 0.78.0).
  static IrTerm? _negationAs(IrTerm negation, IrTerm other) {
    if (negation case IrUnary(op: IrUnaryOp.not, :final operand)) {
      const falsity = IrBoolProp(false);
      return switch (other) {
        IrBinary(op: IrBinaryOp.implies, right: IrBoolProp(value: false)) =>
          IrBinary(IrBinaryOp.implies, operand, falsity),
        IrPi(:final binder, body: IrBoolProp(value: false)) => IrPi(
          IrBinder(binder.name, operand),
          falsity,
        ),
        _ => null,
      };
    }
    return null;
  }

  /// Whether [t] is an unassigned metavariable applied to arguments (`?β
  /// (e x)`): what [_constantApproximation] solves. For [_unify].
  bool _isFlex(IrTerm t) {
    final (head, args) = appSpine(t);
    return args.isNotEmpty && head is IrMVar && !meta.isAssigned(head.id);
  }

  /// `P[a]` when [t] is `a ∈ {x: T | P}` (a set builder with no bound,
  /// which is `Set`'s, `setOf`), else null. For [_unify]'s fallback: one
  /// side reduced, against the other as it is. A bounded builder (`{x ∈ S
  /// | P}`, possibly a Finset's filter) is not reduced.
  ///
  /// `a ∉ {x: T | P}` likewise is `¬P[a]`.
  ///
  /// Since 0.89.0 the collection is read with what unfolds at its head
  /// unfolded ([_headUnfolded]: transparent externs, and definitions
  /// outside instance search — `SetRange(f)` is `{x | ∃ y: f(y) = x}`, so
  /// `f(a) ∈ SetRange(f)` is `∃ y: f(y) = f(a)`), and a `Set` class
  /// operation is its defining predicate ([_memberOfSetOperation]), as
  /// Lean unfolds both at default transparency.
  ///
  /// Since 0.135.0 `a ∈ ↑s`, the coercion `SetLike.coe` of a finite set, a
  /// subgroup or the like to a set, is `a ∈ s`: Mathlib's
  /// `SetLike.instMembership` is defined so (`SetLike.mem_coe` is
  /// `Iff.rfl`). Only at an instance left to search, which is the one `∈`
  /// takes, unless something in scope competes ([membershipCompetes]).
  IrTerm? _memberOfBuilder(IrTerm t) {
    if (t case IrBinary(
      op: final op && (IrBinaryOp.mem || IrBinaryOp.notMem),
      :final left,
      :final right,
    )) {
      final collection = _headUnfolded(right);
      final p = switch (collection) {
        IrSetOf(bound: null, :final predicate) => instantiate(predicate, left),
        _ =>
          _memberOfSetOperation(left, collection) ??
              _memberOfOpenSet(left, collection) ??
              switch (_coercedCollection(collection)) {
                final s? => IrBinary(IrBinaryOp.mem, left, s),
                null => null,
              },
      };
      if (p == null) return null;
      return op == IrBinaryOp.mem ? p : IrUnary(IrUnaryOp.not, p);
    }
    return null;
  }

  /// Lean's names of the open sets of a space and of what is read off them. For
  /// [_memberOfOpenSet], [_openSetAsSet] and [_functorObjReduct].
  static const _opens = 'TopologicalSpace.Opens';

  /// `x ∈ U` for an open set [collection] that says what its points are (since
  /// 0.158.0): `x ∈ s` for `⟨s, h⟩`, and `f x ∈ V` for the preimage
  /// `(Opens.map f).obj V`; null for any other. Mathlib's `Opens.mem_mk` and
  /// `Opens.mem_map`, both `Iff.rfl`. For [_memberOfBuilder].
  IrTerm? _memberOfOpenSet(IrTerm x, IrTerm collection) {
    final lean = leanNameOf;
    final (head, args) = appSpine(collection);
    if (lean == null || head is! IrConst) return null;
    final name = lean(head.ref);
    // {α} [TopologicalSpace α] (carrier) (is_open')
    if (name == '$_opens.mk' && args.length == 4) {
      return IrBinary(IrBinaryOp.mem, x, args[2]);
    }
    // {C} [Category C] {D} [Category D] (F) (V)
    if (name != _functorObj || args.length != 6) return null;
    // {X} {Y} (f)
    final (preimage, own) = appSpine(whnf(args[4]));
    if (preimage is! IrConst ||
        own.length != 3 ||
        lean(preimage.ref) != '$_opens.map') {
      return null;
    }
    final coe = siblingNamed?.call(head.ref, 'DFunLike.coe');
    final map = siblingNamed?.call(
      head.ref,
      'CategoryTheory.ConcreteCategory.hom',
    );
    if (coe == null || map == null) return null;
    const hole = IrHole();
    return IrBinary(
      IrBinaryOp.mem,
      // {F} {α} {β} [self] (f) (x), of {C} [Category C] {FC} {CC} [_] [_] {X}
      // {Y} (f): what is hidden is for the map itself to tell.
      mkApps(IrConst(coe), [
        hole,
        hole,
        hole,
        hole,
        mkApps(IrConst(map), [
          for (var i = 0; i < 6; i++) hole,
          own[0],
          own[1],
          own[2],
        ]),
        x,
      ]),
      args[5],
    );
  }

  /// The set an open set is, when [t] is one of the two ways Mathlib writes that
  /// and it can be told, else null (since 0.158.0): `s` for `↑⟨s, h⟩`, and `↑U`
  /// for `U.carrier`, which is the coercion by definition
  /// (`Opens.carrier_eq_coe`, `rfl`). For [_projectionReduct].
  IrTerm? _openSetAsSet(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    switch ((lean(head.ref), args.length)) {
      // {α} [TopologicalSpace α] (self): of `⟨s, h⟩` it is projected already.
      case ('$_opens.carrier', 3):
        final coe = siblingNamed?.call(head.ref, 'SetLike.coe');
        final opens = siblingNamed?.call(head.ref, _opens);
        return coe == null || opens == null
            ? null
            : mkApps(IrConst(coe), [
                mkApps(IrConst(opens), [args[0], args[1]]),
                args[0],
                const IrHole(),
                args[2],
              ]);
      // {A} {B} [SetLike A B] (a)
      case ('SetLike.coe', 4) when _isOwnSetLike(args[2], args[0]):
        final (mk, own) = appSpine(whnf(args[3]));
        return mk is IrConst && own.length == 4 && lean(mk.ref) == '$_opens.mk'
            ? own[2]
            : null;
      default:
        return null;
    }
  }

  /// Whether [instance], a `SetLike A B`, is left to search, or (since 0.158.0)
  /// the one the type [collection] (`A`) declares, `Opens.instSetLike`, which
  /// search finds. For [_coercedCollection] and [_openSetAsSet].
  bool _isOwnSetLike(IrTerm instance, IrTerm collection) {
    if (instance is IrHole) return true;
    final (head, _) = appSpine(whnf(instance));
    final (type, _) = appSpine(whnf(collection));
    if (head is! IrConst || type is! IrConst) return false;
    final name = leanNameOf?.call(type.ref);
    return name != null &&
        const {
          '.instSetLike',
          '.setLike',
        }.any((own) => leanNameOf?.call(head.ref) == '$name$own');
  }

  /// `s` when [collection] is `↑s`, Mathlib's `SetLike.coe {A} {B} [SetLike A
  /// B] (s: A)` at an instance left to search or the type's own, told by Lean
  /// name
  /// ([leanNameOf]), and nothing in scope gives `∈` at `A` another meaning
  /// ([membershipCompetes]); null otherwise. `a ∈ ↑s` is then `a ∈ s`. For
  /// [_memberOfBuilder] and [_coercedCollectionAgainst].
  IrTerm? _coercedCollection(IrTerm collection) {
    final (head, args) = appSpine(collection);
    if (head is! IrConst ||
        args.length != 4 ||
        leanNameOf?.call(head.ref) != 'SetLike.coe' ||
        !_isOwnSetLike(args[2], args[0]) ||
        _binderTypes.any(_givesMembership) ||
        (membershipCompetes?.call(meta.instantiate(args[0])) ?? false)) {
      return null;
    }
    return args[3];
  }

  /// Whether a binder of type [type], one [unify] is under, is an instance
  /// that may give `∈` (`∀ {m: Membership(G, S)}: a ∈ K`), or a family of
  /// them, at whatever type. [membershipCompetes] knows only the elaborator's
  /// locals, not these. For [_coercedCollection].
  bool _givesMembership(IrTerm type) {
    var t = whnf(type);
    while (t is IrPi) {
      t = whnf(t.body);
    }
    final (head, _) = appSpine(t);
    return head is IrConst &&
        const {'Membership', 'SetLike'}.contains(leanNameOf?.call(head.ref));
  }

  /// `s` when [collection] is `↑s` ([_coercedCollection]) and [other], the
  /// collection it is compared with, is unassigned and known to be no `Set`
  /// (`?t`, made for a parameter `{s: Finset(α)}`,
  /// `Finset.mem_cons_of_mem`'s): `↑s` is a set, so `?t` cannot be it, and
  /// the unifier checks no types when it assigns. Null otherwise. For
  /// [_coercedMembershipAgainst] and [_unifyBounds].
  IrTerm? _coercedCollectionAgainst(IrTerm collection, IrTerm other) {
    final t = whnf(other);
    final type = t is IrMVar ? meta.typeOf(t.id) : null;
    if (type == null) return null;
    final known = whnf(meta.instantiate(type));
    final (head, _) = appSpine(known);
    final isNoSet = switch (head) {
      // A synonym may be a `Set`.
      IrConst(:final ref) => ref != _set && _unfoldableHead(known) == null,
      // A type variable (`S` of `[SetLike S G]`) is none.
      IrFVar() => true,
      // A type not known yet may be one.
      _ => false,
    };
    return isNoSet ? _coercedCollection(whnf(collection)) : null;
  }

  /// [member] (`a ∈ ↑s`, `a ∉ ↑s`) as `a ∈ s`, `a ∉ s` when [other] is the
  /// same relation to a collection that cannot be the set `↑s`
  /// ([_coercedCollectionAgainst]); null otherwise. For [_unify], before the
  /// structural comparison.
  IrTerm? _coercedMembershipAgainst(IrTerm member, IrTerm other) {
    if (member is! IrBinary || other is! IrBinary || member.op != other.op) {
      return null;
    }
    if (member.op != IrBinaryOp.mem && member.op != IrBinaryOp.notMem) {
      return null;
    }
    final s = _coercedCollectionAgainst(member.right, other.right);
    return s == null ? null : IrBinary(member.op, member.left, s);
  }

  /// Unifies the bounds of two bounded quantifiers. `∀ x ∈ ↑s` is `∀ x ∈ s`,
  /// as `x ∈ ↑s` is `x ∈ s`: at once where the other bound is unknown and no
  /// set ([_coercedCollectionAgainst]), as [_coercedMembershipAgainst] does
  /// for `∈`, and otherwise once the bounds do not meet as written, as
  /// [_memberOfBuilder] does. For [_structural].
  bool _unifyBounds(IrTerm a, IrTerm b) {
    final mark = meta.assignmentCount;
    if (unify(
      _coercedCollectionAgainst(a, b) ?? a,
      _coercedCollectionAgainst(b, a) ?? b,
    )) {
      return true;
    }
    meta.rollback(mark);
    final uncoercedA = _coercedCollection(whnf(a));
    final uncoercedB = _coercedCollection(whnf(b));
    if (uncoercedA == null && uncoercedB == null) return false;
    return unify(uncoercedA ?? a, uncoercedB ?? b);
  }

  /// [t]'s weak-head normal form with what heads it unfolded, as
  /// [whnfUnfolded] does, but each unfolding spent from the budget of the
  /// [unify] call in progress ([_unfoldingsLeft]): a recursive extern
  /// whose arm unfolds to a membership in itself (`k + 1 ↦ {x | x ∈ F(k +
  /// 1)}`) would otherwise unfold, and be unified again, without end.
  /// Outside [unify] (no budget), [whnf] alone. For [_memberOfBuilder] and
  /// [_memberOfSetOperation] (since 0.89.0).
  IrTerm _headUnfolded(IrTerm t) {
    var x = whnf(t);
    while ((_unfoldingsLeft ?? 0) > 0 && _unfoldableHead(x) != null) {
      _unfoldingsLeft = _unfoldingsLeft! - 1;
      x = whnf(_unfold(x));
    }
    return x;
  }

  /// The argument `x` when [t] is `⇑(Equiv.refl α) x` (or of its inverse),
  /// else null (since 0.94.0): `DFunLike.coe` applied to its six
  /// arguments, its function Lean's `Equiv.refl`, at Lean's own instance (`EquivLike.toFunLike` of
  /// `Equiv.instEquivLike`, or a hole left to search, which finds it), all
  /// told by Lean name ([leanNameOf]). Lean's `Equiv.refl_apply` is `rfl`:
  /// the coercion unfolds through the instance to `Equiv.refl`'s `toFun`,
  /// `id`. The importer keeps a concrete equivalence's coercion folded, as
  /// Mathlib states it, so the checker cannot unfold it; this is that one
  /// reduction (`Set.equivOfEq_apply`'s proof argument, typed at
  /// `⇑(Equiv.refl α) ↑a ∈ t` where `↑a ∈ t` is expected). As for `Set`'s
  /// operations, a local instance is not told apart. For [_unify].
  IrTerm? _reflCoercionReduct(IrTerm t) {
    final lean = leanNameOf;
    final args = _equivCoercionArgs(t);
    if (lean == null || args == null) return null;
    String? leanHead(IrTerm u) {
      final (h, _) = appSpine(whnf(u));
      return h is IrConst ? lean(h.ref) : null;
    }

    // `Equiv.refl α`, or its inverse, `(Equiv.refl α).symm`, which Lean's
    // `Equiv.refl_symm` makes `Equiv.refl α` by `rfl`.
    final (e, eargs) = appSpine(whnf(args[4]));
    if (e is! IrConst) return null;
    final isRefl = switch (lean(e.ref)) {
      'Equiv.refl' => true,
      // {α} {β} (e: α ≃ β)
      'Equiv.symm' => eargs.length == 3 && leanHead(eargs[2]) == 'Equiv.refl',
      _ => false,
    };
    return isRefl ? args[5] : null;
  }

  /// The six arguments of [t] when it is a coercion of an equivalence
  /// applied (`DFunLike.coe {F} {α} {β} [inst] e x`, told by Lean name,
  /// [leanNameOf]) at Lean's own instance for `Equiv` (`EquivLike.toFunLike`
  /// of `Equiv.instEquivLike`, or a hole left to search, which finds it),
  /// else null. As for `Set`'s operations, a local instance is not told
  /// apart. For [_reflCoercionReduct] and [_literalCoercionReduct].
  List<IrTerm>? _equivCoercionArgs(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null) return null;
    final (head, args) = appSpine(whnf(t));
    // {F} {α} {β} [DFunLike F α β] (e: F) (x: α)
    if (head is! IrConst ||
        lean(head.ref) != 'DFunLike.coe' ||
        args.length != 6) {
      return null;
    }
    final instance = args[3];
    if (instance is! IrHole) {
      final (ih, iargs) = appSpine(whnf(instance));
      // {E} {α} {β} [EquivLike E α β]
      if (ih is! IrConst ||
          lean(ih.ref) != 'EquivLike.toFunLike' ||
          iargs.length != 4) {
        return null;
      }
      final (eh, _) = appSpine(whnf(iargs[3]));
      if (eh is! IrConst || lean(eh.ref) != 'Equiv.instEquivLike') return null;
    }
    return args;
  }

  /// `f(x)` when [t] is the coercion of an equivalence written out applied
  /// to `x` (`⇑e x`, [_equivCoercionArgs]), `e`'s head unfolding to
  /// `Equiv.mk α β f g l r` (an imported extern's, since 0.100.0:
  /// `Equiv.sigmaEquivProd`'s), β-reduced; `g(x)` under an odd number of
  /// `Equiv.symm`s (`⇑e.symm x`), whose fields Lean's `Equiv.symm` swaps.
  /// Null otherwise. Lean's coercion unfolds through the instance to the
  /// structure's `toFun`, so `⇑(Equiv.sigmaEquivProd α β) a` is `(a.1, a.2)`
  /// by `rfl`. Each unfolding is spent from [unify]'s budget
  /// ([_headUnfolded]), and given back when no `Equiv.mk` is found. For
  /// [_unify] (beside [_reflCoercionReduct]) and
  /// [_whnfCoercions].
  IrTerm? _literalCoercionReduct(IrTerm t) {
    final lean = leanNameOf;
    final args = _equivCoercionArgs(t);
    if (lean == null || args == null) return null;
    // The equivalence under its `Equiv.symm`s ({α} {β} (e: α ≃ β)), and
    // whether there is an odd number of them.
    var e = whnf(args[4]);
    var inverted = false;
    while (true) {
      final (h, hargs) = appSpine(e);
      if (h is! IrConst || lean(h.ref) != 'Equiv.symm' || hargs.length != 3) {
        break;
      }
      e = whnf(hargs[2]);
      inverted = !inverted;
    }
    // {α} {β} (toFun) (invFun) (left_inv) (right_inv)
    // What unfolding `e` spends is given back when it is no `Equiv.mk`
    // (`Equiv.trans`, opaque): a reading that found nothing leaves the
    // later fallbacks their budget, as [_unify]'s membership reading does.
    final budget = _unfoldingsLeft;
    final (mk, fields) = appSpine(_headUnfolded(e));
    if (mk is! IrConst || lean(mk.ref) != 'Equiv.mk' || fields.length != 6) {
      _unfoldingsLeft = budget;
      return null;
    }
    return whnf(IrApp(fields[inverted ? 3 : 2], args[5], span: t.span));
  }

  /// [t]'s weak-head normal form ([whnf]) with a coercion of `Equiv.refl` or
  /// of an equivalence written out at its head reduced, as often as there
  /// is one ([_reflCoercionReduct], [_literalCoercionReduct]): how Lean's
  /// `whnf` reads a projection's structure value (since 0.100.0), so
  /// `(⇑(Equiv.sigmaEquivProd α β) a).1` is `a.1`
  /// (`Equiv.sigmaAssocProd_apply_fst`). For [_projectionReduct].
  IrTerm _whnfCoercions(IrTerm t) {
    var x = whnf(t);
    while (true) {
      final reduct = _reflCoercionReduct(x) ?? _literalCoercionReduct(x);
      if (reduct == null) return x;
      x = whnf(reduct);
    }
  }

  /// Mathlib's forgetful maps between bundled maps whose coercion is the
  /// argument's own, by `rfl` (`RelIso.coe_toRelEmbedding`,
  /// `RelEmbedding.coe_toEmbedding`, `RelIso.coe_toEquiv`,
  /// `RelEmbedding.coe_toRelHom`, `Equiv.coe_toEmbedding`,
  /// `OrderIso.coe_toOrderEmbedding`): each takes the map last, with its
  /// number of arguments fully applied (`RelIso.toEquiv {α β r s} f`: 5),
  /// so a partial application's last argument is never taken for the map.
  /// For [_forgetfulCoercionsMeet].
  static const _forgetfulMaps = {
    'RelIso.toRelEmbedding': 5,
    'RelEmbedding.toEmbedding': 5,
    'RelIso.toEquiv': 5,
    'RelEmbedding.toRelHom': 5,
    'Equiv.toEmbedding': 3,
    'OrderIso.toOrderEmbedding': 5,
    // Of algebra's maps (since 0.157.0), each confirmed by Lean's `rfl`.
    'MonoidHom.toOneHom': 5,
    'MonoidHom.toMulHom': 5,
    'MonoidHomClass.toMonoidHom': 8,
    'AddMonoidHomClass.toAddMonoidHom': 8,
    'MulEquiv.toMonoidHom': 5,
    'MulEquiv.toEquiv': 5,
    'AddEquiv.toAddMonoidHom': 5,
    'AddEquiv.toEquiv': 5,
    'Submonoid.LocalizationMap.toMonoidHom': 6,
    'AddSubmonoid.LocalizationMap.toAddMonoidHom': 6,
    'RingHom.toMonoidHom': 5,
    'RingHom.toAddMonoidHom': 5,
    'RingHomClass.toRingHom': 8,
    'RingEquiv.toRingHom': 5,
    'RingEquiv.toEquiv': 7,
    'RingEquiv.toMulEquiv': 7,
    'RingEquiv.toAddEquiv': 7,
    'AlgHom.toRingHom': 9,
    'AlgHom.toLinearMap': 9,
    "AlgHom.toMonoidHom'": 9,
    'AlgHomClass.toAlgHom': 12,
    'AlgEquiv.toAlgHom': 9,
    'AlgEquiv.toRingEquiv': 9,
    'AlgEquiv.toLinearEquiv': 9,
    'LinearMap.toAddMonoidHom': 12,
    'LinearEquiv.toLinearMap': 15,
    'LinearEquiv.toAddEquiv': 15,
    'LinearEquiv.toEquiv': 15,
    'ContinuousLinearMap.toLinearMap': 14,
    'ContinuousLinearEquiv.toContinuousLinearMap': 17,
    'LinearIsometry.toLinearMap': 12,
    'LinearIsometry.toContinuousLinearMap': 12,
    'LinearIsometryEquiv.toLinearEquiv': 15,
    'Homeomorph.toEquiv': 5,
  };

  /// Whether [x] and [y] are proofs of one proposition, unifying their
  /// types if so (since 0.103.0): Lean's proof irrelevance, by which any
  /// two proofs of a proposition are definitionally equal
  /// (`InfHom.dual`'s inverse states `InfHom.dual._proof_3 f` where its
  /// `_proof_1`'s statement has `f.map_sup'`). Only for applications of
  /// two different constants whose types [typeOfTerm] tells (theorems
  /// applied, the cheap case) and that are propositions by their form
  /// ([isPropositionForm]); a type the checker cannot tell is a
  /// proposition is never taken for one. One of the two may be a hypothesis
  /// (since 0.155.0): `d k w`, `w : f ≫ k = 0`, where the reduction of a
  /// colimit's universal property has `d s.π s.condition`, `s` the cofork of
  /// `k` and `w`. For [_unify].
  bool _proofsMeet(IrTerm x, IrTerm y) {
    final typeOf = typeOfTerm;
    if (typeOf == null) return false;
    final xs = whnf(meta.instantiate(x));
    final ys = whnf(meta.instantiate(y));
    final (xHead, _) = appSpine(xs);
    final (yHead, _) = appSpine(ys);
    // The same head is structural unification's: the arguments decide.
    switch ((xHead, yHead)) {
      case (IrConst(ref: final a), IrConst(ref: final b)) when a != b:
      case (IrConst(), IrFVar()) || (IrFVar(), IrConst()):
        break;
      default:
        return false;
    }
    final xType = typeOf(xs);
    final yType = typeOf(ys);
    if (xType == null || yType == null) return false;
    if (!isPropositionForm(xType) || !isPropositionForm(yType)) {
      return false;
    }
    return _unify(xType, yType);
  }

  /// Whether [x] and [y] build one structure (`Functor.mk`, told by Lean
  /// name) from the same data, unifying it (since 0.144.0): their proofs then
  /// prove the same propositions, so they are equal by Lean's proof
  /// irrelevance, and nothing unfolds to compare what they state (`(F ⋙
  /// G).op` against `F.op ⋙ G.op`, whose laws would each unfold both). A
  /// proof is an argument whose parameter's type is a proposition by its form
  /// ([isPropositionForm]); one that still holds a metavariable is compared,
  /// as elsewhere, to solve it. For [_unify], before the comparison of every
  /// argument, which decides where this fails.
  bool _structuresMeet(IrTerm x, IrTerm y) {
    final (xHead, xs) = appSpine(x);
    final (yHead, ys) = appSpine(y);
    if (xHead is! IrConst ||
        yHead is! IrConst ||
        xHead.ref != yHead.ref ||
        xs.length != ys.length ||
        !(leanNameOf?.call(xHead.ref)?.endsWith('.mk') ?? false)) {
      return false;
    }
    var type = typeOfTerm?.call(xHead);
    final data = <(IrTerm, IrTerm)>[];
    var proofs = 0;
    for (var i = 0; i < xs.length; i++) {
      if (type is! IrPi) return false;
      if (isPropositionForm(type.binder.type) &&
          !_hasUnsolved(xs[i]) &&
          !_hasUnsolved(ys[i])) {
        proofs++;
      } else {
        data.add((xs[i], ys[i]));
      }
      type = type.body;
    }
    return proofs > 0 && data.every((pair) => unify(pair.$1, pair.$2));
  }

  /// Whether [t] holds a metavariable not yet assigned. For
  /// [_structuresMeet].
  bool _hasUnsolved(IrTerm t) {
    var found = false;
    visitTerm(meta.instantiate(t), (u, _) => found = found || u is IrMVar);
    return found;
  }

  /// Whether [type] is a proposition by its form: under its Πs and `∀`s,
  /// a relation (`=`, `≤`, `∈`, …), a connective, a negation, a quantifier
  /// or `True`/`False`. Since 0.152.0 also a constant applied to all its
  /// parameters and declared to give a proposition
  /// (`IsTopologicalAddGroup(W)`, `FunctionLeftInverse(…)`). This tells less
  /// than Lean would (a variable's application may be a proposition too),
  /// never more. For [_proofsMeet], and the elaborator's `_` for a proof in an
  /// unfolding (since 0.148.0).
  bool isPropositionForm(IrTerm type) {
    var t = whnf(meta.instantiate(type));
    while (true) {
      switch (t) {
        case IrPi(:final body):
          t = body;
        case IrQuant(kind: IrQuantKind.forall, :final body):
          t = body;
        case IrBinary(:final op):
          return op.opClass == IrOpClass.logic ||
              op.opClass == IrOpClass.relation;
        case IrUnary(op: IrUnaryOp.not) || IrBoolProp() || IrQuant():
          return true;
        case IrConst() || IrApp():
          return _isDeclaredProposition(t);
        default:
          return false;
      }
    }
  }

  /// Whether [t] is a constant applied to as many arguments as its declared
  /// type has parameters, that type giving `Prop` (since 0.152.0). Read off the
  /// declaration alone, so [t] may be under binders. For [isPropositionForm].
  bool _isDeclaredProposition(IrTerm t) {
    final (head, args) = appSpine(t);
    if (head is! IrConst) return false;
    var declared = typeOfTerm?.call(head);
    for (var i = 0; i < args.length; i++) {
      if (declared is! IrPi) return false;
      declared = declared.body;
    }
    return declared == IrSort.prop;
  }

  /// Whether [coercion] is a bundled map's coercion at an instance left to
  /// search (`DFunLike.coe {F} {α} {β} [_] f x…`, told by Lean name,
  /// [leanNameOf]) and [other] the `toFun` field of `F`'s own structure
  /// (`SupHom.toFun {α β} [Max α] [Max β] f x…` where `F` is `SupHom(α, β)`,
  /// told by Lean name: `F`'s head's and `.toFun`) applied to the same map
  /// and arguments; unifies them if so (since 0.103.0; `F`'s arguments
  /// with the field's leading parameters, as many, then the map and its
  /// arguments pairwise). Not by [projectionOf], which reads `toFun` only
  /// at its constructor. Mathlib's bundled maps coerce by their `toFun`
  /// (`instance : FunLike (SupHom α β) α β where coe := SupHom.toFun`),
  /// the instance search finds at `F`, so `f.toFun x = ⇑f x` is `rfl`
  /// (`InfHom.dual`'s proofs: `f.map_sup'` states `f.toFun`, `InfHom.mk`'s
  /// field `⇑f`). The checker does not read that instance: this holds for
  /// a structure whose coercion is its `toFun`, which Mathlib's are by
  /// convention; Lean's check is what decides. Not at a stated instance (a
  /// local one may coerce otherwise), nor at `F` as anything but that
  /// structure applied (a synonym, `OrderIso`, is not unfolded to find
  /// one). A failure may have assigned part of the way: [_unify] undoes
  /// it. For [_unify], either way round.
  bool _coercionAsToFun(IrTerm coercion, IrTerm other) {
    final lean = leanNameOf;
    if (lean == null) return false;
    final (head, args) = appSpine(whnf(coercion));
    // {F} {α} {β} [DFunLike F α β] (f: F) (x…)
    if (head is! IrConst ||
        lean(head.ref) != 'DFunLike.coe' ||
        args.length < 5 ||
        args[3] is! IrHole) {
      return false;
    }
    final (toFun, toFunArgs) = appSpine(whnf(other));
    if (toFun is! IrConst) return false;
    final (structure, structureArgs) = appSpine(meta.instantiate(args[0]));
    if (structure is! IrConst) return false;
    final structureName = lean(structure.ref);
    // The field takes the structure's parameters (as many as `F` has
    // arguments), then the map and the coercion's arguments.
    final params = structureArgs.length;
    if (structureName == null ||
        lean(toFun.ref) != '$structureName.toFun' ||
        toFunArgs.length != params + args.length - 4) {
      return false;
    }
    for (var k = 0; k < params; k++) {
      if (!_unify(structureArgs[k], toFunArgs[k])) return false;
    }
    // The map and its arguments: the coercion's from its fifth, the
    // field's after the structure's parameters.
    for (var k = 4; k < args.length; k++) {
      if (!_unify(args[k], toFunArgs[params + k - 4])) return false;
    }
    // The coercion's domain and family are the field's at the map
    // (`(a: α) → β`, as [typeOfTerm] tells it): solved where unknown,
    // checked where stated.
    final field = typeOfTerm?.call(
      meta.instantiate(mkApps(toFun, toFunArgs.sublist(0, params + 1))),
    );
    final fieldType = field == null ? null : whnf(field);
    if (fieldType case IrPi(:final binder, :final body)) {
      if (!_unify(args[1], binder.type)) return false;
      if (!_unify(args[2], IrLam(IrBinder(binder.name, binder.type), body))) {
        return false;
      }
    }
    return true;
  }

  /// Whether [x] and [y] are coercions (`DFunLike.coe {F} {α} {β} [inst]
  /// e …`, told by Lean name, at instances left to search) of the same
  /// map once [_forgetfulMaps] are stripped from either (`⇑(f.toRelEmbedding)`
  /// meets `⇑f`), at the same domain, family and arguments; unifies them
  /// if so (since 0.99.0). Lean's `coe_to…` lemmas are `rfl`: each instance
  /// coerces through the map's own `toFun`. Only when a side has one to
  /// strip (else structural unification decides, as before), and only at
  /// holes for the instances, or the type's own: a local instance may coerce
  /// otherwise. For
  /// [_unify] (`OrderIso.equivEmbeddingSurjective_apply`'s `Surjective(⇑f)`
  /// where `Surjective(⇑(f.toRelEmbedding))` is expected).
  bool _forgetfulCoercionsMeet(IrTerm x, IrTerm y) {
    final lean = leanNameOf;
    if (lean == null) return false;
    // Whether [instance] is left to search, or (since 0.157.0) is the one a
    // type of maps ([maps]) declares, `MonoidHom.instFunLike`: each has one, by
    // the map's `toFun`. An equivalence's is taken from its `EquivLike`.
    bool isOwn(IrTerm instance, IrTerm maps) {
      if (instance is IrHole) return true;
      final (head, own) = appSpine(whnf(instance));
      final (type, _) = appSpine(whnf(maps));
      if (head is! IrConst || type is! IrConst) return false;
      final name = lean(head.ref);
      if (name == 'EquivLike.toFunLike' && own.isNotEmpty) {
        return isOwn(own.last, maps);
      }
      final structure = lean(type.ref);
      return structure != null && (name?.startsWith('$structure.') ?? false);
    }

    List<IrTerm>? coercion(IrTerm t) {
      final (head, args) = appSpine(whnf(t));
      if (head is! IrConst ||
          lean(head.ref) != 'DFunLike.coe' ||
          args.length < 5 ||
          !isOwn(args[3], args[0])) {
        return null;
      }
      return args;
    }

    // The map with every forgetful map around it stripped, and whether
    // there was one.
    (IrTerm, bool) stripped(IrTerm e) {
      var map = e;
      var any = false;
      while (true) {
        final (head, args) = appSpine(whnf(map));
        if (head is! IrConst || _forgetfulMaps[lean(head.ref)] != args.length) {
          return (map, any);
        }
        map = args.last;
        any = true;
      }
    }

    final xs = coercion(x), ys = coercion(y);
    if (xs == null || ys == null || xs.length != ys.length) return false;
    final (xMap, xStripped) = stripped(xs[4]);
    final (yMap, yStripped) = stripped(ys[4]);
    if (!xStripped && !yStripped) return false;
    // Both maps known: two known maps meet only when they are one map, of
    // one structure. A metavariable would take the other side's map whatever
    // its structure (`?e: Equiv(α, β)` given a `RelIso`, which Lean wants
    // as `f.toEquiv`).
    bool unknown(IrTerm m) => appSpine(whnf(meta.instantiate(m))).$1 is IrMVar;
    if (unknown(xMap) || unknown(yMap)) return false;
    if (!_unify(xs[1], ys[1]) || !_unify(xs[2], ys[2])) return false;
    if (!_unify(xMap, yMap)) return false;
    for (var i = 5; i < xs.length; i++) {
      if (!_unify(xs[i], ys[i])) return false;
    }
    return true;
  }

  /// `e` when [t] is `(e.symm).symm`, Lean's `Equiv.symm` applied to its
  /// three arguments (`{α} {β} (e: α ≃ β)`) twice, told by Lean name
  /// ([leanNameOf]); else null (since 0.97.0). Lean's `Equiv.symm_symm` is
  /// `rfl`: `Equiv.symm` rebuilds the structure from `e`'s fields swapped,
  /// so twice gives `e`'s fields back, which structure η makes `e`. The
  /// importer keeps `Equiv.symm` folded, so the checker cannot see it; this
  /// is that one reduction (`Equiv.piCongrLeft`'s body, `(piCongrLeft' P
  /// e.symm).symm`, whose type mentions `⇑e.symm.symm` where `⇑e` is
  /// expected). For [_unify], beside [_reflCoercionReduct].
  IrTerm? _symmSymmReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null) return null;
    final (outer, outerArgs) = appSpine(whnf(t));
    if (outer is! IrConst ||
        lean(outer.ref) != 'Equiv.symm' ||
        outerArgs.length != 3) {
      return null;
    }
    final (inner, innerArgs) = appSpine(whnf(outerArgs[2]));
    if (inner is! IrConst ||
        lean(inner.ref) != 'Equiv.symm' ||
        innerArgs.length != 3) {
      return null;
    }
    return innerArgs[2];
  }

  /// `Set`'s std reference, for the type tests of [_memberOfSetOperation]
  /// and [_isSetValued].
  static const _set = ConstRef.std('Set');

  /// `Finset`'s std reference, for [_setOrderAsSubset].
  static const _finset = ConstRef.std('Finset');

  /// Whether [t] is shown to be a `Set` (since 0.91.0): a set builder
  /// with no bound, a set literal (`{a, b}` is always a `Set`), a
  /// coercion to `Set(T)`, a `∪`/`∩`/`\` either operand of which is one
  /// (both operands have the operation's type), or a term whose type is
  /// `Set(T)`: a bound variable's by its binder ([_binderTypes]), any
  /// other's by [typeOfTerm]. False when that cannot be told (no
  /// [typeOfTerm], a hole): the operation is then not read. For
  /// [_memberOfSetOperation].
  bool _isSetValued(IrTerm t) {
    bool isSetType(IrTerm? type) {
      if (type == null) return false;
      final (head, _) = appSpine(whnf(meta.instantiate(type)));
      return head is IrConst && head.ref == _set;
    }

    final x = whnf(t);
    switch (x) {
      case IrSetOf(bound: null) || IrSetLit():
        return true;
      case IrCoe(:final targetType):
        return isSetType(targetType);
      case IrBinary(
        op: IrBinaryOp.union || IrBinaryOp.inter || IrBinaryOp.setMinus,
        :final left,
        :final right,
      ):
        return _isSetValued(left) || _isSetValued(right);
      // A binder's type sits under the binders after it: shifted past
      // them, as [_binderTypes] holds them (each under those before it).
      case IrBVar(:final index) when index < _binderTypes.length:
        return isSetType(
          shiftLooseBVars(
            _binderTypes[_binderTypes.length - 1 - index],
            index + 1,
          ),
        );
      default:
        return isSetType(typeOfTerm?.call(meta.instantiate(x)));
    }
  }

  /// [relation] as `⊆` when it is `a ≤ b` recorded at `Set(T)` or
  /// `Finset(T)` ([IrBinary.at]) and [other] is a `⊆` (since 0.116.0); null otherwise.
  /// Mathlib's `Set.instLE` is `Set.Subset`, and `≤` leaves its instance to
  /// Lean's search, which finds that one (the importer reads `≤` at
  /// `Set.instLE` as `⊆`, and `≤` at any other instance as `le{i}(a, b)`).
  /// Only against a `⊆`: two `≤`s compare as they are. For [_unify]'s
  /// fallbacks: `OrderIso(Set(α), β)` unfolds to a `RelIso` of `≤` at
  /// `Set(α)`, which `Set.memOrderIso_apply`'s `RelIso` of `⊆` meets.
  ///
  /// Also `le{i}(a, b)` at `Set(T)` whose `i` is left to search (since
  /// 0.129.0: `Monotone(f)` of an `f: Set(α) → Set(α)`, which unfolds to
  /// `le{PreorderToLE{_}}(a, b)`), while no local instance may provide the
  /// `≤` there ([setOperatorCompetes]).
  ///
  /// The same at `Finset(T)` since 0.131.0, when the importer began to read
  /// its `≤` (`Finset.instPartialOrder`'s, which is `⊆`) as `⊆` too:
  /// `Finset.mapEmbedding`'s order embedding is of `≤`, and its uses are
  /// stated with `⊆`.
  IrTerm? _setOrderAsSubset(IrTerm relation, IrTerm other) {
    bool isCollection(IrTerm head) =>
        head is IrConst && (head.ref == _set || head.ref == _finset);
    if (other is IrBinary && other.op == IrBinaryOp.subset) {
      final (form, args) = appSpine(relation);
      // {α} [self] (a) (b)
      if (form is IrConst &&
          args.length == 4 &&
          _operatorForms[form.ref] == IrBinaryOp.le &&
          _instanceRoot(args[1]).root is IrHole) {
        final type = whnf(meta.instantiate(args[0]));
        final (head, typeArgs) = appSpine(type);
        if (isCollection(head) &&
            typeArgs.length == 1 &&
            !(setOperatorCompetes?.call(type, 'LE') ?? false)) {
          return IrBinary(
            IrBinaryOp.subset,
            args[2],
            args[3],
            span: relation.span,
          );
        }
      }
    }
    if (relation
        case IrBinary(
          op: IrBinaryOp.le,
          :final left,
          :final right,
          at: final at?,
        )
        when other is IrBinary && other.op == IrBinaryOp.subset) {
      final type = whnf(meta.instantiate(at));
      final (head, args) = appSpine(type);
      // Not where a local instance may provide the `≤` (since 0.131.0): with
      // `o: LE(Set(α))` in scope, `h: s ≤ t` is `o`'s, not the inclusion
      // that an imported constant's `s ⊆ t` is.
      if (isCollection(head) &&
          args.length == 1 &&
          !(setOperatorCompetes?.call(type, 'LE') ?? false)) {
        return IrBinary(IrBinaryOp.subset, left, right, span: relation.span);
      }
      return _subobjectOrderAsSubset(relation, type, left, right);
    }
    return null;
  }

  /// Mathlib's types of subobjects whose order is, by definition, the inclusion
  /// of their sets, by Lean name. For [_subobjectOrderAsSubset].
  static const _subobjectsByInclusion = {
    'AddSubgroup',
    'AddSubmonoid',
    'AffineSubspace',
    'Ideal',
    'Subalgebra',
    'Subgroup',
    'Submodule',
    'Submonoid',
    'Subring',
    'Subsemiring',
    'TopologicalSpace.Opens',
  };

  /// `↑a ⊆ ↑b` for [relation], `a ≤ b` ([left], [right]) between two subobjects
  /// of [type], one of [_subobjectsByInclusion] (since 0.159.0); null for any
  /// other type, and where a local instance may order it. `Set.inclusion h` takes
  /// an `h : S₁ ≤ S₂` so, by `rfl`. For [_setOrderAsSubset].
  IrTerm? _subobjectOrderAsSubset(
    IrTerm relation,
    IrTerm type,
    IrTerm left,
    IrTerm right,
  ) {
    final (head, _) = appSpine(type);
    if (head is! IrConst ||
        !_subobjectsByInclusion.contains(leanNameOf?.call(head.ref)) ||
        (setOperatorCompetes?.call(type, 'LE') ?? false)) {
      return null;
    }
    final coe = siblingNamed?.call(head.ref, 'SetLike.coe');
    if (coe == null) return null;
    // {A} {B} [SetLike A B] (a)
    IrTerm asSet(IrTerm a) =>
        mkApps(IrConst(coe), [type, const IrHole(), const IrHole(), a]);
    return IrBinary(
      IrBinaryOp.subset,
      asSet(left),
      asSet(right),
      span: relation.span,
    );
  }

  /// [t], `max(a, b)` (or `min`) at `Set(T)` or `Finset(T)`, as `a ∪ b` (or
  /// `a ∩ b`) when [other] is that operator; null otherwise (since 0.131.0).
  /// Beside [_setOrderAsSubset]: the importer reads both collections' `max`
  /// and `min` as `∪` and `∩`, and a constant's generic parameter
  /// (`SupHom.mk`'s `∀ a b: f(max(a, b)) = …`) used at one has `max`. Also
  /// `max{i}(a, b)` whose `i` is left to search. Only while no local
  /// instance may provide it there ([setOperatorCompetes]). For [_unify].
  IrTerm? _latticeAsSetOperator(IrTerm t, IrTerm other) {
    if (other is! IrBinary) return null;
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    // {α} (a) (b), or the form at an instance: {α} [self] (a) (b).
    final form = _functionForms[head.ref];
    if (args.length != (form == null ? 3 : 4)) return null;
    if (form != null && _instanceRoot(args[1]).root is! IrHole) return null;
    final (op, operatorClass) = switch ((form ?? head.ref).name) {
      'max' => (IrBinaryOp.union, 'Max'),
      'min' => (IrBinaryOp.inter, 'Min'),
      _ => (null, null),
    };
    if (op == null || other.op != op || !(form ?? head.ref).isStd) return null;
    final type = whnf(meta.instantiate(args[0]));
    final (typeHead, typeArgs) = appSpine(type);
    if (typeHead is! IrConst ||
        (typeHead.ref != _set && typeHead.ref != _finset) ||
        typeArgs.length != 1 ||
        (setOperatorCompetes?.call(type, operatorClass!) ?? false)) {
      return null;
    }
    return IrBinary(op, args[args.length - 2], args.last, span: t.span);
  }

  /// What [element] `∈` [collection] is by definition when [collection] is
  /// one of Lean's class operations at `Set` (since 0.89.0), told by its
  /// Lean name ([leanNameOf]); null otherwise:
  /// - `insert a s` (`Insert.insert`): `x = a ∨ x ∈ s`, as `Set.insert`
  ///   is `{b | b = a ∨ b ∈ s}`;
  /// - `{a}` (`Singleton.singleton`): `x = a`;
  /// - `sᶜ` (`Compl.compl`): `¬x ∈ s`.
  ///
  /// The operation is at `Set` when its type argument is `Set(T)` (read
  /// as the collection is, [_headUnfolded]), and at Lean's global instance
  /// when its instance argument is a hole (left to Lean's search, which
  /// finds it): a stated instance is not read. As for `Option`
  /// ([_optionMembershipAs]), a local instance on `Set` is not told apart
  /// from the global one. Each operation by either Lean name: its own, or
  /// the root one Lean exports it as (`insert`, as `some` for
  /// `Option.some`). For [_memberOfBuilder].
  IrTerm? _memberOfSetOperation(IrTerm element, IrTerm collection) {
    // `∪`, `∩` and `\` of sets (since 0.91.0), as `Set.union`, `inter`
    // and `diff` are defined: `{a | a ∈ s ∨ a ∈ t}`, `{a | a ∈ s ∧ a ∈ t}`,
    // `{a | a ∈ s ∧ a ∉ t}`. Only shown to be a `Set`'s ([_isSetValued]):
    // a `Finset`'s membership in them is no definitional `∨`/`∧`.
    if (collection
        case IrBinary(
          op: final op &&
              (IrBinaryOp.union || IrBinaryOp.inter || IrBinaryOp.setMinus),
          :final left,
          :final right,
        )
        when _isSetValued(collection)) {
      final inLeft = IrBinary(IrBinaryOp.mem, element, left);
      final inRight = IrBinary(IrBinaryOp.mem, element, right);
      return switch (op) {
        IrBinaryOp.union => IrBinary(IrBinaryOp.or, inLeft, inRight),
        IrBinaryOp.inter => IrBinary(IrBinaryOp.and, inLeft, inRight),
        _ => IrBinary(IrBinaryOp.and, inLeft, IrUnary(IrUnaryOp.not, inRight)),
      };
    }
    final (head, args) = appSpine(collection);
    if (head is! IrConst) return null;
    bool atSet(int type, int instance) {
      if (args[instance] is! IrHole) return false;
      final (h, _) = appSpine(_headUnfolded(args[type]));
      return h is IrConst && h.ref == _set;
    }

    IrTerm eq(IrTerm a) => IrBinary(IrBinaryOp.eq, element, a);
    IrTerm mem(IrTerm s) => IrBinary(IrBinaryOp.mem, element, s);
    return switch ((leanNameOf?.call(head.ref), args.length)) {
      // {α} {γ} [Insert α γ] (a: α) (s: γ)
      ('Insert.insert' || 'insert', 5) when atSet(1, 2) => IrBinary(
        IrBinaryOp.or,
        eq(args[3]),
        mem(args[4]),
      ),
      // {α} {β} [Singleton α β] (a: α)
      ('Singleton.singleton' || 'singleton', 4) when atSet(1, 2) => eq(args[3]),
      // {α} [Compl α] (s: α)
      ('Compl.compl' || 'compl', 3) when atSet(0, 1) => IrUnary(
        IrUnaryOp.not,
        mem(args[2]),
      ),
      _ => null,
    };
  }

  /// [flex], an unassigned metavariable applied to one argument `t`,
  /// against [member], `t' ∈ s` with `t` and `t'` unifiable: `?p := λ x ↦
  /// x ∈ s` (not `∉`, which Lean's does not solve so), as Lean's unifier
  /// solves `?p t =?=
  /// Membership.mem s t'` by first-order approximation (the application's
  /// last argument against `t`, its function against `?p`). Its binder is
  /// typed by the metavariable's own type, else a hole. False when the
  /// shapes do not match, `s` mentions the metavariable, or `t` and `t'`
  /// do not unify. For [_unify] (since 0.93.0: `Subtype.coind f h`'s
  /// `?p (f a)` against `h`'s `f a ∈ p`), before the constant
  /// approximation, which keeps the membership as written but cannot
  /// abstract `f a`.
  bool _membershipApproximation(IrTerm flex, IrTerm member) {
    final (head, args) = appSpine(flex);
    if (args.length != 1 || head is! IrMVar || meta.isAssigned(head.id)) {
      return false;
    }
    // `∈` only: Lean's `a ∉ s` is `Not (Membership.mem s a)`, whose
    // first-order approximation against `?p t` has no solution.
    if (member case IrBinary(op: IrBinaryOp.mem, :final left, :final right)) {
      // A collection under a binder `?p` is not under (`g(a)`, `a` bound
      // where `?p` was made) cannot be in its solution, as Lean's local
      // context would not have it; [_constantApproximation] refuses alike.
      if (hasLooseBVars(meta.instantiate(right))) return false;
      if (!unify(args.single, left)) return false;
      // The occurs check after the element is unified, which may solve a
      // metavariable of the collection (as Lean checks the assignment).
      final s = meta.instantiate(right);
      var occurs = false;
      visitTerm(s, (t, _) {
        if (t is IrMVar && t.id == head.id) occurs = true;
      });
      if (occurs) return false;
      final type = meta.typeOf(head.id);
      final pi = type == null ? null : whnf(meta.instantiate(type));
      final binderType = pi is IrPi && !containsMVar(pi.binder.type)
          ? pi.binder.type
          : const IrHole();
      meta.assign(
        head.id,
        IrLam(
          IrBinder('x', binderType),
          IrBinary(IrBinaryOp.mem, const IrBVar(0, 'x'), shiftLooseBVars(s, 1)),
        ),
      );
      return true;
    }
    return false;
  }

  /// [flex], an unassigned metavariable applied to arguments that are no
  /// pattern (`?β (e x)`, a coercion's result family at a coerced value),
  /// against [value]: `?β := λ (x₁: A₁) … (xₙ: Aₙ), value`, constant in its
  /// arguments, as Lean's unifier approximates it. The binder types are the
  /// metavariable's own ([MetaContext.typeOf], a Π of at least n binders),
  /// as Lean's solution has them (it is part of the elaborated term, and of
  /// its hash). False when [flex] has no such shape, the type is unknown,
  /// or [value] mentions bound variables or the metavariable.
  ///
  /// It is a guess Lean may not make (an instance may fix `?β` otherwise);
  /// tried only where unification would fail, so it turns an error into an
  /// acceptance Lean then checks (and the importer's self-check compares
  /// with Lean's own term), never an acceptance into an error. For
  /// [_unify]: a family whose argument is a coerced value
  /// (`Equiv.symm_apply_apply`'s `e.symm (e x) = x`, where only the
  /// `EquivLike` instance fixes `β := fun _ => α`).
  bool _constantApproximation(IrTerm flex, IrTerm value) {
    final (head, args) = appSpine(flex);
    if (args.isEmpty || head is! IrMVar || meta.isAssigned(head.id)) {
      return false;
    }
    final v = meta.instantiate(value);
    if (hasLooseBVars(v) || appSpine(whnf(v)).$1 is IrMVar) return false;
    var occurs = false;
    visitTerm(v, (t, _) {
      if (t is IrMVar && t.id == head.id) occurs = true;
    });
    if (occurs) return false;
    // The binder types, each under the binders before it (as in the Π).
    final binders = <IrBinder>[];
    var type = meta.typeOf(head.id);
    for (var i = 0; i < args.length; i++) {
      final pi = type == null ? null : whnf(meta.instantiate(type));
      if (pi is! IrPi) return false;
      binders.add(IrBinder(pi.binder.name, pi.binder.type));
      type = pi.body;
    }
    // The value under the n λs: closed, so no index shifts.
    IrTerm lam = v;
    for (final b in binders.reversed) {
      lam = IrLam(b, lam);
    }
    meta.assign(head.id, lam);
    return true;
  }

  /// [x] and [y] (in weak-head normal form) unified by their shapes: the
  /// same constructor with unifiable parts. For [_unify].
  bool _structural(IrTerm x, IrTerm y) {
    switch ((x, y)) {
      case (IrSort(level: final l1), IrSort(level: final l2)):
        return _unifyLevels(l1, l2);
      // A constant at two levels (since 0.142.0). One that states none is at
      // whichever Lean infers.
      case (final IrConst a, final IrConst b) when a.ref == b.ref:
        if (a.levels.length != b.levels.length) return true;
        for (var i = 0; i < a.levels.length; i++) {
          if (!_unifyLevels(a.levels[i], b.levels[i])) return false;
        }
        return true;
      case (final IrApp a, final IrApp b):
        // A constant applied is compared with another argument by argument
        // (since 0.149.0), not each without its last ones: `op X` meets
        // `F.op.obj Y` only once a whole side unfolds ([_unfoldAndRetry]), and
        // unfolding what was left of them spent the budget that needs.
        final (f, fArgs) = appSpine(a);
        final (g, gArgs) = appSpine(b);
        if (f is IrConst && g is IrConst) {
          if (f.ref != g.ref) return false;
          if (fArgs.length == gArgs.length) {
            if (!_structural(f, g)) return false;
            for (var i = 0; i < fArgs.length; i++) {
              if (!unify(fArgs[i], gArgs[i])) return false;
            }
            return true;
          }
        }
        return unify(a.fn, b.fn) && unify(a.arg, b.arg);
      case (final IrPi a, final IrPi b):
        return unify(a.binder.type, b.binder.type) &&
            _under(a.binder.type, b.binder.type, () => unify(a.body, b.body));
      case (final IrSigma a, final IrSigma b):
        return unify(a.binder.type, b.binder.type) &&
            _under(a.binder.type, b.binder.type, () => unify(a.body, b.body));
      case (final IrLam a, final IrLam b):
        return unify(a.binder.type, b.binder.type) &&
            _under(a.binder.type, b.binder.type, () => unify(a.body, b.body));
      // η (since 0.69.0), as Lean's definitional equality has it: `λ i: α ↦
      // β(i)` is `β` (`Sigma(β)` against an elaborated `Sigma(λ i ↦ β(i))`),
      // the λ's body against the other side applied to its variable.
      case (final IrLam l, final other) || (final other, final IrLam l):
        return _under(
          l.binder.type,
          l.binder.type,
          () => unify(
            l.body,
            IrApp(shiftLooseBVars(other, 1), IrBVar(0, l.binder.name)),
          ),
        );
      // Quantifiers part by part (since 0.65.0; before, only when equal
      // as they were): an unfolding's `∀ x: α: g(f(x)) = x` has
      // metavariables where the term it meets has the arguments.
      case (final IrQuant a, final IrQuant b) when a.kind == b.kind:
        return (a.bound == null) == (b.bound == null) &&
            unify(a.binder.type, b.binder.type) &&
            (a.bound == null || _unifyBounds(a.bound!, b.bound!)) &&
            _under(a.binder.type, b.binder.type, () => unify(a.body, b.body));
      // An unbounded `∀` is Lean's Π, as a theorem's `(b: T) → P` is
      // (since 0.65.0: `LeftInverse g f` unfolds to the one, and
      // `ULift.up_down` has the other).
      case (final IrQuant q, final IrPi p) || (final IrPi p, final IrQuant q)
          when q.kind == IrQuantKind.forall && q.bound == null:
        return unify(q.binder.type, p.binder.type) &&
            _under(q.binder.type, p.binder.type, () => unify(q.body, p.body));
      case (final IrBinary a, final IrBinary b) when a.op == b.op:
        // Two order relations at types of another order (since 0.115.0,
        // [_orderTypesDiffer]); after the operands, which may solve a type
        // still unknown.
        return unify(a.left, b.left) &&
            unify(a.right, b.right) &&
            !_orderTypesDiffer(a, b);
      case (final IrUnary a, final IrUnary b) when a.op == b.op:
        return unify(a.operand, b.operand);
      // Two casts to one type (since 0.136.0): `(?n: R)`, of a constant's
      // implicit `n`, against `(k: R)`. Of numbers of one type: a cast does
      // not record its operand's, and `Nat.cast ?n` is no `Int.cast z`.
      case (final IrCoe a, final IrCoe b):
        return !_castOperandsDiffer(a.term, b.term) &&
            unify(a.targetType, b.targetType) &&
            unify(a.term, b.term);
      // Pair literals component by component (since 0.100.0; before, only
      // when equal as they were): an equivalence's function applied
      // (`(p.2, p.1)` at `(a, b)`) has redexes where the other has the
      // components.
      case (IrTuple(elements: final xs), IrTuple(elements: final ys))
          when xs.length == ys.length:
        for (var i = 0; i < xs.length; i++) {
          if (!unify(xs[i], ys[i])) return false;
        }
        return true;
      // Numerals of one value at types that unify (since 0.107.0): `0` at
      // `Fin(2)` and at `Fin(1 + 1)`, a `Fin.cons` motive's argument
      // against a parameter's type, as Lean's `OfNat.ofNat` meets by its
      // type argument. Before, equal only with their types as written. Only
      // at types both known, each a constant applied (`Fin(…)`): a numeral
      // at an unsolved type must not have it fixed here, where the
      // elaborator may still default it or coerce.
      case (
            IrNatLit(value: final a, type: final ta),
            IrNatLit(value: final b, type: final tb),
          )
          when a == b && _isConstApplied(ta) && _isConstApplied(tb):
        return unify(ta, tb);
      default:
        return meta.instantiate(x) == meta.instantiate(y);
    }
  }

  /// The reduct [_unfoldableHead] last found for a recursive extern, with
  /// the very term it was found for (since 0.88.0): [_unfold], which
  /// follows on that term, reuses it instead of reducing the match again.
  /// Overwritten by every [_unfoldableHead] call, so it never outlives an
  /// assignment made in between; a term it was not found for misses it.
  ({IrTerm term, IrTerm reduct})? _recursiveReductResolved;

  /// The projection reduct [_unfoldableHead] last found ([_projectionReduct]),
  /// with the very term it was found for (since 0.100.0): [_unfold] reuses
  /// it. Reading a projection's structure value may unfold (an
  /// equivalence's coercion, [_whnfCoercions]); [_unfoldableHead] gives
  /// that budget back, so [_unfold] must not read it again, with less
  /// budget, and find nothing. Overwritten by every [_unfoldableHead] call,
  /// as [_recursiveReductResolved] is.
  ({IrTerm term, IrTerm reduct})? _projectionReductResolved;

  /// Whether each constant's unfolding mentions the constant itself, by
  /// constant: a recursive transparent extern's (`extern … unfolds to
  /// match n: …`, since 0.88.0). Computed once per unifier, as
  /// [_unfoldableHead] asks at every failed attempt.
  final Map<ConstRef, bool> _recursiveUnfoldingsCache = {};

  /// The transparent extern or (since 0.78.0) unfoldable definition
  /// heading [t] (`c args…`, [_unfoldingOf] gives its unfolding), or null.
  /// For [_unfoldAndRetry].
  ///
  /// Only a fully applied one (as many arguments as its unfolding has
  /// λs): the spine's partial applications (`RightInverse α`, reached by
  /// [_structural] recursing on `fn`) are not unfolded: that would spend
  /// the budget once per spine level, and (before 0.69.0, when a failed
  /// attempt's assignments stayed) could stop the whole application from
  /// unfolding.
  ///
  /// Since 0.85.0 also a projection extern applied to its constructor
  /// ([_projectionReduct]), which [_unfold] reduces.
  ///
  /// Asking spends none of [unify]'s budget (since 0.100.0): what reading
  /// a projection's structure value unfolds is given back, and the caller
  /// spends one unfolding for the answer, as for any other head. Before,
  /// that reading could leave [_unfold] no budget to find the reduct again,
  /// or take the budget below zero.
  ConstRef? _unfoldableHead(IrTerm t) {
    final budget = _unfoldingsLeft;
    try {
      return _unfoldableHeadSpending(t);
    } finally {
      _unfoldingsLeft = budget;
    }
  }

  /// [_unfoldableHead]'s work, which may spend budget reading a
  /// projection's structure value; [_unfoldableHead] gives it back.
  ConstRef? _unfoldableHeadSpending(IrTerm t) {
    _recursiveReductResolved = null;
    _projectionReductResolved = null;
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    // A projection reduct, kept for [_unfold], which follows on this term.
    ConstRef? projected() {
      final reduct = _projectionReduct(t);
      if (reduct == null) return null;
      _projectionReductResolved = (term: t, reduct: reduct);
      return head.ref;
    }

    final unfolding = _unfoldingOf(head.ref);
    if (unfolding == null) return projected();
    var arity = 0;
    for (var u = unfolding; u is IrLam; u = u.body) {
      arity++;
    }
    // A recursive unfolding (since 0.88.0) only where its match reduces:
    // unfolded at a variable, it would unfold again in its own arms. The
    // reduct is kept for [_unfold], which follows on this very term.
    if (args.length >= arity) {
      if (!_isRecursiveUnfolding(head.ref, unfolding)) return head.ref;
      final reduct = _recursiveReduct(head, unfolding, args);
      if (reduct != null) {
        _recursiveReductResolved = (term: t, reduct: reduct);
        return head.ref;
      }
    }
    // Applied short of its unfolding, an extern stating both clauses may
    // still reduce as a projection ([_unfold] then reduces it so).
    return projected();
  }

  /// Whether [unfolding], [ref]'s, mentions [ref] (a recursive extern's,
  /// whose body is a `match`). For [_unfoldableHead] and [_unfold].
  bool _isRecursiveUnfolding(ConstRef ref, IrTerm unfolding) =>
      _recursiveUnfoldingsCache[ref] ??= referencedConstants(unfolding)
          .contains(ref);

  /// [unfolding], [head]'s, at this use of it: at the levels [head] states
  /// (since 0.142.0), which are the use's own and so not flexible, or at
  /// flexible ones ([MetaContext.atUse]). For [_recursiveReduct] and
  /// [_unfold].
  IrTerm _atLevelsOf(IrConst head, IrTerm unfolding) => head.levels.isEmpty
      ? meta.atUse(unfolding)
      : substituteLevels(
          unfolding,
          levelParamsOf?.call(head.ref) ?? const [],
          head.levels,
        );

  /// A recursive [unfolding] of [head] applied to [args], its match reduced
  /// at them by [matchReduct] (and any further arguments applied to the
  /// arm's body), or null when the match does not reduce: what Lean's
  /// unifier unfolds a structurally recursive definition to at a numeral
  /// or a successor (`Nat.iterate f 0 a` to `a`). The elaborator lets
  /// only a `match` mention its extern ([Unifier] docs), and the Lean
  /// backend checks each arm (`split <;> rfl`). For [_unfoldableHead] and
  /// [_unfold].
  IrTerm? _recursiveReduct(IrConst head, IrTerm unfolding, List<IrTerm> args) {
    final (body, rest) = appSpine(
      whnf(mkApps(_atLevelsOf(head, unfolding), args)),
    );
    if (body is! IrMatch) return null;
    final reduct = matchReduct(body, isNat: _isNat, whnf: whnf);
    return reduct == null ? null : mkApps(reduct, rest);
  }

  /// [t]'s field when [t] is a projection extern applied to its
  /// constructor ([projectionReduct], its structure value read through
  /// [whnf], since 0.100.0 with an equivalence's coercion reduced too,
  /// [_whnfCoercions]), else null. Instance search too reduces it, as
  /// Lean's does. For [_unfoldableHead] and [_unfold].
  ///
  /// Since 0.100.0 also the prelude's pair projections at a pair
  /// ([_pairProjectionReduct]).
  ///
  /// Within one [unify], a term read before is not read again
  /// ([_projectionReductsCache]).
  IrTerm? _projectionReduct(IrTerm t) {
    final left = _unfoldingsLeft;
    if (left == null || t is! IrApp) return _projectionReductImpl(t);
    final term = containsMVar(t) ? meta.instantiate(t) : t;
    if (containsMVar(term)) return _projectionReductImpl(t);
    final known = hasLooseBVars(term)
        ? _projectionReductsCache.last
        : _projectionReductsCache.first;
    final before = known[term];
    if (before != null && before.spent <= left) {
      _unfoldingsLeft = left - before.spent;
      return before.reduct;
    }
    final reduct = _projectionReductImpl(term);
    final after = _unfoldingsLeft!;
    // None may be for want of budget, which another attempt may have.
    if (reduct != null || after > 0) {
      known[term] = (reduct: reduct, spent: left - after);
    }
    return reduct;
  }

  /// [_projectionReduct]'s work.
  IrTerm? _projectionReductImpl(IrTerm t) {
    final lookup = projectionOf;
    final projected = lookup == null
        ? null
        : projectionReduct(t, lookup, whnf: _whnfCoercions);
    final reduct =
        projected ??
        _pairProjectionReduct(t) ??
        _functorObjReduct(t) ??
        _functorMapReduct(t) ??
        _forkReduct(t) ??
        _tensorReduct(t) ??
        _tensorPartReduct(t) ??
        _selfActionReduct(t) ??
        _mappedHomologyReduct(t) ??
        _moduleKernelReduct(t) ??
        _simplexAsCategory(t) ??
        _openSetAsSet(t) ??
        _baseOfComposition(t) ??
        _unfoldedProjectionReduct(t) ??
        _caseReduct(t) ??
        _sumElimReduct(t) ??
        _everyArrowReduct(t) ??
        _rebuiltStructure(t);
    // A field may be a composition of functions, applied (since 0.150.0): the
    // functor `Discrete.functor F` sends `X` to `(F ∘ Discrete.as) X`.
    return reduct == null ? null : _compositionApplied(reduct) ?? reduct;
  }

  /// The module of cycles in the homology data Mathlib gives a short complex [S]
  /// of modules ([t] is `S.moduleCatLeftHomologyData.K`), which is the kernel of
  /// its second map, `ModuleCat.of R (LinearMap.ker S.g.hom)`, by `rfl`; null for
  /// any other term (since 0.159.0). The importer gives that data no unfolding,
  /// as part of it is proved by tactics. For [_projectionReduct].
  IrTerm? _moduleKernelReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    // {C} [Category C] [HasZeroMorphisms C] {S} (self)
    final (part, args) = appSpine(t);
    if (part is! IrConst ||
        args.length != 5 ||
        lean(part.ref) != 'CategoryTheory.ShortComplex.LeftHomologyData.K') {
      return null;
    }
    // {R} [Ring R] (S)
    final (data, own) = appSpine(whnf(args[4]));
    if (data is! IrConst ||
        own.length != 3 ||
        lean(data.ref) !=
            'CategoryTheory.ShortComplex.moduleCatLeftHomologyData') {
      return null;
    }
    IrTerm? applied(String leanName, int hidden, List<IrTerm> shown) =>
        switch (siblingNamed?.call(part.ref, leanName)) {
          final ref? => mkApps(IrConst(ref), [
            for (var i = 0; i < hidden; i++) const IrHole(),
            ...shown,
          ]),
          null => null,
        };
    // {C} [Category C] [HasZeroMorphisms C] (S)
    final second = applied('CategoryTheory.ShortComplex.g', 3, [own[2]]);
    if (second == null) return null;
    // {R} [Ring R] {A} {B} (f)
    final map = applied('ModuleCat.Hom.hom', 4, [second]);
    if (map == null) return null;
    // Eleven hidden arguments: the two rings, the two modules, what makes them
    // so, and the ring map between.
    final kernel = applied('LinearMap.ker', 11, [map]);
    if (kernel == null) return null;
    // {α} (p): the elements of the kernel, as the import writes them.
    final elements = applied('Subtype', 1, [
      IrLam(
        const IrBinder('x', IrHole()),
        IrBinary(
          IrBinaryOp.mem,
          const IrBVar(0, 'x'),
          shiftLooseBVars(kernel, 1),
        ),
      ),
    ]);
    final of = siblingNamed?.call(part.ref, 'ModuleCat.of');
    if (elements == null || of == null) return null;
    // (R) [Ring R] (X) [AddCommGroup X] [Module R X]
    return mkApps(IrConst(of), [
      own[0],
      own[1],
      elements,
      const IrHole(),
      const IrHole(),
    ]);
  }

  /// The ordered set `{0, …, n}` that [t] is where it is the type of objects of
  /// the category a simplex `⦋n⦌` stands for, `Fin (n.len + 1)`, or that
  /// category's structure, the one of an order; null for any other term (since
  /// 0.159.0). `SimplexCategory.toCat` goes through six functors between
  /// categories of orders, and Mathlib's `toCat.obj_eq_Fin` is `rfl`. So is a
  /// simplex of a nerve a functor from `Fin (n + 1)`. For [_projectionReduct].
  IrTerm? _simplexAsCategory(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    final isStructure = switch ((lean(head.ref), args.length)) {
      // {c} (self)
      ('CategoryTheory.Bundled.α', 2) => false,
      ('CategoryTheory.Bundled.str', 2) ||
      ('CategoryTheory.Cat.str', 1) => true,
      _ => null,
    };
    if (isStructure == null) return null;
    final bundled = whnf(args.last);
    // {C} [Category C] {D} [Category D] (F) (X)
    final (obj, own) = appSpine(
      bundled is IrCoe ? whnf(bundled.term) : bundled,
    );
    if (obj is! IrConst || own.length != 6 || lean(obj.ref) != _functorObj) {
      return null;
    }
    final (functor, _) = appSpine(whnf(own[4]));
    if (functor is! IrConst || lean(functor.ref) != 'SimplexCategory.toCat') {
      return null;
    }
    final length = siblingNamed?.call(functor.ref, 'SimplexCategory.len');
    if (length == null) return null;
    final order = IrApp(
      const IrConst(ConstRef.std('Fin')),
      IrBinary(
        IrBinaryOp.add,
        IrApp(IrConst(length), own[5]),
        IrNatLit(BigInt.one, _nat),
      ),
    );
    if (!isStructure) return order;
    final category = siblingNamed?.call(functor.ref, 'Preorder.smallCategory');
    return category == null
        ? null
        : mkApps(IrConst(category), [order, const IrHole()]);
  }

  /// `f a` for `Sum.elim f g (inl a)`, and `g b` at `inr b` ([t]), else null
  /// (since 0.159.0): Mathlib's `Sum.elim_inl` and `Sum.elim_inr`, both `rfl`. So
  /// do the objects of a sum of two hypercovers. For [_projectionReduct].
  IrTerm? _sumElimReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    // {α} {β} {γ} (f) (g) (x)
    final (head, args) = appSpine(t);
    if (head is! IrConst || args.length < 6 || lean(head.ref) != 'Sum.elim') {
      return null;
    }
    final (side, own) = appSpine(whnf(args[5]));
    // {α} {β} (a)
    if (side is! IrConst || own.length != 3) return null;
    final branch = switch (lean(side.ref)) {
      'Sum.inl' => args[3],
      'Sum.inr' => args[4],
      _ => null,
    };
    return branch == null ? null : mkApps(branch, [own[2], ...args.sublist(6)]);
  }

  /// `True` for `⊤ f` ([t]), the property of arrows that every one has, at an
  /// arrow, else null (since 0.159.0): `MorphismProperty.top_apply`, by `rfl`.
  /// Only at Mathlib's own order, left to search or a projection of it, as a
  /// local one may have another `⊤`. For [_projectionReduct].
  IrTerm? _everyArrowReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    // {α} [Top α], then {X} {Y} (f)
    final (head, args) = appSpine(t);
    if (head is! IrConst || args.length != 5 || lean(head.ref) != 'Top.top') {
      return null;
    }
    final (properties, _) = appSpine(whnf(args[0]));
    return properties is IrConst &&
            lean(properties.ref) == 'CategoryTheory.MorphismProperty' &&
            _instanceRoot(args[1]).root is! IrFVar
        ? const IrBoolProp(true)
        : null;
  }

  /// The parts of the homology data of a short complex, by Lean name: of each
  /// kind, its objects and its arrows. For [_mappedHomologyReduct].
  static const _homologyParts = {
    'CategoryTheory.ShortComplex.LeftHomologyData': (
      objects: {'K', 'H'},
      arrows: {'i', 'π'},
    ),
    'CategoryTheory.ShortComplex.RightHomologyData': (
      objects: {'Q', 'H'},
      arrows: {'p', 'ι'},
    ),
  };

  /// A part of homology data carried along a functor ([t]), which is the functor
  /// applied to that part (since 0.158.0): `(h.map F).K` is `F.obj h.K`, and
  /// `(h.map F).i` is `F.map h.i`. Null for any other term. `rfl` in Mathlib
  /// (`LeftHomologyData.map_K`); the importer gives `LeftHomologyData.map` no
  /// unfolding, as its value is under the `have`s of a tactic block. For
  /// [_projectionReduct].
  IrTerm? _mappedHomologyReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    // {C} [Category C] [HasZeroMorphisms C] {S} (self)
    final (part, args) = appSpine(t);
    if (part is! IrConst || args.length != 5) return null;
    final name = lean(part.ref);
    if (name == null) return null;
    final dot = name.lastIndexOf('.');
    if (dot < 0) return null;
    final kind = name.substring(0, dot);
    final parts = _homologyParts[kind];
    final field = name.substring(dot + 1);
    final isArrow = parts != null && parts.arrows.contains(field);
    if (parts == null || !isArrow && !parts.objects.contains(field)) {
      return null;
    }
    // {C} {D} [Category C] [Category D] [HasZeroMorphisms C]
    // [HasZeroMorphisms D] {S} (h) (F) [_] [_]
    final (map, own) = appSpine(whnf(args[4]));
    if (map is! IrConst || own.length != 11 || lean(map.ref) != '$kind.map') {
      return null;
    }
    final applied = siblingNamed?.call(
      part.ref,
      isArrow ? _functorMap : _functorObj,
    );
    if (applied == null) return null;
    final functor = [own[0], own[2], own[1], own[3], own[8]];
    final original = mkApps(part, [own[0], own[2], own[4], own[6], own[7]]);
    if (!isArrow) return mkApps(IrConst(applied), [...functor, original]);
    // The arrow's ends are the objects `F` is given.
    final type = typeOfTerm?.call(meta.instantiate(original));
    if (type == null) return null;
    final (hom, ends) = appSpine(whnf(type));
    if (hom is! IrConst || ends.length != 4) return null;
    return mkApps(IrConst(applied), [...functor, ...ends.sublist(2), original]);
  }

  /// What [t] is when it is a part of a fork made of one arrow (since 0.154.0):
  /// the point of `Fork.ofι ι w` is where `ι` starts, and its arrow is `ι`;
  /// the same of `KernelFork.ofι`, `Cofork.ofπ` and `CokernelCofork.ofπ`. Null
  /// for any other term. Mathlib's `Fork.ofι_pt` and `Fork.ι_ofι`, both `rfl`;
  /// the importer gives these definitions no unfolding, as their values tell
  /// the two points of the diagram apart by an `Eq.rec`. For
  /// [_projectionReduct].
  IrTerm? _forkReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    final (part, args) = appSpine(t);
    if (part is! IrConst) return null;
    // The fork a part is of, with whether that is its point.
    final IrTerm fork;
    final bool isPoint;
    switch (lean(part.ref)) {
      // {J} [Category J] {C} [Category C] {F} (self)
      case 'CategoryTheory.Limits.Cone.pt' || 'CategoryTheory.Limits.Cocone.pt'
          when args.length == 6:
        (fork, isPoint) = (args[5], true);
      // {C} {X} {Y} [Category C] {f} {g} (t)
      case 'CategoryTheory.Limits.Fork.ι' || 'CategoryTheory.Limits.Cofork.π'
          when args.length == 7:
        (fork, isPoint) = (args[6], false);
      // `t.π.app zero` and `t.ι.app one`, what the two are.
      // {C} [Category C] {D} [Category D] {F} {G} (self) (X)
      case 'CategoryTheory.NatTrans.app' when args.length == 8:
        final (legs, own) = appSpine(whnf(args[6]));
        final (at, _) = appSpine(whnf(args[7]));
        if (legs is! IrConst || at is! IrConst || own.length != 6) return null;
        const shape = 'CategoryTheory.Limits.WalkingParallelPair';
        final isArrow = switch (lean(legs.ref)) {
          'CategoryTheory.Limits.Cone.π' => lean(at.ref) == '$shape.zero',
          'CategoryTheory.Limits.Cocone.ι' => lean(at.ref) == '$shape.one',
          _ => false,
        };
        if (!isArrow) return null;
        (fork, isPoint) = (own[5], false);
      default:
        return null;
    }
    // {C} {X} {Y} [Category C] {f} {g} {P} (ι) (w), or {C} [Category C]
    // [HasZeroMorphisms C] {X} {Y} {f} {Z} (ι) (w): the point and the arrow are
    // the same arguments of each.
    final (made, parts) = appSpine(whnf(fork));
    if (made is! IrConst ||
        parts.length != 9 ||
        !const {
          'CategoryTheory.Limits.Fork.ofι',
          'CategoryTheory.Limits.KernelFork.ofι',
          'CategoryTheory.Limits.Cofork.ofπ',
          'CategoryTheory.Limits.CokernelCofork.ofπ',
        }.contains(lean(made.ref))) {
      return null;
    }
    return parts[isPoint ? 6 : 7];
  }

  /// What the coercion of a composition of maps ([mapCompositions]) does (since
  /// 0.159.0): `⇑(g.comp f) x` is `⇑g (⇑f x)`, and `x` for an identity's. Null
  /// for any other term, `⇑(g.comp f)` alone too: what is said of it, as that it
  /// is injective, unfolds to what it does to an `x`. The `comp_apply` and
  /// `id_apply` lemmas are `rfl`. Only at an instance left to search or one of
  /// Mathlib's. For [_unify].
  IrTerm? _composedMapApplied(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    // {F} {α} {β} [self] (f), and the arguments the function takes.
    final (coe, args) = appSpine(t);
    if (coe is! IrConst ||
        args.length < 6 ||
        lean(coe.ref) != 'DFunLike.coe' ||
        _instanceRoot(args[3]).root is IrFVar) {
      return null;
    }
    final (map, own) = appSpine(whnf(args[4]));
    final name = map is IrConst ? lean(map.ref) : null;
    final isIdentity = identityMaps.contains(name);
    if (!isIdentity && (!mapCompositions.contains(name) || own.length < 2)) {
      return null;
    }
    // What is hidden is for the two maps to tell.
    IrTerm apply(IrTerm function, IrTerm x) =>
        mkApps(coe, [for (var i = 0; i < 4; i++) const IrHole(), function, x]);
    final value = isIdentity
        ? args[5]
        : apply(own[own.length - 2], apply(own.last, args[5]));
    return mkApps(value, args.sublist(6));
  }

  /// `f (g x)` when [t] is `(f ∘ g) x` (since 0.150.0), else null: Lean's
  /// `Function.comp_apply` is `rfl`. The arguments after `x` are applied to it.
  /// For [_projectionReduct] and [_unify].
  IrTerm? _compositionApplied(IrTerm t) {
    final (head, args) = appSpine(whnf(t));
    if (head is! IrBinary || head.op != IrBinaryOp.compose || args.isEmpty) {
      return null;
    }
    return mkApps(head.left, [IrApp(head.right, args.first), ...args.skip(1)]);
  }

  /// How each constant tells cases apart ([_caseAnalysisOf]), by constant;
  /// null for one that does not. Read off the constant's type once, as
  /// [_unfoldableHead] asks at every failed attempt.
  final Map<ConstRef, _CaseAnalysis?> _caseAnalysesCache = {};

  /// How the constant [ref] tells cases apart (since 0.150.0), when it is
  /// what Lean makes of a definition by cases: `T.casesOn`, or a `match`'s
  /// own `f.match_1`. Everything is in its type:
  ///
  ///     WalkingPair.casesOn {motive : WalkingPair → Sort u} (t : WalkingPair)
  ///       (left : motive .left) (right : motive .right) : motive t
  ///
  /// the result is `motive` at the values looked at, and each case is a
  /// function to `motive` at its patterns, from what they bind. Null for any
  /// other constant, and where a case takes more than its patterns bind (an
  /// overlapping case's proof that no earlier one applies). For
  /// [_caseReduct].
  _CaseAnalysis? _caseAnalysisOf(IrConst constant) {
    final name = leanNameOf?.call(constant.ref);
    if (name == null || !_caseAnalysisName.hasMatch(name)) return null;
    final type = typeOfTerm?.call(constant);
    if (type == null) return null;
    final binders = <IrBinder>[];
    var result = meta.instantiate(type);
    while (result is IrPi) {
      binders.add(result.binder);
      result = result.body;
    }
    final (motive, lookedAt) = appSpine(result);
    if (motive is! IrBVar || lookedAt.isEmpty) return null;
    final motiveAt = binders.length - 1 - motive.index;
    final values = [
      for (final v in lookedAt)
        if (v is IrBVar) binders.length - 1 - v.index,
    ];
    if (values.length != lookedAt.length) return null;
    // Whether the type of looked-at value [j] mentions looked-at value [i]:
    // [i] is an index of the family [j] is of, so what constructor [j] is
    // tells it.
    bool indexes(int i, int j) =>
        values[i] < values[j] &&
        hasLooseBVar(binders[values[j]].type, values[j] - 1 - values[i]);
    final cases = <int, _Case>{};
    final constructors = <String>{};
    for (var at = values.last + 1; at < binders.length; at++) {
      final fields = <IrBinder>[];
      var end = binders[at].type;
      while (end is IrPi) {
        fields.add(end.binder);
        end = end.body;
      }
      final (head, patterns) = appSpine(end);
      if (head is! IrBVar ||
          at + fields.length - 1 - head.index != motiveAt ||
          patterns.length != lookedAt.length) {
        return null;
      }
      final deciding = <int, IrTerm>{
        for (final (i, pattern) in patterns.indexed)
          if (!patterns.indexed.any(
            (other) => other.$2 is! IrBVar && indexes(i, other.$1),
          ))
            values[i]: pattern,
      };
      for (final (i, field) in fields.indexed) {
        final index = fields.length - 1 - i;
        if (deciding.values.any((p) => hasLooseBVar(p, index))) continue;
        final (type, _) = appSpine(field.type);
        // Lean gives a `match`'s case without fields one of type `Unit`.
        if (type is! IrConst ||
            !const {'Unit', 'PUnit'}.contains(leanNameOf?.call(type.ref))) {
          return null;
        }
      }
      for (final pattern in deciding.values) {
        _addConstructors(pattern, constructors);
      }
      cases[at] = (fields: fields.length, patterns: deciding);
    }
    if (cases.isEmpty) return null;
    return (arity: binders.length, constructors: constructors, cases: cases);
  }

  /// The names of the constants [_caseAnalysisOf] reads.
  static final _caseAnalysisName = RegExp(r'\.(casesOn|match_\d+)$');

  /// Whether argument [i] of [constructor] is an explicit one. Its implicit
  /// ones are the parameters of its type, which no pattern looks at. For the
  /// patterns of [_caseReduct].
  bool _isExplicitArgument(IrConst constructor, int i) {
    var type = typeOfTerm?.call(constructor);
    for (var skipped = 0; type is IrPi; skipped++) {
      if (skipped == i) return type.binder.info == BinderInfo.explicit;
      type = type.body;
    }
    return false;
  }

  /// Adds the Lean names of [pattern]'s constructors, those of the patterns
  /// inside it too, to [into]. For [_caseAnalysisOf].
  void _addConstructors(IrTerm pattern, Set<String> into) {
    final (head, args) = appSpine(pattern);
    final name = head is IrConst ? leanNameOf?.call(head.ref) : null;
    if (head is! IrConst || name == null) return;
    into.add(name);
    for (final (i, a) in args.indexed) {
      if (_isExplicitArgument(head, i)) _addConstructors(a, into);
    }
  }

  /// The natural number [t] as `base + added`, [t] itself with nothing added
  /// where it is no such sum; `base` is null for a numeral. `n + 1 + 1` and
  /// `Nat.succ (n + 1)` are `n` and 2. For [_matchesPattern].
  (IrTerm?, BigInt) _asSum(IrTerm t) {
    var base = whnf(t);
    var added = BigInt.zero;
    while (true) {
      if (_natValue(base) case final value?) return (null, added + value);
      if (_succArgument(base) case final before?) {
        base = whnf(before);
        added += BigInt.one;
      } else if (base
          case IrBinary(op: IrBinaryOp.add, :final left, :final right)
          when _natValue(right) != null) {
        base = whnf(left);
        added += _natValue(right)!;
      } else {
        return (base, added);
      }
    }
  }

  /// Whether [value] is of the form [pattern], a case's under [bound].length
  /// binders, putting what each binds in [bound] (at its own position): true,
  /// false, or null when [value] does not tell. As Lean's reduction of a
  /// `match` decides it:
  /// - a variable takes any value;
  /// - natural numbers compare by [_asSum]: `n + 1` against `n' + 1` or `3`,
  ///   and never `0`;
  /// - a constructor against itself, each explicit argument in turn, and
  ///   never against another of [constructors]. The value may be one only
  ///   once unfolded;
  /// - `Fin.mk k h` also against a numeral at a `Fin` type, where the type
  ///   says that it is below its bound (`1` at `Fin (n + 2)`): `h`, a proof,
  ///   is then left as a hole.
  ///
  /// For [_caseReduct].
  bool? _matchesPattern(
    IrTerm pattern,
    IrTerm value,
    List<IrTerm?> bound,
    Set<String> constructors,
  ) {
    if (pattern is IrBVar) {
      final at = bound.length - 1 - pattern.index;
      if (at < 0) return null;
      bound[at] ??= value;
      return true;
    }
    final (base, added) = _asSum(pattern);
    if (base == null || added > BigInt.zero) {
      final (valueBase, valueAdded) = _asSum(_headUnfolded(value));
      if (base == null) {
        if (valueBase == null) return valueAdded == added;
        return valueAdded > added ? false : null;
      }
      if (valueAdded < added) return valueBase == null ? false : null;
      final rest = IrNatLit(valueAdded - added, _nat);
      return _matchesPattern(
        base,
        valueBase == null
            ? rest
            : rest.value == BigInt.zero
            ? valueBase
            : IrBinary(IrBinaryOp.add, valueBase, rest),
        bound,
        constructors,
      );
    }
    // A pair written `(x, y)`, against the components of any pair (since
    // 0.159.0).
    if (pattern case IrTuple(elements: [final first, final second])) {
      final components = _componentsOf(_headUnfolded(value));
      if (components == null) return null;
      final [_, _, left, right] = components;
      final one = _matchesPattern(first, left, bound, constructors);
      if (one != true) return one;
      return _matchesPattern(second, right, bound, constructors);
    }
    final (constructor, patterns) = appSpine(pattern);
    if (constructor is! IrConst) return null;
    final seen = _headUnfolded(value);
    var (head, own) = appSpine(seen);
    if (_finNumeral(seen) ?? seen
        case IrNatLit(value: final numeral, :final type)
        when patterns.length == 3 &&
            leanNameOf?.call(constructor.ref) == 'Fin.mk') {
      final (fin, sizes) = appSpine(whnf(type));
      if (fin is! IrConst || sizes.length != 1) return null;
      final (_, atLeast) = _asSum(sizes.single);
      if (numeral >= atLeast) return null;
      head = constructor;
      own = [sizes.single, IrNatLit(numeral, _nat), const IrHole()];
    }
    // Any pair is one of its components, by η for structures (since 0.159.0),
    // as Lean takes it when it matches on one: `match p with | (a, b) => …`.
    if (patterns.length == 4 &&
        (head is! IrConst || head.ref != constructor.ref) &&
        leanNameOf?.call(constructor.ref) == 'Prod.mk') {
      final components = _componentsOf(seen);
      if (components == null) return null;
      head = constructor;
      own = components;
    }
    if (head is! IrConst) return null;
    if (head.ref != constructor.ref) {
      return constructors.contains(leanNameOf?.call(head.ref)) ? false : null;
    }
    if (own.length != patterns.length) return null;
    bool? all = true;
    for (final (i, p) in patterns.indexed) {
      // A parameter of the constructor's type tells nothing, unless the case
      // binds it.
      final isBound = p is IrBVar && p.index < bound.length;
      if (!isBound && !_isExplicitArgument(constructor, i)) continue;
      final one = _matchesPattern(p, own[i], bound, constructors);
      if (one == false) return false;
      if (one == null) all = null;
    }
    return all;
  }

  /// The type of [t] as [typeOfTerm] tells it, and where that stops at a bound
  /// variable, by the binder [unify] is under ([_binderTypes]), else null (since
  /// 0.159.0): `X.1` of the `X` two functors are compared at. For
  /// [_componentsOf], [_pairsMeet] and [_rebuiltStructure].
  IrTerm? _typeUnderBinders(IrTerm t) {
    if (typeOfTerm?.call(t) case final type?) return type;
    switch (t) {
      case IrBVar(:final index) when index < _binderTypes.length:
        // Shifted past the binders after it, as [_isSetValued] reads one.
        return shiftLooseBVars(
          _binderTypes[_binderTypes.length - 1 - index],
          index + 1,
        );
      case IrApp(:final fn, :final arg):
        final type = _typeUnderBinders(fn);
        final pi = type == null ? null : whnf(type);
        return pi is IrPi ? instantiate(pi.body, arg) : null;
      default:
        return null;
    }
  }

  /// The type of [pair] where that is a product, or an arrow of a product
  /// category, which is a pair of arrows ([productArrow]); else null (since
  /// 0.159.0). For [_componentsOf] and [_pairsMeet].
  IrBinary? _productTypeOf(IrTerm pair) {
    final type = _typeUnderBinders(pair);
    if (type == null) return null;
    final known = whnf(type);
    final product = known is IrBinary ? known : productArrow(known);
    return product is IrBinary && product.op == IrBinaryOp.prod
        ? product
        : null;
  }

  /// What `Prod.mk {α} {β} a b` is applied to where it is the pair [pair]: its
  /// components, written there or projected (`p.1`, `p.2`); null where its type
  /// is not known to be a product's (since 0.159.0). For [_matchesPattern].
  List<IrTerm>? _componentsOf(IrTerm pair) {
    final product = _productTypeOf(pair);
    if (product == null) return null;
    final sides = [product.left, product.right];
    if (pair case IrTuple(elements: [final first, final second])) {
      return [...sides, first, second];
    }
    return [
      ...sides,
      for (final projection in [_fst, _snd])
        mkApps(IrConst(projection), [...sides, pair]),
    ];
  }

  /// The case [t] comes to (since 0.150.0) when it is a constant that tells
  /// cases apart ([_caseAnalysisOf]) at values that decide it: the first case
  /// whose patterns they are of, each before it being one they are not
  /// ([_matchesPattern]). `WalkingPair.casesOn .left X Y` is `X`, what Lean's
  /// reduction of the eliminator gives. Null otherwise. So `(pair X Y).obj
  /// ⟨.left⟩`, whose functor unfolds to one, is `X`. What unfolding the values
  /// spends is given back where they decide none. For [_projectionReduct].
  IrTerm? _caseReduct(IrTerm t) {
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    final ref = head.ref;
    final analysis = _caseAnalysesCache.containsKey(ref)
        ? _caseAnalysesCache[ref]
        : _caseAnalysesCache[ref] = _caseAnalysisOf(head);
    if (analysis == null || args.length < analysis.arity) return null;
    final budget = _unfoldingsLeft;
    for (final MapEntry(key: at, value: shape) in analysis.cases.entries) {
      final bound = List<IrTerm?>.filled(shape.fields, null);
      bool? fits = true;
      for (final MapEntry(key: value, value: pattern)
          in shape.patterns.entries) {
        final one = _matchesPattern(
          pattern,
          args[value],
          bound,
          analysis.constructors,
        );
        if (one == true) continue;
        fits = one;
        if (one == false) break;
      }
      if (fits == false) continue;
      if (fits == null) break;
      return mkApps(args[at], [
        // Unbound is the `Unit` of a case without fields, whose body ignores
        // it.
        for (final b in bound) b ?? const IrHole(),
        ...args.sublist(analysis.arity),
      ]);
    }
    _unfoldingsLeft = budget;
    return null;
  }

  /// `s` when [t] is a structure value rebuilt from `s`'s own fields (since
  /// 0.144.0): `op (unop X)` is `X`, Lean's η for structures. [t] is a
  /// constructor applied to its parameters and to every field, each the
  /// projection of that field ([projectionOf]) of one same `s`; null
  /// otherwise. A field that is an instance left to search says nothing of `s`
  /// (since 0.148.0): `GrpCat.of ↑Y`, which is `GrpCat.mk ↑Y _`, is `Y`. Nor
  /// does a proof (since 0.155.0), as any two are equal: `(op S).unop`, for a
  /// short complex `S`, proves the composition zero its own way. For
  /// [_projectionReduct].
  IrTerm? _rebuiltStructure(IrTerm t) {
    final lookup = projectionOf;
    final (constructor, args) = appSpine(t);
    if (lookup == null || constructor is! IrConst || args.isEmpty) return null;
    // The names Lean's structures give their constructors: no other constant
    // has its arguments unfolded below.
    final name = leanNameOf?.call(constructor.ref);
    if (name == null || !_constructorNames.any(name.endsWith)) return null;
    // A field may be a projection only once unfolded (`op ((𝟭 C).obj (unop
    // X))`); what that spends is given back where it is none.
    final budget = _unfoldingsLeft;
    IrTerm? structureOf(int i) {
      final (head, own) = appSpine(_headUnfolded(args[i]));
      final projection = head is IrConst ? lookup(head.ref) : null;
      return projection != null &&
              projection.constructor == constructor.ref &&
              projection.params + projection.field == i &&
              own.length == projection.params + 1
          ? whnf(own.last)
          : null;
    }

    IrTerm? rebuilt;
    // The parameters come first, and the structure's own count of them is its
    // type's arguments' (`Opposite(α)`: one). A partial application, which
    // lacks its last fields, is a function, no structure.
    final type = _typeUnderBinders(t);
    final structureType = type == null ? null : whnf(type);
    if (structureType != null && structureType is! IrPi) {
      final params = appSpine(structureType).$2.length;
      var parameter = typeOfTerm?.call(constructor);
      for (var i = 0; i < args.length; i++) {
        final isProof =
            parameter is IrPi && isPropositionForm(parameter.binder.type);
        parameter = parameter is IrPi ? parameter.body : null;
        if (i < params || isProof || args[i] is IrHole) continue;
        final structure = structureOf(i);
        if (structure == null || (rebuilt != null && structure != rebuilt)) {
          rebuilt = null;
          break;
        }
        rebuilt = structure;
      }
    }
    // At the same parameters (since 0.152.0): `M`'s carrier as a module over
    // `R` is not `M`, a module over `S`, though it is `M`'s carrier.
    if (rebuilt != null) {
      final own = _typeUnderBinders(rebuilt);
      final mark = meta.assignmentCount;
      if (own != null && !_unify(own, structureType!)) rebuilt = null;
      meta.rollback(mark);
    }
    if (rebuilt == null) _unfoldingsLeft = budget;
    return rebuilt;
  }

  /// How the Lean names of the structures' constructors [_rebuiltStructure]
  /// reads end: a structure's default (`Functor.mk`), `Opposite.op`, and
  /// `ULift.up`, `PLift.up`.
  ///
  /// Since 0.148.0 also `._mkInternal`, the constructor Mathlib keeps for itself
  /// in the arrows of its concrete categories (`GrpCat.Hom`), and `.of`, that
  /// of some of the categories' objects (`structure TopCat where of ::`); and
  /// since 0.159.0 `MonoidalOpposite.mop`.
  static const _constructorNames = [
    '.mk',
    '.op',
    '.up',
    '._mkInternal',
    '.of',
    '.mop',
  ];

  /// [t]'s field when [t] is a projection extern applied to a constant that
  /// unfolds to its constructor (since 0.144.0): `F.op.obj X`, `Functor.op`
  /// unfolding to `Functor.mk (λ X ↦ op (F.obj (unop X))) …`, is `op (F.obj
  /// (unop X))`. Null otherwise. The unfoldings are spent from [unify]'s
  /// budget ([_headUnfolded]), and given back when no constructor is found.
  /// For [_projectionReduct].
  IrTerm? _unfoldedProjectionReduct(IrTerm t) {
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    final projection = projectionOf?.call(head.ref);
    if (projection == null || args.length <= projection.params) return null;
    final budget = _unfoldingsLeft;
    final (constructor, fields) = appSpine(
      _headUnfolded(args[projection.params]),
    );
    final at = projection.params + projection.field;
    if (constructor is! IrConst ||
        constructor.ref != projection.constructor ||
        at >= fields.length) {
      _unfoldingsLeft = budget;
      return null;
    }
    return mkApps(fields[at], args.sublist(projection.params + 1));
  }

  /// `X ⊗ Y` or `𝟙_` ([t]) as the monoidal structure it is at defines it
  /// (since 0.151.0), else null:
  ///
  /// - of endofunctors under composition, `F ⊗ G` is `F ⋙ G` and `𝟙_` is `𝟭
  ///   C`. Only where that structure is written: Mathlib has it as a
  ///   definition, no global instance, as functors have another one;
  /// - of `Cᴹᵒᵖ`, `X ⊗ Y` is `mop (unmop Y ⊗ unmop X)`;
  /// - of `Cᵒᵖ`, `X ⊗ Y` is `op (unop X ⊗ unop Y)`;
  /// - of the modules over `R` (since 0.152.0), `X ⊗ Y` is the module
  ///   `TensorProduct R X Y` and `𝟙_` is `R` itself;
  /// - of the representations of `G` over `k` (since 0.153.0), `X ⊗ Y` is
  ///   `Rep.of (X.ρ.tprod Y.ρ)` and `𝟙_` the trivial one on `k`;
  /// - of types (since 0.157.0), `X ⊗ Y` is `X × Y` and `𝟙_` is `PUnit`.
  ///
  /// Each is a field of a structure instance, which Lean projects by `rfl`.
  /// Where only a part of `X ⊗ Y` is told so, [_tensorPartReduct] has it. For
  /// [_projectionReduct].
  IrTerm? _tensorReduct(IrTerm t) {
    final lean = leanNameOf;
    final sibling = siblingNamed;
    if (lean == null || sibling == null) return null;
    final read = _tensorAt(t);
    if (read == null) return null;
    final (:tensor, :isUnit, :args, structure: name, :isAt, :inner) = read;
    final objects = whnf(args[0]);
    if (objects is IrSort) {
      if (objects.isProp || !isAt(const {_typesMonoidal})) return null;
      if (!isUnit) return IrBinary(IrBinaryOp.prod, args[3], args[4]);
      final one = sibling(tensor.ref, 'PUnit');
      return one == null ? null : IrConst(one);
    }
    final (type, own) = appSpine(objects);
    if (type is! IrConst) return null;

    switch (lean(type.ref)) {
      // {C} [Category C] {D} [Category D]
      case 'CategoryTheory.Functor'
          when own.length == 4 &&
              name == 'CategoryTheory.endofunctorMonoidalCategory':
        final functor = sibling(tensor.ref, isUnit ? _functorId : _functorComp);
        if (functor == null) return null;
        final category = own.sublist(0, 2);
        return mkApps(IrConst(functor), [
          ...category,
          if (!isUnit) ...[...category, ...category, args[3], args[4]],
        ]);
      case _monoidalOpposite
          when own.length == 1 &&
              isAt(const {'CategoryTheory.monoidalCategoryMop'}):
        final mop = sibling(type.ref, '$_monoidalOpposite.mop');
        final unmop = sibling(type.ref, '$_monoidalOpposite.unmop');
        if (mop == null || unmop == null) return null;
        return mkApps(IrConst(mop), [
          own[0],
          inner(own[0], [
            for (final factor in args.sublist(3).reversed)
              mkApps(IrConst(unmop), [own[0], factor]),
          ]),
        ]);
      // {C} [Category C] [MonoidalCategory C] (since 0.159.0): the objects of a
      // center, whose product Mathlib names.
      case 'CategoryTheory.Center'
          when own.length == 3 &&
              isAt(const {'CategoryTheory.Center.instMonoidalCategory'}):
        final product = sibling(
          type.ref,
          isUnit
              ? 'CategoryTheory.Center.tensorUnit'
              : 'CategoryTheory.Center.tensorObj',
        );
        return product == null
            ? null
            : mkApps(IrConst(product), [...own, ...args.sublist(3)]);
      case _opposite
          when own.length == 1 &&
              isAt(const {'CategoryTheory.monoidalCategoryOp'}):
        final op = sibling(type.ref, 'Opposite.op');
        final factors = [
          for (final factor in args.sublist(3)) ?_unopOf(type, own[0], factor),
        ];
        if (op == null || factors.length != args.length - 3) return null;
        return mkApps(IrConst(op), [own[0], inner(own[0], factors)]);
      // (R) [Ring R], or [Semiring R]
      case final category && ('ModuleCat' || 'SemimoduleCat')
          when own.length == 2 &&
              isAt({
                '$category.monoidalCategory',
                '$category.MonoidalCategory.instMonoidalCategoryStruct',
              }):
        final of = sibling(type.ref, '$category.of');
        final carrier = sibling(type.ref, '$category.carrier');
        final product = sibling(type.ref, 'TensorProduct');
        if (of == null || !isUnit && (carrier == null || product == null)) {
          return null;
        }
        const searched = IrHole();
        final ring = own[0];
        // The module underlying a factor.
        IrTerm underlying(IrTerm factor) => mkApps(
          IrConst(carrier!, levels: type.levels),
          [ring, own[1], factor],
        );
        return mkApps(IrConst(of), [
          ring,
          own[1],
          if (isUnit)
            ring
          else
            mkApps(IrConst(product!), [
              ring,
              searched,
              underlying(args[3]),
              underlying(args[4]),
              ...List.filled(4, searched),
            ]),
          searched,
          searched,
        ]);
      // (k) (G) [Semiring k] [Monoid G]
      case _representations
          when own.length == 4 &&
              isAt(const {'$_representations.instMonoidalCategory'}):
        final of = sibling(type.ref, '$_representations.of');
        final action = sibling(type.ref, '$_representations.ρ');
        final carrier = sibling(type.ref, '$_representations.V');
        final trivial = sibling(type.ref, 'Representation.trivial');
        final product = sibling(type.ref, 'TensorProduct');
        final tensorAction = sibling(type.ref, 'Representation.tprod');
        if (of == null ||
            isUnit && trivial == null ||
            !isUnit &&
                (action == null ||
                    carrier == null ||
                    product == null ||
                    tensorAction == null)) {
          return null;
        }
        const searched = IrHole();
        final [ring, monoid, ...] = own;
        final inferred = [ring, monoid, own[2], own[3]];
        if (isUnit) {
          return mkApps(IrConst(of), [
            ...inferred,
            ring,
            searched,
            searched,
            mkApps(IrConst(trivial!), [
              ring,
              monoid,
              ring,
              ...List.filled(4, searched),
            ]),
          ]);
        }
        final factors = args.sublist(3);
        final carriers = [
          for (final factor in factors)
            mkApps(IrConst(carrier!, levels: type.levels), [
              ...inferred,
              factor,
            ]),
        ];
        return mkApps(IrConst(of), [
          ...inferred,
          mkApps(IrConst(product!), [
            ring,
            searched,
            ...carriers,
            ...List.filled(4, searched),
          ]),
          searched,
          searched,
          mkApps(IrConst(tensorAction!), [
            ring,
            monoid,
            ...carriers,
            ...List.filled(6, searched),
            for (final factor in factors)
              mkApps(IrConst(action!), [...inferred, factor]),
          ]),
        ]);
      default:
        return null;
    }
  }

  /// Lean's name of the tensor product of types. For [_tensorReduct].
  static const _typesMonoidal = 'CategoryTheory.typesCartesianMonoidalCategory';

  /// The structures a monoidal one is taken from, by Lean name: each a
  /// projection whose last argument is the instance. For [_tensorAt].
  static const _monoidalParents = {
    'CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct',
    'CategoryTheory.SemiCartesianMonoidalCategory.toMonoidalCategory',
    'CategoryTheory.CartesianMonoidalCategory.toSemiCartesianMonoidalCategory',
  };

  /// [t] read as `X ⊗ Y` or `𝟙_` ([isUnit]), else null (since 0.157.0; before,
  /// within [_tensorReduct]). Its arguments are those of Lean's constant, {C}
  /// [Category C] [self] (X) (Y), or (C) [Category C] [self]; [structure] is
  /// the Lean name of the monoidal structure written there. [isAt] tells
  /// whether it is one of Mathlib's given, or left to search where no local
  /// instance competes, which finds the category's one; and [inner] makes `X ⊗
  /// Y`, or `𝟙_`, of another category, its instances left to search. For
  /// [_tensorReduct] and [_tensorPartReduct].
  ({
    IrConst tensor,
    bool isUnit,
    List<IrTerm> args,
    String? structure,
    bool Function(Set<String> globals) isAt,
    IrTerm Function(IrTerm objects, List<IrTerm> factors) inner,
  })?
  _tensorAt(IrTerm t) {
    final lean = leanNameOf;
    final (tensor, args) = appSpine(t);
    if (lean == null || tensor is! IrConst) return null;
    final isUnit = switch ((lean(tensor.ref), args.length)) {
      ('CategoryTheory.MonoidalCategoryStruct.tensorObj', 5) => false,
      ('CategoryTheory.MonoidalCategoryStruct.tensorUnit', 3) => true,
      _ => null,
    };
    if (isUnit == null) return null;
    var instance = whnf(args[2]);
    while (true) {
      final (head, through) = appSpine(instance);
      if (head is! IrConst ||
          through.length != 3 ||
          !_monoidalParents.contains(lean(head.ref))) {
        break;
      }
      instance = whnf(through[2]);
    }
    final (written, _) = appSpine(instance);
    final structure = written is IrConst ? lean(written.ref) : null;
    return (
      tensor: tensor,
      isUnit: isUnit,
      args: args,
      structure: structure,
      isAt: (globals) =>
          globals.contains(structure) ||
          instance is IrHole &&
              !(categoryCompetes?.call(args[0], monoidal: true) ?? false),
      inner: (objects, factors) =>
          mkApps(tensor, [objects, const IrHole(), const IrHole(), ...factors]),
    );
  }

  /// The categories whose objects wrap one of another category's, and whose
  /// tensor product is of what they wrap: by the Lean name of the projection
  /// to that, the category and its monoidal structures. The other category is
  /// the first parameter of each. For [_tensorPartReduct].
  static const _tensorByParts = {
    'CategoryTheory.Mon.X': (
      category: 'CategoryTheory.Mon',
      structures: {
        'CategoryTheory.Mon.monMonoidalStruct',
        'CategoryTheory.Mon.monMonoidal',
        'CategoryTheory.Mon.instCartesianMonoidalCategory',
      },
    ),
    'CategoryTheory.AddMon.X': (
      category: 'CategoryTheory.AddMon',
      structures: {
        'CategoryTheory.AddMon.monMonoidalStruct',
        'CategoryTheory.AddMon.monMonoidal',
        'CategoryTheory.AddMon.instCartesianMonoidalCategory',
      },
    ),
    'CategoryTheory.Grp.X': (
      category: 'CategoryTheory.Grp',
      structures: {
        'CategoryTheory.Grp.instMonoidalCategoryStruct',
        'CategoryTheory.Grp.instMonoidalCategory',
        'CategoryTheory.Grp.instCartesianMonoidalCategory',
      },
    ),
    'CategoryTheory.AddGrp.X': (
      category: 'CategoryTheory.AddGrp',
      structures: {
        'CategoryTheory.AddGrp.instMonoidalCategoryStruct',
        'CategoryTheory.AddGrp.instMonoidalCategory',
        'CategoryTheory.AddGrp.instCartesianMonoidalCategory',
      },
    ),
    'CategoryTheory.ObjectProperty.FullSubcategory.obj': (
      category: 'CategoryTheory.ObjectProperty.FullSubcategory',
      structures: {
        'CategoryTheory.ObjectProperty.instMonoidalCategoryStructFullSubcategory',
        'CategoryTheory.ObjectProperty.fullMonoidalSubcategory',
        'CategoryTheory.CartesianMonoidalCategory.fullSubcategory',
      },
    ),
  };

  /// The tensor products of functors that are taken value by value. For
  /// [_tensorPartReduct].
  static const _pointwiseMonoidal = {
    'CategoryTheory.Monoidal.functorCategoryMonoidalStruct',
    'CategoryTheory.Monoidal.functorCategoryMonoidal',
    'CategoryTheory.Functor.cartesianMonoidalCategory',
  };

  /// A part of `X ⊗ Y`, or of `𝟙_`, ([t]) as the monoidal structure defines it
  /// (since 0.157.0), else null:
  ///
  /// - `(M ⊗ N).X` of monoid and group objects is `M.X ⊗ N.X`, and so is the
  ///   object of a full subcategory ([_tensorByParts]);
  /// - `(F ⊗ G).obj X` is `F.obj X ⊗ G.obj X`, and `(F ⊗ G).map f` is `F.map f
  ///   ⊗ₘ G.map f` ([_pointwiseMonoidal]): of simplicial sets too, which are
  ///   functors to types;
  /// - `(p ⊗ q).1` in a product of categories is `p.1 ⊗ q.1`;
  /// - the points of `X ⊗ Y` in `TopCat` are the pairs of theirs;
  /// - `(Y ⊗ Z).left` over `X` is the pullback of `Y.hom` and `Z.hom`, and `(Y ⊗
  ///   Z).hom` its map to `X` ([_overTensorPart]).
  ///
  /// Not `X ⊗ Y` itself: the structure's constructor would be needed, which the
  /// import may not have. Each is `rfl` in Mathlib. For [_projectionReduct].
  IrTerm? _tensorPartReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null) return null;
    final (part, args) = appSpine(t);
    if (part is! IrConst || args.isEmpty) return null;
    final name = lean(part.ref);
    final byParts = _tensorByParts[name];
    final isOver = _overParts.containsKey(name);
    final isComponent = part.ref == _fst || part.ref == _snd;
    // Which argument is the object: {C} [Category C] {D} [Category D] (F) of a
    // functor's `obj` and `map`, the last of any other's.
    final at = switch (name) {
      _functorObj when args.length == 6 => 4,
      _functorMap when args.length == 8 => 4,
      _ when byParts != null || isOver || name == 'TopCat.carrier' =>
        args.length - 1,
      _ when isComponent && args.length == 3 => 2,
      _ => null,
    };
    if (at == null) return null;
    final read = _tensorAt(whnf(args[at]));
    if (read == null) return null;
    final (:tensor, :isUnit, args: whole, structure: _, :isAt, :inner) = read;
    final factors = whole.sublist(3);
    // [part] of each factor.
    List<IrTerm> parts() => [
      for (final f in factors)
        mkApps(part, [...args.sublist(0, at), f, ...args.sublist(at + 1)]),
    ];

    if (isComponent) {
      final objects = whnf(whole[0]);
      if (objects is! IrBinary ||
          objects.op != IrBinaryOp.prod ||
          !isAt(const {'CategoryTheory.MonoidalCategory.prodMonoidal'})) {
        return null;
      }
      final category = part.ref == _fst ? objects.left : objects.right;
      return inner(category, isUnit ? const [] : parts());
    }
    final category = switch (name) {
      _functorObj || _functorMap => 'CategoryTheory.Functor',
      'TopCat.carrier' => 'TopCat',
      _ when isOver => 'CategoryTheory.Over',
      _ => byParts!.category,
    };
    final own = _argumentsOfType(whole[0], category);
    if (own == null) return null;
    if (isOver) {
      return _overTensorPart(part, own, factors, read.structure);
    }
    switch (name) {
      case 'TopCat.carrier':
        if (!isAt(const {'TopCat.instCartesianMonoidalCategory'})) return null;
        if (isUnit) {
          final one = siblingNamed?.call(part.ref, 'PUnit');
          return one == null ? null : IrConst(one);
        }
        final [first, second] = parts();
        return IrBinary(IrBinaryOp.prod, first, second);
      case _functorObj:
        return isAt(_pointwiseMonoidal) ? inner(own[2], parts()) : null;
      case _functorMap:
        if (isUnit || !isAt(_pointwiseMonoidal)) return null;
        final tensorHom = siblingNamed?.call(
          tensor.ref,
          'CategoryTheory.MonoidalCategoryStruct.tensorHom',
        );
        final obj = siblingNamed?.call(part.ref, _functorObj);
        if (tensorHom == null || obj == null) return null;
        // {C} [Category C] [self] {X₁} {Y₁} {X₂} {Y₂} (f) (g)
        return mkApps(IrConst(tensorHom), [
          own[2],
          const IrHole(),
          const IrHole(),
          for (final f in factors)
            for (final x in args.sublist(5, 7))
              mkApps(IrConst(obj), [...args.sublist(0, 4), f, x]),
          ...parts(),
        ]);
      default:
        return isAt(byParts!.structures) ? inner(own[0], parts()) : null;
    }
  }

  /// `c ⊙ₗ d` or `d ⊙ᵣ c` ([t]) of a monoidal category acting on itself, which is
  /// `c ⊗ d` or `d ⊗ c` (since 0.157.0, Mathlib's `selfLeftAction` and
  /// `selfRightAction`, by `rfl`); null at any other action. Left to search, the
  /// action of a category on itself is that one, where no local instance gives
  /// another. For [_projectionReduct].
  IrTerm? _selfActionReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null) return null;
    // {C} {D} [Category C] [Category D] [MonoidalCategoryStruct C] [self] and
    // the two objects, as the tensor product takes them.
    final (action, args) = appSpine(t);
    if (action is! IrConst || args.length != 8) return null;
    const classes = 'CategoryTheory.MonoidalCategory';
    final side = switch (lean(action.ref)) {
      '$classes.MonoidalLeftActionStruct.actionObj' => 'Left',
      '$classes.MonoidalRightActionStruct.actionObj' => 'Right',
      _ => null,
    };
    if (side == null) return null;
    final category = meta.instantiate(whnf(args[0]));
    if (containsMVar(category) ||
        category != meta.instantiate(whnf(args[1])) ||
        (categoryCompetes?.call(category, acting: true) ?? false)) {
      return null;
    }
    var instance = whnf(args[5]);
    final (parent, through) = appSpine(instance);
    if (parent is IrConst &&
        through.isNotEmpty &&
        lean(parent.ref) ==
            '$classes.Monoidal${side}Action.toMonoidal${side}ActionStruct') {
      instance = whnf(through.last);
    }
    final (structure, _) = appSpine(instance);
    if (instance is! IrHole &&
        !(structure is IrConst &&
            lean(structure.ref) == '$classes.self${side}Action')) {
      return null;
    }
    final tensor = siblingNamed?.call(
      action.ref,
      'CategoryTheory.MonoidalCategoryStruct.tensorObj',
    );
    return tensor == null
        ? null
        : mkApps(IrConst(tensor), [
            args[0],
            args[2],
            args[4],
            args[6],
            args[7],
          ]);
  }

  /// The arguments [type] gives the type of Lean name [name], once what it is
  /// defined as is unfolded (`SSet` is a type of functors), or null where it is
  /// another. For [_tensorPartReduct].
  List<IrTerm>? _argumentsOfType(IrTerm type, String name) {
    // The budget of the [unify] call in progress; what it spends is given back
    // where the type is another. Without one, [whnfUnfolded]'s bound.
    final budget = _unfoldingsLeft;
    var left = budget ?? _maxUnfoldings;
    var unfolded = whnf(type);
    while (true) {
      final (head, own) = appSpine(unfolded);
      if (head is IrConst && leanNameOf?.call(head.ref) == name) {
        if (budget != null) _unfoldingsLeft = left;
        return own;
      }
      if (left == 0 || _unfoldableHead(unfolded) == null) {
        _unfoldingsLeft = budget;
        return null;
      }
      left--;
      unfolded = whnf(_unfold(unfolded));
    }
  }

  /// The projections of an object over another, by Lean name, `Over`'s own and
  /// those of the comma category it is: whether each is the map. For
  /// [_tensorPartReduct] and [_overTensorPart].
  static const _overParts = {
    'CategoryTheory.Over.left': false,
    'CategoryTheory.Comma.left': false,
    'CategoryTheory.Over.hom': true,
    'CategoryTheory.Comma.hom': true,
  };

  /// `(Y ⊗ Z).left` or `(Y ⊗ Z).hom` ([part]) of objects over `X`, or those of
  /// `𝟙_`, which is `𝟙 X`; [own] being `Over`'s arguments and [factors] `Y` and
  /// `Z` (since 0.157.0). No structure of `Over X` is a global instance, so only
  /// where [structure] is one of Mathlib's two:
  ///
  /// - `Over.cartesianMonoidalCategory`: `pullback Y.hom Z.hom`, and
  ///   `pullback.fst _ _ ≫ Y.hom`;
  /// - `ChosenPullbacksAlong.cartesianMonoidalCategoryOver`: `pullbackObj Y.hom
  ///   Z.hom`, and `snd _ _ ≫ Z.hom`.
  ///
  /// Null where the import lacks one of these. For [_tensorPartReduct].
  IrTerm? _overTensorPart(
    IrConst part,
    List<IrTerm> own,
    List<IrTerm> factors,
    String? structure,
  ) {
    const chosen = 'CategoryTheory.ChosenPullbacksAlong';
    // The pullback, the projection its map starts with, and of which factor.
    final (String, String, int)? names = switch (structure) {
      'CategoryTheory.Over.cartesianMonoidalCategory' => (
        'CategoryTheory.Limits.pullback',
        'CategoryTheory.Limits.pullback.fst',
        0,
      ),
      '$chosen.cartesianMonoidalCategoryOver' => (
        '$chosen.pullbackObj',
        '$chosen.snd',
        1,
      ),
      _ => null,
    };
    // {T} [Category T] (X)
    if (names == null || own.length != 3) return null;
    IrConst? named(String name) => switch (siblingNamed?.call(part.ref, name)) {
      final ref? => IrConst(ref),
      null => null,
    };
    final isMap = _overParts[leanNameOf!(part.ref)]!;
    final [objects, category, base] = own;
    if (factors.isEmpty) {
      if (!isMap) return base;
      final id = named('CategoryTheory.CategoryStruct.id');
      return id == null ? null : mkApps(id, [objects, const IrHole(), base]);
    }
    final (pullbackName, projectionName, side) = names;
    final pullback = named(pullbackName);
    final left = named('CategoryTheory.Over.left');
    final hom = named('CategoryTheory.Over.hom');
    if (pullback == null || left == null || hom == null) return null;
    final sources = [
      for (final f in factors) mkApps(left, [...own, f]),
    ];
    final maps = [
      for (final f in factors) mkApps(hom, [...own, f]),
    ];
    // Of all four: {C} [Category C], what the two maps start at, what they end
    // at, the maps, and that they have a pullback, or the one chosen.
    final arguments = [
      objects,
      category,
      ...sources,
      base,
      ...maps,
      const IrHole(),
    ];
    final object = mkApps(pullback, arguments);
    if (!isMap) return object;
    final projection = named(projectionName);
    final comp = named('CategoryTheory.CategoryStruct.comp');
    if (projection == null || comp == null) return null;
    return mkApps(comp, [
      objects,
      const IrHole(),
      object,
      sources[side],
      base,
      mkApps(projection, arguments),
      maps[side],
    ]);
  }

  /// `(forget₂ (Rep k G) (ModuleCat k)).obj A`, [own] being the arguments of
  /// that `forget₂` and [object] its `A`, as `ModuleCat.of k A.V`, the module a
  /// representation is on (since 0.153.0, Mathlib's `rfl` lemma
  /// `Rep.forget₂_moduleCat_obj`); null at any other two categories. For
  /// [_functorObjReduct].
  IrTerm? _forgottenRepresentation(List<IrTerm> own, IrTerm object) {
    final lean = leanNameOf;
    final sibling = siblingNamed;
    // (C) [Category C] {FC} {CC} [FunLike] [ConcreteCategory] (D) …, the
    // `HasForget₂` instance last.
    if (lean == null || sibling == null || own.length < 8) return null;
    final (source, from) = appSpine(whnf(own[0]));
    final (target, to) = appSpine(whnf(own[6]));
    if (source is! IrConst ||
        target is! IrConst ||
        lean(source.ref) != _representations ||
        lean(target.ref) != 'ModuleCat' ||
        from.length != 4 ||
        to.length != 2) {
      return null;
    }
    final (instance, _) = appSpine(whnf(own.last));
    if (instance is! IrHole &&
        !(instance is IrConst &&
            lean(instance.ref) == '$_representations.hasForgetToModuleCat')) {
      return null;
    }
    final of = sibling(target.ref, 'ModuleCat.of');
    final carrier = sibling(source.ref, '$_representations.V');
    if (of == null || carrier == null) return null;
    // The module's own operations, where the import has them.
    IrTerm operation(String field) {
      final projection = sibling(source.ref, '$_representations.$field');
      return projection == null
          ? const IrHole()
          : mkApps(IrConst(projection), [...from, object]);
    }

    return mkApps(IrConst(of), [
      ...to,
      mkApps(IrConst(carrier, levels: source.levels), [...from, object]),
      operation('hV1'),
      operation('hV2'),
    ]);
  }

  /// The Lean name of the category of representations of a monoid. For
  /// [_tensorReduct] and [_forgottenRepresentation].
  static const _representations = 'Rep';

  /// `F.obj X` ([t]) at a functor Mathlib defines by what it does to objects
  /// (since 0.144.0): `(F ⋙ G).obj X` is `G.obj (F.obj X)`, `(𝟭 C).obj X` is
  /// `X`, and `((Functor.const J).obj X).obj j` is `X`. Null at any other.
  /// Each is a structure instance whose `obj` field Lean projects by `rfl`
  /// (`Functor.comp_obj`, `Functor.id_obj`, `Functor.const_obj_obj`); the
  /// importer keeps the functors themselves folded, as Mathlib states them.
  /// All are told by Lean name ([leanNameOf]). For [_projectionReduct].
  IrTerm? _functorObjReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null) return null;
    // {C} [Category C] {D} [Category D] (F) (X)
    final (obj, args) = appSpine(t);
    if (obj is! IrConst || args.length != 6 || lean(obj.ref) != _functorObj) {
      return null;
    }
    final (functor, own) = appSpine(whnf(args[4]));
    if (functor is! IrConst) return null;
    switch (lean(functor.ref)) {
      // (C) [Category C]
      case 'CategoryTheory.Functor.id' when own.length == 2:
        return args[5];
      // {C} [Category C] {D} [Category D] {E} [Category E] (F) (G)
      case 'CategoryTheory.Functor.comp' when own.length == 8:
        final inner = mkApps(obj, [...own.sublist(0, 4), own[6], args[5]]);
        return mkApps(obj, [...own.sublist(2, 6), own[7], inner]);
      // `(Functor.const J).obj X`, itself an `obj` of six arguments.
      case _functorObj when own.length == 6:
        final (constant, given) = appSpine(whnf(own[4]));
        if (constant is! IrConst) return null;
        return switch ((lean(constant.ref), given.length)) {
          ('CategoryTheory.Functor.const', _) => own[5],
          // (C) [Category C] {X} {Y} (f)
          ('TopCat.Presheaf.pushforward', 5) => _pushforwardSections(
            obj,
            args,
            presheaf: own[5],
            arrow: given[4],
            ends: given.sublist(2, 4),
          ),
          _ => null,
        };
      // {C} [Category C] (X): the constant functor at `X` (since 0.147.0),
      // whose one object an object over or under another maps to.
      case 'CategoryTheory.Functor.fromPUnit' when own.length == 3:
        return own[2];
      // {C} [Category C] {X} {Y} {Z} (f) (g): the diagrams of a pullback and of
      // a pushout (since 0.154.0), `f : X ⟶ Z` and `g : Y ⟶ Z`, or `f : X ⟶ Y`
      // and `g : X ⟶ Z`.
      case _cospan when own.length == 7:
        return switch (_pointOfSpan(args[5])) {
          'left' => own[2],
          'right' => own[3],
          'center' => own[4],
          _ => null,
        };
      case _span when own.length == 7:
        return switch (_pointOfSpan(args[5])) {
          'left' => own[3],
          'right' => own[4],
          'center' => own[2],
          _ => null,
        };
      // The module a representation is on (since 0.153.0).
      case 'CategoryTheory.forget₂':
        return _forgottenRepresentation(own, args[5]);
      // {X} {Y} (f): the preimage of an open set (since 0.158.0). That of the
      // whole space is the whole space, and that under `f ≫ g` the preimage
      // under `f` of the one under `g`.
      case '$_opens.map' when own.length == 3:
        // `unop (op U)`, as a functor of the opposite category has it, is `U`.
        final set = whnf(args[5]);
        final lookup = projectionOf;
        final (open, _) = appSpine(
          lookup == null
              ? set
              : projectionReduct(set, lookup, whnf: whnf) ?? set,
        );
        if (open is IrConst && lean(open.ref) == 'Top.top') {
          // {α} [self]
          return mkApps(open, [args[2], const IrHole()]);
        }
        final map = whnf(own[2]);
        final (arrow, ends) = appSpine(_baseOfComposition(map) ?? map);
        return switch ((
          arrow is IrConst ? lean(arrow.ref) : null,
          ends.length,
        )) {
          ('CategoryTheory.CategoryStruct.id', 3) => args[5],
          // {obj} [self] {X} {Y} {Z} (f) (g)
          ('CategoryTheory.CategoryStruct.comp', 7) => mkApps(obj, [
            // The open sets of the space between are not written anywhere.
            const IrHole(),
            const IrHole(),
            args[2],
            args[3],
            mkApps(functor, [ends[2], ends[3], ends[5]]),
            mkApps(obj, [
              args[0],
              args[1],
              const IrHole(),
              const IrHole(),
              mkApps(functor, [ends[3], ends[4], ends[6]]),
              args[5],
            ]),
          ]),
          _ => null,
        };
      // {C} [Category C] {D} [Category D] {E} [Category E] {E'} [Category E']
      // (F) (G): of two joined categories (since 0.158.0), side by side.
      case 'CategoryTheory.Join.mapPair' when own.length == 10:
        final side = _sideOf(args[5]);
        if (side == null) return null;
        final (:constructor, :isLeft, :value) = side;
        final image = mkApps(obj, [
          ...isLeft
              ? [own[0], own[1], own[4], own[5], own[8]]
              : [own[2], own[3], own[6], own[7], own[9]],
          value,
        ]);
        return mkApps(constructor, [...own.sublist(4, 8), image]);
      default:
        final parts = _functorFromSides(functor, own);
        final side = parts == null ? null : _sideOf(args[5]);
        return side == null
            ? null
            : mkApps(obj, [...parts!(isLeft: side.isLeft), side.value]);
    }
  }

  /// The sections of a presheaf pushed forward along [arrow], between the two
  /// spaces [ends] (since 0.158.0): `((pushforward C f).obj F).obj U` is `F.obj
  /// ((Opens.map f).op.obj U)`, the sections of [presheaf] over the preimage,
  /// by `rfl`. [args] are those of the outer `obj`. Null where the import has no
  /// `Opens.map` or `Functor.op`. For [_functorObjReduct].
  IrTerm? _pushforwardSections(
    IrConst obj,
    List<IrTerm> args, {
    required IrTerm presheaf,
    required IrTerm arrow,
    required List<IrTerm> ends,
  }) {
    final preimage = siblingNamed?.call(obj.ref, '$_opens.map');
    final op = siblingNamed?.call(obj.ref, 'CategoryTheory.Functor.op');
    if (preimage == null || op == null) return null;
    // The open sets of the two spaces are for the functors to tell.
    const hole = IrHole();
    final map = mkApps(IrConst(preimage), [...ends, arrow]);
    return mkApps(obj, [
      hole,
      hole,
      args[2],
      args[3],
      presheaf,
      mkApps(obj, [
        for (var i = 0; i < 4; i++) hole,
        // {C} [Category C] {D} [Category D] (F)
        mkApps(IrConst(op), [for (var i = 0; i < 4; i++) hole, map]),
        args[5],
      ]),
    ]);
  }

  /// The arrows a map of schemes is made of, by Lean name, each a projection
  /// whose last argument is the arrow before: a composition of the one is the
  /// composition of the other. For [_baseOfComposition].
  static const _schemeArrows = {
    'AlgebraicGeometry.LocallyRingedSpace.Hom.toHom',
    'AlgebraicGeometry.LocallyRingedSpace.Hom.toShHom',
    'AlgebraicGeometry.Scheme.Hom.toLRSHom',
    "AlgebraicGeometry.Scheme.Hom.toLRSHom'",
    'CategoryTheory.InducedCategory.Hom.hom',
    // Which turns a composition round.
    _unopArrow,
  };

  /// Lean's name of the arrow `f.unop` of one in an opposite category. For
  /// [_baseOfComposition].
  static const _unopArrow = 'Quiver.Hom.unop';

  /// `(f ≫ g).base` applied to a point ([t]), which is `g.base (f.base x)`, and
  /// `(𝟙 X).base x`, which is `x` (since 0.158.0); null for any other term. By
  /// `rfl`, as maps of spaces are functions. For [_unify].
  IrTerm? _baseOfCompositionApplied(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    // {F} {α} {β} [self] (f) (x)
    final (coe, args) = appSpine(t);
    if (coe is! IrConst ||
        args.length != 6 ||
        lean(coe.ref) != 'DFunLike.coe') {
      return null;
    }
    // {C} [Category C] {FC} {CC} [_] [_] {X} {Y} (f)
    final (hom, given) = appSpine(whnf(args[4]));
    if (hom is! IrConst ||
        given.length != 9 ||
        lean(hom.ref) != 'CategoryTheory.ConcreteCategory.hom') {
      return null;
    }
    final composed = _baseOfComposition(whnf(given[8]));
    if (composed == null) return null;
    final (_, parts) = appSpine(composed);
    // An identity has no arrows: {obj} [self] (X).
    if (parts.length == 3) return args[5];
    const hole = IrHole();
    IrTerm apply(IrTerm map, IrTerm x) => mkApps(coe, [
      for (var i = 0; i < 4; i++) hole,
      mkApps(hom, [...given.sublist(0, 6), hole, hole, map]),
      x,
    ]);
    return apply(parts[6], apply(parts[5], args[5]));
  }

  /// The map of spaces under a composition of maps of schemes ([t]), or under an
  /// identity, as the composition of theirs, or the identity (since 0.158.0):
  /// `(f ≫ g).base` is `f.base ≫ g.base`, by `rfl`, through each of
  /// [_schemeArrows]. Null for any other term. For [_projectionReduct].
  IrTerm? _baseOfComposition(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null || t is! IrApp) return null;
    // {C} [Category C] {X} {Y} (self)
    final (base, args) = appSpine(t);
    if (base is! IrConst ||
        args.length != 5 ||
        lean(base.ref) != 'AlgebraicGeometry.PresheafedSpace.Hom.base') {
      return null;
    }
    const hole = IrHole();
    // The projections from the arrow to its base, the outermost first, without
    // the ends of each: those of `f` and `g` are for these to tell.
    final through = <IrTerm Function(IrTerm)>[
      (arrow) => mkApps(base, [args[0], args[1], hole, hole, arrow]),
    ];
    var arrow = whnf(args[4]);
    var isReversed = false;
    while (true) {
      final (head, own) = appSpine(arrow);
      if (head is! IrConst) return null;
      final name = lean(head.ref);
      if (_schemeArrows.contains(name) && own.length >= 3) {
        if (name == _unopArrow) isReversed = !isReversed;
        final parameters = own.sublist(0, own.length - 3);
        through.add(
          (inner) => mkApps(head, [...parameters, hole, hole, inner]),
        );
        arrow = whnf(own.last);
        continue;
      }
      IrTerm baseOf(IrTerm inner) =>
          through.reversed.fold(inner, (term, project) => project(term));
      return switch ((name, own.length)) {
        // {obj} [self] (X), and {obj} [self] {X} {Y} {Z} (f) (g)
        ('CategoryTheory.CategoryStruct.id', 3) when through.length > 1 =>
          mkApps(head, [hole, hole, hole]),
        ('CategoryTheory.CategoryStruct.comp', 7) when through.length > 1 =>
          mkApps(head, [
            for (var i = 0; i < 5; i++) hole,
            baseOf(own[isReversed ? 6 : 5]),
            baseOf(own[isReversed ? 5 : 6]),
          ]),
        _ => null,
      };
    }
  }

  /// Which side of a sum or of a join of two categories the object [x] is of,
  /// its [constructor] (`Sum.inl`, `Join.right`) and what that is given; null
  /// when it is not known (since 0.158.0). For [_functorObjReduct] and
  /// [_functorMapReduct].
  ({IrConst constructor, bool isLeft, IrTerm value})? _sideOf(IrTerm x) {
    // {α} {β} (a), and {C} [Category C] {D} [Category D] (a)
    final (head, own) = appSpine(whnf(x));
    if (head is! IrConst) return null;
    final isLeft = switch ((leanNameOf?.call(head.ref), own.length)) {
      ('Sum.inl', 3) || ('CategoryTheory.Join.left', 5) => true,
      ('Sum.inr', 3) || ('CategoryTheory.Join.right', 5) => false,
      _ => null,
    };
    return isLeft == null
        ? null
        : (constructor: head, isLeft: isLeft, value: own.last);
  }

  /// The functor out of a sum or a join of two categories that [functor],
  /// applied to [own], is on each side: {C} [Category C] {D} [Category D] (F),
  /// as `F.obj` takes them; null for any other functor (since 0.158.0).
  /// `(F.sum' G).obj (inl X)` is `F.obj X`, and `(Join.mkFunctor F G α).obj
  /// (right Y)` is `G.obj Y`, both `rfl`; the importer gives the two no
  /// unfolding, as they tell the sides apart by a `match`. For
  /// [_functorObjReduct] and [_functorMapReduct].
  List<IrTerm> Function({required bool isLeft})? _functorFromSides(
    IrConst functor,
    List<IrTerm> own,
  ) {
    // {A} [Category A] {B} [Category B] {C} [Category C] (F) (G), and a join's
    // arrow between the two.
    final isKnown = switch (leanNameOf?.call(functor.ref)) {
      "CategoryTheory.Functor.sum'" => own.length == 8,
      'CategoryTheory.Join.mkFunctor' => own.length == 9,
      _ => false,
    };
    if (!isKnown) return null;
    return ({required isLeft}) => [
      ...isLeft ? own.sublist(0, 2) : own.sublist(2, 4),
      own[4],
      own[5],
      isLeft ? own[6] : own[7],
    ];
  }

  /// `F.map f` ([t]) at a composition, `G.map (F.map f)` for `(F ⋙ G).map f`,
  /// or at the identity functor, `f` (since 0.150.0): what
  /// [_functorObjReduct] is for objects (`Functor.comp_map`, `Functor.id_map`,
  /// both `rfl`). Null at any other. For [_projectionReduct].
  IrTerm? _functorMapReduct(IrTerm t) {
    final lean = leanNameOf;
    if (lean == null) return null;
    // {C} [Category C] {D} [Category D] (F) {X} {Y} (f)
    final (map, args) = appSpine(t);
    if (map is! IrConst || args.length != 8 || lean(map.ref) != _functorMap) {
      return null;
    }
    final (functor, own) = appSpine(whnf(args[4]));
    if (functor is! IrConst) return null;
    switch (lean(functor.ref)) {
      case _functorId when own.length == 2:
        return args[7];
      case _cospan || _span when own.length == 7:
        final (arrow, _) = appSpine(whnf(args[7]));
        return switch (arrow is IrConst ? lean(arrow.ref) : null) {
          'CategoryTheory.Limits.WalkingCospan.Hom.inl' ||
          'CategoryTheory.Limits.WalkingSpan.Hom.fst' => own[5],
          'CategoryTheory.Limits.WalkingCospan.Hom.inr' ||
          'CategoryTheory.Limits.WalkingSpan.Hom.snd' => own[6],
          _ => null,
        };
      case _functorComp when own.length == 8:
        final obj = siblingNamed?.call(map.ref, _functorObj);
        if (obj == null) return null;
        final first = own.sublist(0, 4);
        IrTerm image(IrTerm x) => mkApps(IrConst(obj), [...first, own[6], x]);
        return mkApps(map, [
          ...own.sublist(2, 6),
          own[7],
          image(args[5]),
          image(args[6]),
          mkApps(map, [...first, own[6], ...args.sublist(5)]),
        ]);
      default:
        // An arrow of one side of a sum or of a join (since 0.158.0), which is
        // `ULift.up f`: {α} (f).
        final parts = _functorFromSides(functor, own);
        if (parts == null) return null;
        final (up, lifted) = appSpine(whnf(args[7]));
        if (up is! IrConst ||
            lifted.length != 2 ||
            lean(up.ref) != 'ULift.up') {
          return null;
        }
        final from = _sideOf(args[5]), to = _sideOf(args[6]);
        if (from == null || to == null || from.isLeft != to.isLeft) return null;
        return mkApps(map, [
          ...parts(isLeft: from.isLeft),
          from.value,
          to.value,
          lifted[1],
        ]);
    }
  }

  /// Lean's names of the diagrams of a pullback and of a pushout. For
  /// [_functorObjReduct] and [_functorMapReduct].
  static const _cospan = 'CategoryTheory.Limits.cospan';
  static const _span = 'CategoryTheory.Limits.span';

  /// Which point of a pullback's or a pushout's diagram [t] is, `left`, `right`
  /// or `center`, or null when it is not known (since 0.154.0). Mathlib's
  /// `WalkingCospan.left` is an abbreviation of `some WalkingPair.left`, and
  /// `WalkingCospan.one` of `none`: either is read. `cospan_left`, `span_zero`
  /// and the like are `rfl`. For [_functorObjReduct].
  String? _pointOfSpan(IrTerm t) {
    final (head, args) = appSpine(whnf(t));
    if (head is! IrConst) return null;
    const limits = 'CategoryTheory.Limits';
    switch (leanNameOf?.call(head.ref)) {
      case '$limits.WalkingCospan.left' || '$limits.WalkingSpan.left':
        return 'left';
      case '$limits.WalkingCospan.right' || '$limits.WalkingSpan.right':
        return 'right';
      case '$limits.WalkingCospan.one' ||
          '$limits.WalkingSpan.zero' ||
          'Option.none':
        return 'center';
      case 'Option.some' when args.isNotEmpty:
        final (side, _) = appSpine(whnf(args.last));
        return switch (side is IrConst ? leanNameOf?.call(side.ref) : null) {
          '$limits.WalkingPair.left' => 'left',
          '$limits.WalkingPair.right' => 'right',
          _ => null,
        };
      default:
        return null;
    }
  }

  /// Whether [x] and [y] are one composition of functors (since 0.150.0),
  /// however it is bracketed and whatever identity functors are in it: `(F ⋙
  /// G) ⋙ H` is `F ⋙ (G ⋙ H)`, and `F ⋙ 𝟭 D` is `F` (`Functor.assoc`,
  /// `Functor.comp_id`, `Functor.id_comp`, all `rfl` by Lean's η for
  /// structures). The functors composed are compared in order. Not where the
  /// two have nothing to rearrange, nor where either mentions what is still to
  /// solve: which functor it stands for would be a guess. For [_unify].
  bool _compositionsMeet(IrTerm x, IrTerm y) {
    final lean = leanNameOf;
    if (lean == null) return false;
    var rearranged = false;
    // The functors [t] composes, first applied first.
    List<IrTerm> chain(IrTerm t, {required bool inside}) {
      final (head, own) = appSpine(whnf(t));
      final name = head is IrConst ? lean(head.ref) : null;
      if (name == _functorComp && own.length == 8) {
        if (inside) rearranged = true;
        return [...chain(own[6], inside: true), ...chain(own[7], inside: true)];
      }
      if (inside && name == _functorId && own.length == 2) {
        rearranged = true;
        return const [];
      }
      return [t];
    }

    bool composes(IrTerm t) {
      final (head, own) = appSpine(t);
      return head is IrConst &&
          own.length == 8 &&
          lean(head.ref) == _functorComp;
    }

    if (!composes(x) && !composes(y)) return false;
    if (_hasUnsolved(x) || _hasUnsolved(y)) return false;
    final left = chain(x, inside: false);
    final right = chain(y, inside: false);
    if (!rearranged || left.length != right.length) return false;
    for (var i = 0; i < left.length; i++) {
      if (!_unify(left[i], right[i])) return false;
    }
    return true;
  }

  /// Whether [x] and [y] are one representation, restricted along the same maps
  /// of groups (since 0.157.0): `Rep.res (g ∘ f) C` is `Rep.res f (Rep.res g
  /// C)`, and `Rep.res id A` is `A` (Mathlib's `Rep.res_id`, by `rfl`: a
  /// representation is its type and its action, by Lean's η for structures).
  /// `(Rep.resFunctor f).obj A` and `Rep.of (A.ρ.comp f)` are such restrictions
  /// too. The maps are compared in order, as [_compositionsMeet]'s functors are,
  /// and nothing where either side mentions what is still to solve. For
  /// [_unify].
  bool _restrictionsMeet(IrTerm x, IrTerm y) {
    final lean = leanNameOf;
    if (lean == null) return false;
    // Each map restricted along, the last first, and what is restricted.
    var restricts = false;
    void addMaps(IrTerm map, List<IrTerm> maps) {
      final (head, own) = appSpine(whnf(map));
      switch (head is IrConst ? lean(head.ref) : null) {
        // {M} {N} {P} [MulOne M] [MulOne N] [MulOne P] (g) (f)
        case 'MonoidHom.comp' when own.length == 8:
          addMaps(own[7], maps);
          addMaps(own[6], maps);
        case 'MonoidHom.id':
          break;
        default:
          maps.add(map);
      }
    }

    (List<IrTerm>, IrTerm) read(IrTerm t) {
      final maps = <IrTerm>[];
      var representation = t;
      while (true) {
        final (head, own) = appSpine(whnf(representation));
        final name = head is IrConst ? lean(head.ref) : null;
        if (name == '$_representations.res' && own.length == 8) {
          // {k} [Semiring k] {G} {H} [Monoid G] [Monoid H] (f) (A)
          addMaps(own[6], maps);
          representation = own[7];
        } else if (name == _functorObj && own.length == 6) {
          final (functor, given) = appSpine(whnf(own[4]));
          if (functor is! IrConst ||
              given.length != 7 ||
              lean(functor.ref) != '$_representations.resFunctor') {
            return (maps, representation);
          }
          addMaps(given[6], maps);
          representation = own[5];
        } else if (name == '$_representations.of' && own.length == 8) {
          final (comp, composed) = appSpine(whnf(own[7]));
          if (comp is! IrConst ||
              composed.length != 8 ||
              lean(comp.ref) != 'MonoidHom.comp') {
            return (maps, representation);
          }
          final (action, of) = appSpine(whnf(composed[6]));
          if (action is! IrConst ||
              of.length != 5 ||
              lean(action.ref) != '$_representations.ρ') {
            return (maps, representation);
          }
          addMaps(composed[7], maps);
          representation = of[4];
        } else {
          return (maps, representation);
        }
        restricts = true;
      }
    }

    final (xMaps, xOf) = read(x);
    final (yMaps, yOf) = read(y);
    if (!restricts || xMaps.length != yMaps.length) return false;
    if (_hasUnsolved(x) || _hasUnsolved(y)) return false;
    // Something was read off one of the two: they are no longer as given.
    if (identical(xOf, x) && identical(yOf, y)) return false;
    for (var i = 0; i < xMaps.length; i++) {
      if (!_unify(xMaps[i], yMaps[i])) return false;
    }
    return _unify(xOf, yOf);
  }

  /// Lean's names of a functor's action on objects and on arrows, of the
  /// identity functor and of the composition of two. For [_functorObjReduct],
  /// [_functorMapReduct] and [_compositionsMeet].
  static const _functorObj = 'CategoryTheory.Functor.obj';
  static const _functorMap = 'CategoryTheory.Functor.map';
  static const _functorId = 'CategoryTheory.Functor.id';
  static const _functorComp = 'CategoryTheory.Functor.comp';

  /// Whether [x] and [y] are of one same type that has a single element by
  /// Lean's η for structures (since 0.147.0): `PUnit`, or `Discrete PUnit`,
  /// whose one field is one. `X.right` and `Y.right` of two objects over `S`
  /// are such, so `𝟙 X.right` is an arrow `X.right ⟶ Y.right` (`Over.homMk`).
  /// Neither mentions what is still to solve: nothing would be assigned. For
  /// [_unify].
  bool _onlyElementsMeet(IrTerm x, IrTerm y) {
    if (_hasUnsolved(x) || _hasUnsolved(y)) return false;
    final type = typeOfTerm?.call(meta.instantiate(x));
    if (type == null || !_hasOneElement(type)) return false;
    final other = typeOfTerm?.call(meta.instantiate(y));
    return other != null && unify(type, other);
  }

  /// The structures [_functorsMeet] compares part by part, by their
  /// constructor's Lean name: how many parameters it takes first, the
  /// projections of its next arguments, the data, and how many arguments it has
  /// in all, the laws last:
  /// - `Functor.mk {C} [Category C] {D} [Category D] obj map`;
  /// - `NatTrans.mk {C} [Category C] {D} [Category D] {F} {G} app` (since
  ///   0.150.0: `𝟭 C ◁ α` is `α`, as an arrow from `𝟭 C ⋙ F`, which is `F`);
  /// - since 0.159.0 cones, objects of comma categories, isomorphisms, the arrows
  ///   of each, and what wraps an object of another category: a cone's opposite,
  ///   taken back, is the cone.
  static const _comparedByParts = {
    'CategoryTheory.Functor.mk': (
      params: 4,
      parts: [_functorObj, _functorMap],
      arity: 8,
    ),
    'CategoryTheory.NatTrans.mk': (
      params: 6,
      parts: ['CategoryTheory.NatTrans.app'],
      arity: 8,
    ),
    // {J} [Category J] {C} [Category C] {F}
    'CategoryTheory.Limits.Cone.mk': (
      params: 5,
      parts: ['CategoryTheory.Limits.Cone.pt', 'CategoryTheory.Limits.Cone.π'],
      arity: 7,
    ),
    'CategoryTheory.Limits.Cocone.mk': (
      params: 5,
      parts: [
        'CategoryTheory.Limits.Cocone.pt',
        'CategoryTheory.Limits.Cocone.ι',
      ],
      arity: 7,
    ),
    // … {A} {B}
    'CategoryTheory.Limits.ConeMorphism.mk': (
      params: 7,
      parts: ['CategoryTheory.Limits.ConeMorphism.hom'],
      arity: 9,
    ),
    'CategoryTheory.Limits.CoconeMorphism.mk': (
      params: 7,
      parts: ['CategoryTheory.Limits.CoconeMorphism.hom'],
      arity: 9,
    ),
    // {C} [Category C] {X} {Y}
    'CategoryTheory.Iso.mk': (
      params: 4,
      parts: ['CategoryTheory.Iso.hom', 'CategoryTheory.Iso.inv'],
      arity: 8,
    ),
    // {A} [Category A] {B} [Category B] {T} [Category T] {L} {R}
    'CategoryTheory.Comma.mk': (
      params: 8,
      parts: [
        'CategoryTheory.Comma.left',
        'CategoryTheory.Comma.right',
        'CategoryTheory.Comma.hom',
      ],
      arity: 11,
    ),
    // … {X} {Y}
    'CategoryTheory.CommaMorphism.mk': (
      params: 10,
      parts: [
        'CategoryTheory.CommaMorphism.left',
        'CategoryTheory.CommaMorphism.right',
      ],
      arity: 13,
    ),
    // … {L} {R} {P} {Q} {W}
    'CategoryTheory.MorphismProperty.Comma.mk': (
      params: 11,
      parts: ['CategoryTheory.MorphismProperty.Comma.toComma'],
      arity: 13,
    ),
    // … {X} {Y}
    'CategoryTheory.MorphismProperty.Comma.Hom.mk': (
      params: 13,
      parts: ['CategoryTheory.MorphismProperty.Comma.Hom.toCommaMorphism'],
      arity: 16,
    ),
    // {C} {D} [Category D] {F} {X} {Y}
    'CategoryTheory.InducedCategory.Hom.mk': (
      params: 6,
      parts: ['CategoryTheory.InducedCategory.Hom.hom'],
      arity: 7,
    ),
    // {α}
    'Opposite.op': (params: 1, parts: ['Opposite.unop'], arity: 2),
  };

  /// Whether functors, or other structures of [_comparedByParts], [x] and [y]
  /// are equal by Lean's η for structures (since 0.149.0): one unfolds to `Functor.mk obj
  /// map …`, the other to none, and `obj` and `map` are the other's own. `F ⋙
  /// 𝟭 D` is `F`, and an object over `X` along the one is one along the other.
  /// Every part of the data is compared ([_comparedByParts]): two functors may
  /// agree on objects alone. (Two written out are compared as any structure
  /// is, [_structuresMeet].) Neither mentions what is still to solve: its
  /// projection would be a guess. For [_unify].
  bool _functorsMeet(IrTerm x, IrTerm y) {
    if (_hasUnsolved(x) || _hasUnsolved(y)) return false;
    final budget = _unfoldingsLeft;
    // [t]'s constructor and its arguments, where it is one written out.
    (IrConst, List<IrTerm>)? written(IrTerm t) {
      final before = _unfoldingsLeft;
      final (head, args) = appSpine(_headUnfolded(t));
      if (head is IrConst &&
          args.length == _comparedByParts[leanNameOf?.call(head.ref)]?.arity) {
        return (head, args);
      }
      _unfoldingsLeft = before;
      return null;
    }

    final left = written(x);
    final right = written(y);
    if (left == null && right == null) {
      if (_functorsAgree(x, y)) return true;
      _unfoldingsLeft = budget;
      return false;
    }
    if (left != null && right != null) {
      _unfoldingsLeft = budget;
      return false;
    }
    final (constructor, args) = (left ?? right)!;
    final other = left == null ? x : y;
    final structure = _comparedByParts[leanNameOf!(constructor.ref)]!;
    final parts = [
      for (final name in structure.parts)
        ?siblingNamed?.call(constructor.ref, name),
    ];
    if (parts.length != structure.parts.length) return false;
    final isOutermost = !_comparesParts;
    _comparesParts = true;
    try {
      for (final (i, projection) in parts.indexed) {
        final part = mkApps(IrConst(projection), [
          ...args.take(structure.params),
          other,
        ]);
        if (_unify(args[structure.params + i], part)) continue;
        // Given back (since 0.159.0): objects over another are compared so
        // wherever two differ, which would leave what follows nothing to unfold
        // with. By the outermost comparison only, as one inside another would
        // spend it over and over.
        if (isOutermost) _unfoldingsLeft = budget;
        return false;
      }
      return true;
    } finally {
      if (isOutermost) _comparesParts = false;
    }
  }

  /// Whether [_functorsMeet] is comparing two structures part by part.
  bool _comparesParts = false;

  /// Whether the functors [x] and [y], neither of which is written out and one
  /// of which is an identity or a composition, take every object and every arrow
  /// to the same (since 0.159.0): `Prod.swap C D ⋙ Prod.swap D C` is `𝟭 (C ×
  /// D)`, of which `Iso.refl` is then an isomorphism. By Lean's η for structures
  /// too, as the laws are propositions; the importer keeps the two folded, as
  /// Mathlib states them, so neither unfolds to `Functor.mk`. For
  /// [_functorsMeet].
  bool _functorsAgree(IrTerm x, IrTerm y) {
    final lean = leanNameOf;
    if (lean == null || _comparesFunctors) return false;
    // The two categories of an identity or a composition, each with its
    // instance, and the constant itself.
    (IrConst, List<IrTerm>)? categoriesOf(IrTerm functor) {
      final (head, own) = appSpine(functor);
      if (head is! IrConst) return null;
      return switch ((lean(head.ref), own.length)) {
        // (C) [Category C]
        (_functorId, 2) => (head, [...own, ...own]),
        // {C} [Category C] {D} [Category D] {E} [Category E] (F) (G)
        (_functorComp, 8) => (
          head,
          [...own.sublist(0, 2), ...own.sublist(4, 6)],
        ),
        _ => null,
      };
    }

    final known = categoriesOf(x) ?? categoriesOf(y);
    if (known == null) return false;
    final (beside, categories) = known;
    final obj = siblingNamed?.call(beside.ref, _functorObj);
    final map = siblingNamed?.call(beside.ref, _functorMap);
    final hom = siblingNamed?.call(beside.ref, 'Quiver.Hom');
    if (obj == null || map == null || hom == null) return false;
    final source = categories.first;
    IrTerm onObjects(IrTerm functor) => IrLam(
      IrBinder('X', source),
      mkApps(IrConst(obj), [
        for (final c in categories) shiftLooseBVars(c, 1),
        shiftLooseBVars(functor, 1),
        const IrBVar(0, 'X'),
      ]),
    );
    IrTerm onArrows(IrTerm functor) => IrLam(
      IrBinder('X', source),
      IrLam(
        IrBinder('Y', shiftLooseBVars(source, 1)),
        IrLam(
          IrBinder(
            'f',
            // {V} [Quiver V] (a) (b)
            mkApps(IrConst(hom), [
              shiftLooseBVars(source, 2),
              const IrHole(),
              const IrBVar(1, 'X'),
              const IrBVar(0, 'Y'),
            ]),
          ),
          mkApps(IrConst(map), [
            for (final c in categories) shiftLooseBVars(c, 3),
            shiftLooseBVars(functor, 3),
            const IrBVar(2, 'X'),
            const IrBVar(1, 'Y'),
            const IrBVar(0, 'f'),
          ]),
        ),
      ),
    );
    _comparesFunctors = true;
    try {
      return _unify(onObjects(x), onObjects(y)) &&
          _unify(onArrows(x), onArrows(y));
    } finally {
      _comparesFunctors = false;
    }
  }

  /// Whether [_functorsAgree] is comparing two functors: `F.obj X` and `G.obj X`
  /// meet where `F` and `G` do, which would compare the two again, without end.
  bool _comparesFunctors = false;

  /// Whether [x] and [y] are one pair by Lean's η for structures (since
  /// 0.149.0): one is written out, `(a, b)`, the other is not, and `a` and `b`
  /// are its components (`(p.1, p.2)` is `p`). Neither mentions what is still
  /// to solve. For [_unify].
  bool _pairsMeet(IrTerm x, IrTerm y) {
    // A pair literal's components, or those of Lean's `Prod.mk`:
    // {α} {β} (fst) (snd).
    (IrTerm, IrTerm)? written(IrTerm t) {
      if (t case IrTuple(elements: [final first, final second])) {
        return (first, second);
      }
      final (head, args) = appSpine(t);
      return head is IrConst &&
              args.length == 4 &&
              leanNameOf?.call(head.ref) == 'Prod.mk'
          ? (args[2], args[3])
          : null;
    }

    final left = written(x);
    final right = written(y);
    if ((left == null) == (right == null)) return false;
    if (_hasUnsolved(x) || _hasUnsolved(y)) return false;
    final (first, second) = (left ?? right)!;
    final other = left == null ? x : y;
    final product = _productTypeOf(other);
    if (product == null) return false;
    IrTerm component(ConstRef projection) =>
        mkApps(IrConst(projection), [product.left, product.right, other]);
    return _unify(first, component(_fst)) && _unify(second, component(_snd));
  }

  /// Whether [x] and [y] are one arrow because of how an opposite category's
  /// identities and compositions are defined (since 0.149.0,
  /// [_underOppositeArrow]): `𝟙 (op X)` is `(𝟙 X).op`, and `(𝟙 (op X)).unop` is
  /// `𝟙 X`. Called with the two both ways round. For [_unify].
  bool _oppositeArrowsMeet(IrTerm x, IrTerm y) {
    final (head, args) = appSpine(y);
    if (head is! IrConst || args.isEmpty) return false;
    // {V} [Quiver V] {X} {Y} (f), or what it unfolds to: {α} (f)
    switch ((leanNameOf?.call(head.ref), args.length)) {
      case ('Quiver.Hom.op', 5) || ('Opposite.op', 2):
        final under = _underOppositeArrow(x);
        return under != null && _unify(under, args.last);
      case ('Quiver.Hom.unop', 5) || ('Opposite.unop', 2):
        final under = _underOppositeArrow(_headUnfolded(args.last));
        return under != null && _unify(x, under);
      default:
        return false;
    }
  }

  /// The arrow that [arrow], an identity or a composition in an opposite
  /// category, is the `op` of, else null (since 0.149.0). Mathlib's
  /// `CategoryStruct.opposite` defines `𝟙 X` as `(𝟙 (unop X)).op` and `f ≫ g`
  /// as `(g.unop ≫ f.unop).op`. Only at Mathlib's own instance ([_isCategory]).
  /// For [_oppositeArrowsMeet].
  IrTerm? _underOppositeArrow(IrTerm arrow) {
    final lean = leanNameOf;
    if (lean == null) return null;
    // {obj} [CategoryStruct obj] (X), or … {X} {Y} {Z} (f) (g)
    final (head, args) = appSpine(arrow);
    if (head is! IrConst || args.length < 3) return null;
    final name = lean(head.ref);
    final isIdentity =
        name == 'CategoryTheory.CategoryStruct.id' && args.length == 3;
    final isComposition =
        name == 'CategoryTheory.CategoryStruct.comp' && args.length == 7;
    if (!isIdentity && !isComposition) return null;
    final (opposite, own) = appSpine(whnf(args[0]));
    if (opposite is! IrConst ||
        own.length != 1 ||
        lean(opposite.ref) != _opposite ||
        !_isCategory(args[1], args[0], _oppositeCategories)) {
      return null;
    }
    final ends = [
      for (final end in args.sublist(2, isIdentity ? 3 : 5))
        ?_unopOf(opposite, own[0], end),
    ];
    if (ends.length != (isIdentity ? 1 : 3)) return null;
    if (isIdentity) return mkApps(head, [own[0], const IrHole(), ends[0]]);
    final unop = siblingNamed?.call(opposite.ref, 'Quiver.Hom.unop');
    if (unop == null) return null;
    // {V} [Quiver V] {X} {Y} (f), `X` and `Y` the opposite category's.
    IrTerm unopArrow(int from, IrTerm f) => mkApps(IrConst(unop), [
      own[0],
      const IrHole(),
      args[from],
      args[from + 1],
      f,
    ]);
    return mkApps(head, [
      own[0],
      const IrHole(),
      ...ends.reversed,
      unopArrow(3, args[6]),
      unopArrow(2, args[5]),
    ]);
  }

  /// Whether [atFin], an order between two elements of `Fin n`, is [atNat], the
  /// same one between natural numbers (since 0.149.0): `Fin`'s order is its
  /// values', by definition, so `Nat.le_add_right 1 1` proves `1 ≤ 2` in `Fin
  /// 4`. Only between numerals below `n`, which are not reduced modulo it, and
  /// elements written `⟨k, h⟩`. For [_unify].
  bool _finOrderMeets(IrTerm atFin, IrTerm atNat) {
    if (atFin is! IrBinary ||
        atNat is! IrBinary ||
        atFin.op != atNat.op ||
        !atFin.op.isOrder) {
      return false;
    }
    IrTerm? valueOf(IrTerm t) {
      final element = whnf(t);
      if (element case IrNatLit(:final value, :final type)) {
        final (head, args) = appSpine(whnf(type));
        if (head is! IrConst || args.length != 1) return null;
        if (leanNameOf?.call(head.ref) != 'Fin') return null;
        final bound = _natValue(args[0]);
        return bound != null && value < bound ? IrNatLit(value, _nat) : null;
      }
      // {n} (val) (isLt)
      final (head, args) = appSpine(element);
      return head is IrConst &&
              args.length == 3 &&
              leanNameOf?.call(head.ref) == 'Fin.mk'
          ? args[1]
          : null;
    }

    final left = valueOf(atFin.left);
    final right = left == null ? null : valueOf(atFin.right);
    // The other side is of natural numbers, not of another `Fin`.
    if (left == null || right == null) return false;
    if (_castOperandType(meta.instantiate(atNat.left)) != _nat) return false;
    return _unify(left, atNat.left) && _unify(right, atNat.right);
  }

  /// Whether [type] is `PUnit`, or `Discrete` of such. For
  /// [_onlyElementsMeet].
  bool _hasOneElement(IrTerm type) {
    final (head, args) = appSpine(whnf(type));
    if (head is! IrConst) return false;
    return switch (leanNameOf?.call(head.ref)) {
      'PUnit' => true,
      'CategoryTheory.Discrete' when args.length == 1 => _hasOneElement(
        args[0],
      ),
      _ => false,
    };
  }

  /// The categories of comma objects, by Lean name (since 0.147.0): `Comma L
  /// R`'s, and those Mathlib builds from it for the types it defines as one
  /// (`Over X` is `Comma (𝟭 T) (Functor.fromPUnit X)`), with the same arrows,
  /// identities and compositions. For [_arrowStructures] and
  /// [_commaCategoriesMeet].
  static const _commaCategories = {
    'CategoryTheory.commaCategory',
    'CategoryTheory.instCategoryOver',
    'CategoryTheory.instCategoryUnder',
    'CategoryTheory.instCategoryStructuredArrow',
    'CategoryTheory.instCategoryCostructuredArrow',
  };

  /// Mathlib's instances of `R ⧸ I` for an ideal `I`, by Lean name: each is the
  /// quotient of `R` as a module, by `rfl`. For [_quotientsMeet].
  static const _idealQuotients = {
    'Ideal.instHasQuotient',
    // For a commutative ring, a shortcut for search.
    'Ideal.instHasQuotient_1',
    'Submodule.hasQuotient',
  };

  /// The setoid whose classes are the cosets `α ⧸ s`, by the Lean name of the
  /// type of subgroups, with the instance that says so. For [_quotientsMeet].
  static const _cosets = {
    'Subgroup': (
      instance: 'QuotientGroup.instHasQuotientSubgroup',
      relation: 'QuotientGroup.leftRel',
    ),
    'AddSubgroup': (
      instance: 'QuotientAddGroup.instHasQuotientAddSubgroup',
      relation: 'QuotientAddGroup.leftRel',
    ),
  };

  /// Whether [x] is a quotient `α ⧸ s` (Lean's `HasQuotient.Quotient`) that
  /// [y] writes another way (since 0.158.0): as the `Quotient` of the relation
  /// it is defined by, for the cosets of a subgroup; or by another of an ideal's
  /// instances ([_idealQuotients]). Both are `rfl` in Mathlib. For [_unify].
  bool _quotientsMeet(IrTerm x, IrTerm y) {
    final lean = leanNameOf;
    if (lean == null) return false;
    // (A) {B} [self] (b)
    final (quotient, args) = appSpine(x);
    if (quotient is! IrConst ||
        args.length != 4 ||
        lean(quotient.ref) != 'HasQuotient.Quotient') {
      return false;
    }
    String? headOf(IrTerm t) => switch (appSpine(whnf(t)).$1) {
      IrConst(:final ref) => lean(ref),
      _ => null,
    };
    final instance = whnf(args[2]);
    final (other, own) = appSpine(y);
    if (other is! IrConst) return false;
    if (other.ref == quotient.ref && own.length == 4) {
      return _idealQuotients.contains(headOf(instance)) &&
          _idealQuotients.contains(headOf(own[2])) &&
          _unify(args[0], own[0]) &&
          _unify(args[3], own[3]);
    }
    // {α} (s: Setoid α)
    if (lean(other.ref) != 'Quotient' || own.length != 2) return false;
    final cosets = _cosets[headOf(args[1])];
    if (cosets == null ||
        instance is! IrHole && headOf(instance) != cosets.instance) {
      return false;
    }
    final relation = siblingNamed?.call(quotient.ref, cosets.relation);
    return relation != null &&
        _unify(args[0], own[0]) &&
        _unify(
          // {α} [Group α] (s)
          mkApps(IrConst(relation), [args[0], const IrHole(), args[3]]),
          own[1],
        );
  }

  /// Mathlib's instances of a tangent space, by Lean name: each is the vector
  /// space's own, as `TangentSpace I x` is that space by definition. With which
  /// argument is the instance it is of, `NormedAddCommGroup E` or `NormedSpace 𝕜
  /// E`. For [_tangentInstanceMeets].
  static const _tangentInstances = {
    'instTopologicalSpaceTangentSpace': 3,
    'instAddCommGroupTangentSpace': 3,
    'instModuleTangentSpace': 4,
  };

  /// Whether [x] is an instance of a tangent space `TangentSpace I p`, or taken
  /// from one (its `AddCommMonoid`), and [y] the same of the vector space it is
  /// (since 0.158.0): a derivative with values in `E'` has them in the tangent
  /// space of `E'`. Only where the two are of one class, and come from one
  /// instance in scope or from search: another of `E'` may differ. `rfl` in
  /// Mathlib, which defines them by `inferInstanceAs`. For [_unify].
  bool _tangentInstanceMeets(IrTerm x, IrTerm y) {
    final lean = leanNameOf;
    if (lean == null || x is! IrApp) return false;
    // What the instance [t] is taken from, in the end.
    IrTerm rootOf(IrTerm t) {
      var term = whnf(t);
      while (term is IrApp) {
        term = whnf(appSpine(term).$2.last);
      }
      return term;
    }

    var instance = x as IrTerm;
    IrTerm? source;
    while (source == null) {
      final (head, args) = appSpine(instance);
      if (head is! IrConst || args.isEmpty) return false;
      final at = _tangentInstances[lean(head.ref)];
      if (at != null && args.length > at) {
        source = args[at];
      } else {
        instance = whnf(args.last);
      }
    }
    final root = rootOf(source), other = rootOf(y);
    if (root is! IrHole && other is! IrHole && root != other) return false;
    final xType = typeOfTerm?.call(meta.instantiate(x));
    final yType = typeOfTerm?.call(meta.instantiate(y));
    return xType != null && yType != null && _unify(xType, yType);
  }

  /// Whether [x] and [y] are two different ones of [_commaCategories], at
  /// types of objects that meet (since 0.147.0): `Comma.preLeft`, a functor
  /// between comma categories, is `CostructuredArrow.pre`, one between those
  /// of costructured arrows. The type of objects tells the instance, so only
  /// the types ([typeOfTerm]: `Category(Over(X))`) are compared. For [_unify].
  bool _commaCategoriesMeet(IrTerm x, IrTerm y) {
    final (xHead, _) = appSpine(x);
    final (yHead, _) = appSpine(y);
    if (xHead is! IrConst || yHead is! IrConst || xHead.ref == yHead.ref) {
      return false;
    }
    if (!_commaCategories.contains(leanNameOf?.call(xHead.ref)) ||
        !_commaCategories.contains(leanNameOf?.call(yHead.ref))) {
      return false;
    }
    final xType = typeOfTerm?.call(meta.instantiate(x));
    final yType = typeOfTerm?.call(meta.instantiate(y));
    return xType != null && yType != null && unify(xType, yType);
  }

  /// Mathlib's structures of arrows, by Lean name (since 0.144.0): the type
  /// of objects each is between, and the `Category` instances that take it
  /// for `⟶`. Each takes the arguments of its type of objects, then the two
  /// ends: `NatTrans {C} {D} F G` at `Functor C D`. For [_arrowAs].
  static const _arrowStructures = {
    'CategoryTheory.NatTrans': (
      objects: 'CategoryTheory.Functor',
      categories: {
        'CategoryTheory.Functor.category',
        // Presheaves on a space, which are functors (since 0.154.0).
        'TopCat.instCategoryPresheaf',
      },
    ),
    'CategoryTheory.Limits.ConeMorphism': (
      objects: 'CategoryTheory.Limits.Cone',
      categories: {'CategoryTheory.Limits.Cone.category'},
    ),
    'CategoryTheory.Limits.CoconeMorphism': (
      objects: 'CategoryTheory.Limits.Cocone',
      categories: {'CategoryTheory.Limits.Cocone.category'},
    ),
    // Since 0.147.0 also between objects over or under one, and (co)structured
    // arrows.
    'CategoryTheory.CommaMorphism': (
      objects: 'CategoryTheory.Comma',
      categories: _commaCategories,
    ),
    // The two arrows of the shape an equalizer is a limit of (since
    // 0.145.0): an inductive type, of no arguments but its ends.
    'CategoryTheory.Limits.WalkingParallelPairHom': (
      objects: 'CategoryTheory.Limits.WalkingParallelPair',
      categories: {'CategoryTheory.Limits.walkingParallelPairHomCategory'},
    ),
  };

  /// The structure of arrows Lean names [name]: one of [_arrowStructures], or
  /// (since 0.148.0) one Mathlib names after its objects. `GrpCat.Hom X Y` is
  /// `X ⟶ Y` in `GrpCat.instCategory`, and so are those of monoids, rings,
  /// modules, topological spaces, complexes and monoid objects. Since 0.150.0
  /// also one named as `Bicone`'s `BiconeMorphism`. Null for any other type.
  /// For [_arrowAs] and [hasEndsFromExpectedType].
  static ({String objects, Set<String> categories})? _arrowStructureNamed(
    String? name,
  ) {
    if (name == null) return null;
    if (_arrowStructures[name] case final known?) return known;
    // `Quiver.Hom` is `⟶` itself.
    if (name == 'Quiver.Hom') return null;
    final suffix = const [
      '.Hom',
      'Morphism',
    ].where((s) => name.endsWith(s)).firstOrNull;
    if (suffix == null) return null;
    final objects = name.substring(0, name.length - suffix.length);
    return (
      objects: objects,
      categories: {
        '$objects.instCategory',
        '$objects.category',
        // Of the shape of a limit (since 0.150.0): `WalkingMultispan.Hom`.
        '$objects.instSmallCategory',
        // The structure a category extends, where Mathlib gives it first
        // (since 0.158.0): `Endofunctor.Algebra.instCategoryStruct`.
        '$objects.instCategoryStruct',
        '$objects.categoryStruct',
        '$objects.struct',
        '$objects.instQuiver',
        ?_arrowCategoriesNamedOtherwise[name],
      },
    );
  }

  /// The `Category` instances of arrows named after their objects that are not
  /// (since 0.158.0), by the arrows' Lean name. As Lean lists the instances
  /// whose `⟶` unfolds to each (Mathlib v4.36.0). For [_arrowStructureNamed].
  static const _arrowCategoriesNamedOtherwise = {
    'AlgebraicGeometry.PresheafedSpace.Hom':
        'AlgebraicGeometry.PresheafedSpace.categoryOfPresheafedSpaces',
    'CategoryTheory.Arrow.Hom': 'CategoryTheory.instCategoryArrow',
    'CategoryTheory.Comonad.Coalgebra.Hom':
        'CategoryTheory.Comonad.Coalgebra.eilenbergMoore',
    'CategoryTheory.CostructuredArrow.Hom':
        'CategoryTheory.instCategoryCostructuredArrow',
    'CategoryTheory.DifferentialObject.Hom':
        'CategoryTheory.DifferentialObject.categoryOfDifferentialObjects',
    'CategoryTheory.Monad.Algebra.Hom':
        'CategoryTheory.Monad.Algebra.eilenbergMoore',
    'CategoryTheory.Over.Hom': 'CategoryTheory.instCategoryOver',
    'CategoryTheory.Pretriangulated.TriangleMorphism':
        'CategoryTheory.Pretriangulated.triangleCategory',
    'CategoryTheory.SimplicialObject.Split.Hom':
        'CategoryTheory.SimplicialObject.instCategorySplit',
    'CategoryTheory.StructuredArrow.Hom':
        'CategoryTheory.instCategoryStructuredArrow',
    'CategoryTheory.Under.Hom': 'CategoryTheory.instCategoryUnder',
    'ModuleCat.Hom': 'ModuleCat.moduleCategory',
    'SemimoduleCat.Hom': 'SemimoduleCat.moduleCategory',
  };

  /// `X ⟶ Y`, given as the arguments [args] of its `Quiver.Hom` ([hom]), as the
  /// type of [structure] that its category defines it to be of what `X` and `Y`
  /// are made of (since 0.158.0), else null:
  ///
  /// - in a sum of categories, `inl X ⟶ inl Y` is `ULift (X ⟶ Y)`, and so are
  ///   those of two `inr`; in a join of two, the same of `left` and `right`;
  /// - between quivers as objects, `V ⟶ W` is `Prefunctor V.α W.α`, and between
  ///   reflexive ones `ReflPrefunctor V.α W.α`;
  /// - in the free category on a quiver, `a ⟶ b` is `Quiver.Path a b`;
  /// - in the fundamental groupoid, `x ⟶ y` is a class of paths from `x.as` to
  ///   `y.as`;
  /// - between two hypercovers, an arrow of the families they are.
  ///
  /// Each is `rfl` in Mathlib, and only at its own instance. For [_arrowAs].
  IrTerm? _arrowOfParts(IrConst hom, List<IrTerm> args, IrConst structure) {
    final lean = leanNameOf!;
    final name = lean(structure.ref);
    final [objects, instance, x, y] = args;
    final (type, own) = appSpine(whnf(objects));
    final of = type is IrConst ? lean(type.ref) : null;
    bool isAt(Set<String> instances) =>
        _isCategory(instance, objects, instances);
    // [part] of each end, a projection given [parameters] first.
    List<IrTerm>? parts(String part, List<IrTerm> parameters) =>
        switch (siblingNamed?.call(structure.ref, part)) {
          final ref? => [
            for (final end in [x, y])
              mkApps(IrConst(ref), [...parameters, end]),
          ],
          null => null,
        };

    switch (name) {
      case 'ULift':
        // {α} {β} (a), and {C} [Category C] {D} [Category D] (a)
        final (Set<String>, Map<String, int>)? read = switch (of) {
          'Sum' when own.length == 2 => (
            const {'CategoryTheory.sum'},
            const {'Sum.inl': 0, 'Sum.inr': 1},
          ),
          'CategoryTheory.Join' when own.length == 4 => (
            const {'CategoryTheory.Join.instCategory'},
            const {
              'CategoryTheory.Join.left': 0,
              'CategoryTheory.Join.right': 2,
            },
          ),
          _ => null,
        };
        if (read == null) return null;
        final (instances, sides) = read;
        final (xSide, xOwn) = appSpine(whnf(x));
        final (ySide, yOwn) = appSpine(whnf(y));
        if (xSide is! IrConst || ySide is! IrConst) return null;
        final side = sides[lean(xSide.ref)];
        if (side == null || xSide.ref != ySide.ref || !isAt(instances)) {
          return null;
        }
        return IrApp(
          structure,
          mkApps(hom, [own[side], const IrHole(), xOwn.last, yOwn.last]),
        );
      case 'Prefunctor' || 'CategoryTheory.ReflPrefunctor':
        final quivers = name == 'Prefunctor'
            ? 'CategoryTheory.Quiv'
            : 'CategoryTheory.ReflQuiv';
        if (of != quivers || !isAt({'$quivers.category'})) return null;
        // `Quiv` is `Bundled Quiver`.
        final bundled = _argumentsOfType(objects, 'CategoryTheory.Bundled');
        final types = bundled == null
            ? null
            : parts('CategoryTheory.Bundled.α', bundled);
        if (types == null) return null;
        // (V) [Quiver V] (W) [Quiver W]
        return mkApps(structure, [
          for (final type in types) ...[type, const IrHole()],
        ]);
      case 'Quiver.Path':
        // {V} [Quiver V] (a) (b)
        return of == 'CategoryTheory.Paths' &&
                isAt(const {'CategoryTheory.Paths.categoryPaths'})
            ? mkApps(structure, [own[0], const IrHole(), x, y])
            : null;
      case 'Path.Homotopic.Quotient':
        // {X} [TopologicalSpace X] (x₀) (x₁)
        if (of != 'FundamentalGroupoid' ||
            !isAt(const {'FundamentalGroupoid.instGroupoid'})) {
          return null;
        }
        final points = parts('FundamentalGroupoid.as', own);
        return points == null
            ? null
            : mkApps(structure, [own[0], const IrHole(), ...points]);
      case 'CategoryTheory.PreZeroHypercover.Hom' ||
              'CategoryTheory.PreOneHypercover.Hom'
          when own.length == 4:
        final (covers, family) = name == 'CategoryTheory.PreZeroHypercover.Hom'
            ? ('CategoryTheory.Precoverage.ZeroHypercover', 'Zero')
            : ('CategoryTheory.GrothendieckTopology.OneHypercover', 'One');
        if (of != covers || !isAt({'$covers.instCategory'})) return null;
        final families = parts('$covers.toPre${family}Hypercover', own);
        // {C} [Category C] (J) (S), then {C} [Category C] {S} (E) (F)
        return families == null
            ? null
            : mkApps(structure, [own[0], own[1], own[3], ...families]);
      default:
        return null;
    }
  }

  /// The discrete category on a type, and its arrows, by Lean name. For
  /// [_arrowAs].
  static const _discrete = 'CategoryTheory.Discrete';
  static const _discreteHom = 'CategoryTheory.Discrete.Hom';

  /// [arrow], when it is `X ⟶ Y` (Lean's `Quiver.Hom`), as the type its
  /// category defines it to be, where [other], the type it is compared with,
  /// is one of that form; else null (since 0.144.0). Lean's elaborator meets
  /// the two by unfolding the category's instance (`(α : F ⟶ G)` given where
  /// `NatTrans.app` takes a `NatTrans F G`), which this checker does not
  /// see through. So it reads:
  ///
  /// - one of [_arrowStructures] between its objects: `F ⟶ G` as
  ///   `NatTrans F G`;
  /// - `p ⟶ q` in a product category as `(p.1 ⟶ q.1) × (p.2 ⟶ q.2)`
  ///   ([productArrow]);
  /// - `X ⟶ Y` in an opposite category as `(unop Y ⟶ unop X)ᵒᵖ`
  ///   ([_oppositeArrow]);
  /// - `X ⟶ Y` in a category induced from another as `InducedCategory.Hom X
  ///   Y` ([_inducedArrow]);
  /// - `X ⟶ Y` in `Cᴹᵒᵖ` as `(unmop X ⟶ unmop Y)ᴹᵒᵖ`
  ///   ([_monoidalOppositeArrow]);
  /// - `F ⟶ G` between arrows of `Cat` as `Cat.Hom₂ F G`
  ///   ([_categoryTransformationArrow]);
  /// - `X ⟶ Y` between families of objects as a family of arrows
  ///   ([_familyArrow]);
  /// - `X ⟶ Y` as a type of what the two are made of, in a sum of categories,
  ///   between quivers and the like ([_arrowOfParts]).
  ///
  /// Only at Mathlib's own instance ([_isCategory]): under a local
  /// `[Category (C ⥤ D)]` the arrow is another type. For [_unify].
  IrTerm? _arrowAs(IrTerm arrow, IrTerm other) {
    final lean = leanNameOf;
    if (lean == null) return null;
    // {V} [Quiver V] (X) (Y)
    final (hom, args) = appSpine(arrow);
    if (hom is! IrConst || args.length != 4 || lean(hom.ref) != 'Quiver.Hom') {
      return null;
    }
    if (other case IrBinary(op: IrBinaryOp.prod)) return productArrow(arrow);
    if (other is IrPi) return _familyArrow(arrow);
    final (structure, _) = appSpine(other);
    if (structure is! IrConst) return null;
    if (lean(structure.ref) == _opposite) return _oppositeArrow(arrow);
    // `X ⟶ Y` in `Discrete α` is `Discrete.Hom X.as Y.as`, between the values
    // the two objects wrap (since 0.150.0).
    if (lean(structure.ref) == _discreteHom) {
      final (discrete, own) = appSpine(whnf(args[0]));
      final value = siblingNamed?.call(structure.ref, '$_discrete.as');
      if (discrete is! IrConst ||
          own.length != 1 ||
          lean(discrete.ref) != _discrete ||
          value == null ||
          !_isCategory(args[1], args[0], const {
            'CategoryTheory.discreteCategory',
          })) {
        return null;
      }
      IrTerm wrapped(IrTerm x) => mkApps(IrConst(value), [own[0], x]);
      return mkApps(structure, [own[0], wrapped(args[2]), wrapped(args[3])]);
    }
    if (lean(structure.ref) == _monoidalOpposite) {
      return _monoidalOppositeArrow(hom, args, structure);
    }
    if (lean(structure.ref) == _inducedHom) {
      return _inducedArrow(structure, args);
    }
    if (lean(structure.ref) == _categoryTransformation) {
      return _categoryTransformationArrow(structure, args);
    }
    if (_arrowOfParts(hom, args, structure) case final read?) return read;
    final known = _arrowStructureNamed(lean(structure.ref));
    if (known == null) return null;
    if (!_isCategory(args[1], args[0], known.categories)) return null;
    // `Over X` is `Comma (𝟭 T) (Functor.fromPUnit X)` once unfolded (since
    // 0.147.0). What that spends is given back where it is another type.
    final budget = _unfoldingsLeft;
    var objects = whnf(args[0]);
    while (true) {
      final (head, own) = appSpine(objects);
      if (head is IrConst && lean(head.ref) == known.objects) {
        return mkApps(structure, [...own, args[2], args[3]]);
      }
      if ((_unfoldingsLeft ?? 0) == 0 || _unfoldableHead(objects) == null) {
        _unfoldingsLeft = budget;
        return null;
      }
      _unfoldingsLeft = _unfoldingsLeft! - 1;
      objects = whnf(_unfold(objects));
    }
  }

  /// Whether [type] is one of category theory's structures whose parameters
  /// its fields mention only through `obj` or `⟶` (since 0.144.0): an arrow
  /// of [_arrowStructures] (`NatTrans F G`), an isomorphism, a cone or a
  /// functor. The elaborator solves a call of such a type from the expected
  /// type first: it gives those parameters, where a field (`(X: C) → ?F.obj X
  /// ⟶ ?G.obj X`) leaves many.
  ///
  /// Since 0.147.0 also `X ⟶ Y` between objects of a named type (`Over S`,
  /// `Mon C`): `Over.homMk`'s `f: ?X.left ⟶ ?Y.left` leaves `?X`, where the
  /// expected `X ⟶ Y` gives it. In a category that is a variable an object has
  /// no parts, and the arguments' types tell the ends.
  bool hasEndsFromExpectedType(IrTerm type) {
    final (head, args) = appSpine(type);
    if (head is! IrConst) return false;
    final name = leanNameOf?.call(head.ref);
    if (name == 'Quiver.Hom' && args.length == 4) {
      return appSpine(whnf(args[0])).$1 is IrConst;
    }
    return _arrowStructureNamed(name) != null ||
        name == 'CategoryTheory.Functor' ||
        name == 'CategoryTheory.Iso' ||
        name == 'CategoryTheory.Limits.Cone' ||
        name == 'CategoryTheory.Limits.Cocone';
  }

  /// Lean's name of `Cᴹᵒᵖ`, a monoidal category with its products the other way
  /// round. For [_arrowAs] and [_tensorReduct].
  static const _monoidalOpposite = 'CategoryTheory.MonoidalOpposite';

  /// `X ⟶ Y` in `Cᴹᵒᵖ`, given as the arguments [args] of its `Quiver.Hom`
  /// [hom], as Mathlib defines it (since 0.151.0): `(unmop X ⟶ unmop Y)ᴹᵒᵖ`,
  /// [wrapper] of the arrow between the objects of `C`. Null in any other
  /// category. For [_arrowAs].
  IrTerm? _monoidalOppositeArrow(
    IrConst hom,
    List<IrTerm> args,
    IrConst wrapper,
  ) {
    final (type, own) = appSpine(whnf(args[0]));
    final unmop = siblingNamed?.call(wrapper.ref, '$_monoidalOpposite.unmop');
    if (type is! IrConst ||
        type.ref != wrapper.ref ||
        own.length != 1 ||
        unmop == null ||
        !_isCategory(args[1], args[0], const {
          '$_monoidalOpposite.monoidalOppositeCategory',
        })) {
      return null;
    }
    return IrApp(
      wrapper,
      mkApps(hom, [
        own[0],
        const IrHole(),
        for (final end in args.sublist(2))
          mkApps(IrConst(unmop), [own[0], end]),
      ]),
    );
  }

  /// Lean's name of the arrows between two arrows of `Cat`, the category of
  /// categories. For [_arrowAs].
  static const _categoryTransformation = 'CategoryTheory.Cat.Hom₂';

  /// `F ⟶ G` between two arrows `C ⟶ D` of `Cat`, given as the arguments [args]
  /// of its `Quiver.Hom`, as the structure Mathlib defines it to be (since
  /// 0.154.0): `Cat.Hom₂ F G`, [structure] at `C`, `D` and the two. The type of
  /// its ends is itself an arrow's, so it is not one of [_arrowStructures].
  /// Null at any other type or category. For [_arrowAs].
  IrTerm? _categoryTransformationArrow(IrConst structure, List<IrTerm> args) {
    final (hom, own) = appSpine(whnf(args[0]));
    // {V} [Quiver V] (C) (D), or `Cat.Hom C D` itself.
    final isArrow = switch (hom) {
      IrConst(:final ref) => switch (leanNameOf?.call(ref)) {
        'Quiver.Hom' => own.length == 4,
        'CategoryTheory.Cat.Hom' => own.length == 2,
        _ => false,
      },
      _ => false,
    };
    if (!isArrow ||
        !_isCategory(args[1], args[0], const {
          'CategoryTheory.Cat.Hom.instCategory',
          'CategoryTheory.Cat.Hom.instQuiver',
        })) {
      return null;
    }
    return mkApps(structure, [
      ...own.sublist(own.length - 2),
      args[2],
      args[3],
    ]);
  }

  /// Lean's names of the arrows of an induced category, and of the type
  /// `InducedCategory D F` of its objects. For [_arrowAs] and [_inducedArrow].
  static const _inducedHom = 'CategoryTheory.InducedCategory.Hom';
  static const _inducedCategory = 'CategoryTheory.InducedCategory';

  /// Mathlib's categories induced from another by a projection of their
  /// objects (since 0.151.0), by the Lean name of the type of objects: the
  /// `Category` instances, and the projection, which takes the type's own
  /// arguments first. `Grp C`'s arrows are those of `Mon C` between
  /// `X.toMon` and `Y.toMon`. As Lean lists the instances that unfold to
  /// `InducedCategory.instCategory` (Mathlib v4.36.0). For [_inducedArrow].
  static const _inducedCategories = {
    'AlexDisc': (
      categories: {'AlexDisc.category'},
      projection: 'AlexDisc.toTopCat',
    ),
    'AlgebraicGeometry.SheafedSpace': (
      categories: {'AlgebraicGeometry.SheafedSpace.instCategory'},
      projection: 'AlgebraicGeometry.SheafedSpace.toPresheafedSpace',
    ),
    'CategoryTheory.AddGrp': (
      categories: {'CategoryTheory.AddGrp.instCategory'},
      projection: 'CategoryTheory.AddGrp.toAddMon',
    ),
    'CategoryTheory.CommComon': (
      categories: {'CategoryTheory.CommComon.instCategory'},
      projection: 'CategoryTheory.CommComon.toComon',
    ),
    'CategoryTheory.CommGrp': (
      categories: {'CategoryTheory.CommGrp.instCategory'},
      projection: 'CategoryTheory.CommGrp.toGrp',
    ),
    'CategoryTheory.CommMon': (
      categories: {'CategoryTheory.CommMon.instCategory'},
      projection: 'CategoryTheory.CommMon.toMon',
    ),
    'CategoryTheory.Grp': (
      categories: {'CategoryTheory.Grp.instCategory'},
      projection: 'CategoryTheory.Grp.toMon',
    ),
    'CategoryTheory.Hopf': (
      categories: {'CategoryTheory.Hopf.instCategory'},
      projection: 'CategoryTheory.Hopf.toBimon',
    ),
    'CategoryTheory.LaxBraidedFunctor': (
      categories: {'CategoryTheory.LaxBraidedFunctor.instCategory'},
      projection: 'CategoryTheory.LaxBraidedFunctor.toLaxMonoidalFunctor',
    ),
    // And the types defined as one: affine schemes, subterminal objects.
    'CategoryTheory.ObjectProperty.FullSubcategory': (
      categories: {
        'CategoryTheory.ObjectProperty.FullSubcategory.category',
        'AlgebraicGeometry.instCategoryAffineScheme',
        'CategoryTheory.MorphismProperty.instCategoryFunctorsInverting',
        'CategoryTheory.instCategorySubterminals',
        'instCategoryDiscreteContAction',
        'TopCat.Presheaf.SheafCondition.instCategoryOpensLeCover',
        'localCohomology.instCategorySelfLERadical',
      },
      projection: 'CategoryTheory.ObjectProperty.FullSubcategory.obj',
    ),
    'CompHausLike': (
      categories: {'CompHausLike.category'},
      projection: 'CompHausLike.toTop',
    ),
    'CompactlyGenerated': (
      categories: {'CompactlyGenerated.instCategory'},
      projection: 'CompactlyGenerated.toTop',
    ),
    'FinTopCat': (
      categories: {'FinTopCat.instCategory'},
      projection: 'FinTopCat.toTop',
    ),
    'FiniteAddGrp': (
      categories: {'FiniteAddGrp.instCategory'},
      projection: 'FiniteAddGrp.toAddGrp',
    ),
    'FiniteGrp': (
      categories: {'FiniteGrp.instCategory'},
      projection: 'FiniteGrp.toGrp',
    ),
    'LightDiagram': (
      categories: {'LightDiagram.instCategory'},
      projection: 'LightDiagram.toProfinite',
    ),
    'Sequential': (
      categories: {'Sequential.instCategory'},
      projection: 'Sequential.toTop',
    ),
  };

  /// `X ⟶ Y`, given as the arguments [args] of its `Quiver.Hom`, as
  /// [structure] (Lean's `InducedCategory.Hom {C} {D} [Category D] {F} X Y`)
  /// between its ends, where its category is one induced by a function `F`
  /// (since 0.151.0): `InducedCategory D F`'s own, or one of
  /// [_inducedCategories], whose `F` is the extern of its projection
  /// ([siblingNamed]) and `D` what that gives ([typeOfTerm]). Null for any
  /// other category. For [_arrowAs].
  IrTerm? _inducedArrow(IrConst structure, List<IrTerm> args) {
    // What unfolding the type of objects spends is given back where it is
    // another type.
    final budget = _unfoldingsLeft;
    var objects = whnf(args[0]);
    IrTerm hom(IrTerm base, IrTerm function) => mkApps(structure, [
      objects,
      base,
      const IrHole(),
      function,
      args[2],
      args[3],
    ]);

    while (true) {
      final (head, own) = appSpine(objects);
      final name = head is IrConst ? leanNameOf?.call(head.ref) : null;
      if (name == _inducedCategory && own.length == 3) {
        const instances = {'$_inducedCategory.instCategory'};
        if (!_isCategory(args[1], args[0], instances)) return null;
        // {C} (D) (F): objects of `C`, on which `F` is.
        objects = own[0];
        return hom(own[1], own[2]);
      }
      if (_inducedCategories[name] case final known?) {
        final projection = siblingNamed?.call(structure.ref, known.projection);
        if (projection == null ||
            !_isCategory(args[1], args[0], known.categories)) {
          return null;
        }
        final function = mkApps(IrConst(projection), own);
        final type = typeOfTerm?.call(meta.instantiate(function));
        if (type is! IrPi || hasLooseBVars(type.body)) return null;
        return hom(type.body, function);
      }
      if ((_unfoldingsLeft ?? 0) == 0 || _unfoldableHead(objects) == null) {
        _unfoldingsLeft = budget;
        return null;
      }
      _unfoldingsLeft = _unfoldingsLeft! - 1;
      objects = whnf(_unfold(objects));
    }
  }

  /// Lean's name of the type of `op X`. For [_arrowAs] and
  /// [_oppositeArrow].
  static const _opposite = 'Opposite';

  /// The arrow [arrow] of an opposite category, `X ⟶ Y`, as Mathlib's
  /// `Quiver.opposite` defines it: `(unop Y ⟶ unop X)ᵒᵖ`, `Opposite` of the
  /// arrow the other way (since 0.144.0); null at any other instance. An end
  /// `op A` is read as `A`; of any other the `unop` is written, by the extern
  /// beside `Opposite` ([siblingNamed]). For [_arrowAs], which checked that
  /// [arrow] is a `Quiver.Hom`.
  IrTerm? _oppositeArrow(IrTerm arrow) {
    // {V} [Quiver V] (X) (Y)
    final (hom, args) = appSpine(arrow);
    final (opposite, own) = appSpine(whnf(args[0]));
    if (opposite is! IrConst ||
        own.length != 1 ||
        leanNameOf?.call(opposite.ref) != _opposite ||
        !_isCategory(args[1], args[0], _oppositeCategories)) {
      return null;
    }
    final from = _unopOf(opposite, own[0], args[3]);
    final to = _unopOf(opposite, own[0], args[2]);
    if (from == null || to == null) return null;
    return IrApp(
      opposite,
      mkApps(hom, [own[0], const IrHole(), from, to]),
      span: arrow.span,
    );
  }

  /// The instances of the arrows of an opposite category, by Lean name. For
  /// [_oppositeArrow] and [_underOppositeArrow].
  static const _oppositeCategories = {
    'Quiver.opposite',
    'CategoryTheory.CategoryStruct.opposite',
    'CategoryTheory.Category.opposite',
  };

  /// `unop` of [end], an object of [opposite] (Lean's `Opposite`) over
  /// [objects]: `A` for `op A`, else the projection applied, the extern beside
  /// `Opposite` ([siblingNamed]), or null where there is none. For
  /// [_oppositeArrow] and [_underOppositeArrow].
  IrTerm? _unopOf(IrConst opposite, IrTerm objects, IrTerm end) {
    final (head, args) = appSpine(whnf(end));
    if (head is IrConst &&
        args.length == 2 &&
        leanNameOf?.call(head.ref) == 'Opposite.op') {
      return args[1];
    }
    final projection = siblingNamed?.call(opposite.ref, 'Opposite.unop');
    return projection == null
        ? null
        : mkApps(IrConst(projection), [objects, end]);
  }

  /// [arrow] as `(p.1 ⟶ q.1) × (p.2 ⟶ q.2)` when it is `p ⟶ q` in Mathlib's
  /// product of two categories (`CategoryTheory.prod`), else null (since
  /// 0.144.0). For [_arrowAs], and the elaborator's `f.1` of such an `f`.
  IrBinary? productArrow(IrTerm arrow) {
    // {V} [Quiver V] (X) (Y)
    final (hom, args) = appSpine(whnf(arrow));
    if (hom is! IrConst ||
        args.length != 4 ||
        leanNameOf?.call(hom.ref) != 'Quiver.Hom') {
      return null;
    }
    final objects = whnf(args[0]);
    if (objects is! IrBinary ||
        objects.op != IrBinaryOp.prod ||
        !_isCategory(args[1], objects, const {
          'CategoryTheory.prod',
          "CategoryTheory.prod'",
        })) {
      return null;
    }
    // The components' own categories are the instance's arguments, which
    // search finds again: `_`.
    IrTerm component(IrTerm type, ConstRef projection) => mkApps(hom, [
      type,
      const IrHole(),
      for (final end in args.sublist(2))
        mkApps(IrConst(projection), [objects.left, objects.right, end]),
    ]);
    return IrBinary(
      IrBinaryOp.prod,
      component(objects.left, _fst),
      component(objects.right, _snd),
      span: arrow.span,
    );
  }

  /// [arrow] as `(i: I) → X i ⟶ Y i` when it is `X ⟶ Y` between families of
  /// objects, of Mathlib's `CategoryTheory.pi`, or between graded objects, which
  /// are such families; else null (since 0.157.0). For [_arrowAs], and
  /// [whnfUnfolded] where such an arrow is applied to an index.
  IrPi? _familyArrow(IrTerm arrow) {
    final lean = leanNameOf;
    // {V} [Quiver V] (X) (Y)
    final (hom, args) = appSpine(whnf(arrow));
    if (lean == null ||
        hom is! IrConst ||
        args.length != 4 ||
        lean(hom.ref) != 'Quiver.Hom') {
      return null;
    }
    final objects = whnf(args[0]);
    final (type, own) = appSpine(objects);
    const graded = 'CategoryTheory.GradedObject';
    final isGraded =
        type is IrConst && own.length == 2 && lean(type.ref) == graded;
    // The index, and the type of the object there, under its binder.
    final (IrBinder, IrTerm)? family = switch (objects) {
      IrPi(:final binder, :final body) => (binder, body),
      // (β) (C)
      _ when isGraded => (IrBinder('i', own[0]), shiftLooseBVars(own[1], 1)),
      _ => null,
    };
    if (family == null ||
        !_isCategory(args[1], objects, const {
          '$graded.categoryOfGradedObjects',
          'CategoryTheory.pi',
          "CategoryTheory.pi'",
        })) {
      return null;
    }
    final (index, object) = family;
    return IrPi(
      IrBinder(index.name, index.type),
      mkApps(hom, [
        object,
        // The component's own category, which search finds again.
        const IrHole(),
        for (final end in args.sublist(2))
          whnf(IrApp.indexed(shiftLooseBVars(end, 1), IrBVar(0, index.name))),
      ]),
      span: arrow.span,
    );
  }

  /// Whether [instance], an arrow's `Quiver` instance at the type [objects],
  /// is that of one of Mathlib's categories [names]: written out, through
  /// `CategoryStruct.toQuiver` and `Category.toCategoryStruct`, or left to
  /// search (`_`, at any depth) where no local instance may provide it
  /// ([categoryCompetes]). For [_arrowAs].
  bool _isCategory(IrTerm instance, IrTerm objects, Set<String> names) {
    var term = whnf(instance);
    while (true) {
      if (term is IrHole) return !(categoryCompetes?.call(objects) ?? false);
      final (head, args) = appSpine(term);
      if (head is! IrConst) return false;
      switch (leanNameOf?.call(head.ref)) {
        // {C} [self]
        case 'CategoryTheory.CategoryStruct.toQuiver' ||
                'CategoryTheory.Category.toCategoryStruct' ||
                'CategoryTheory.Groupoid.toCategory'
            when args.length == 2:
          term = whnf(args[1]);
        case final name:
          return names.contains(name);
      }
    }
  }

  /// The prelude's pair projections (`p.1`, `p.2`: Lean's `Prod.fst`,
  /// `Prod.snd`), which no extern declares. For [_pairProjectionReduct].
  static const _fst = ConstRef.std('fst');
  static const _snd = ConstRef.std('snd');

  /// [t]'s component when [t] is `fst(α, β, p)` or `snd(α, β, p)` (the
  /// prelude's, [_fst], [_snd]) at a pair `p`: a pair literal `(a, b)`, or
  /// Lean's `Prod.mk` applied to its four arguments (an imported extern's,
  /// told by Lean name, [leanNameOf]). `p` is read through
  /// [_whnfCoercions], so `(⇑(Equiv.sigmaEquivProd α β) a).1` is `a.1`
  /// (`Equiv.sigmaAssocProd_apply_fst`). Any further arguments are applied
  /// to the component. Null otherwise (since 0.100.0). Lean's `Prod.fst` is
  /// a structure projection, which reduces at its constructor. For
  /// [_projectionReduct].
  IrTerm? _pairProjectionReduct(IrTerm t) {
    final (head, args) = appSpine(t);
    if (head is! IrConst || (head.ref != _fst && head.ref != _snd)) {
      return null;
    }
    // {α} {β} (p: α × β)
    if (args.length < 3) return null;
    final first = head.ref == _fst;
    IrTerm? componentOf(IrTerm pair) {
      if (pair case IrTuple(:final elements) when elements.length == 2) {
        return elements[first ? 0 : 1];
      }
      // {α} {β} (fst) (snd)
      final (mk, fields) = appSpine(pair);
      return mk is IrConst &&
              fields.length == 4 &&
              leanNameOf?.call(mk.ref) == 'Prod.mk'
          ? fields[first ? 2 : 3]
          : null;
    }

    var component = componentOf(_whnfCoercions(args[2]));
    if (component == null) {
      // A pair once unfolded (since 0.150.0): `(F.prod G).obj X`, whose
      // components are `F.obj X.1` and `G.obj X.2`. What that spends is given
      // back where it is none.
      final budget = _unfoldingsLeft;
      component = componentOf(_headUnfolded(args[2]));
      if (component == null) _unfoldingsLeft = budget;
    }
    if (component == null) return null;
    return mkApps(component, args.sublist(3));
  }

  /// [t] (headed by a transparent extern or an unfoldable definition, as
  /// [_unfoldableHead] found it) with its head replaced by the
  /// unfolding, at flexible levels as a constant's type is at a use
  /// ([flexibleLevels]); [whnf] then β-reduces it. For [_unfoldAndRetry].
  ///
  /// Should a sort of the unfolding reach a solved metavariable, and so a
  /// stored term, the elaborator rejects the declaration (no stored term
  /// may have a flexible level): a refusal, never a wrong acceptance. No
  /// importer unfolding has had a sort where that happens.
  IrTerm _unfold(IrTerm t) {
    final (head, args) = appSpine(t);
    final unfolding = _unfoldingOf((head as IrConst).ref);
    // A projection at its constructor (since 0.85.0): the field itself
    // (its terms are the statement's, at its own levels), before any
    // unfolding, which may be applied short ([_unfoldableHead]). The one
    // [_unfoldableHead] found for this term when there is one (since
    // 0.100.0, [_projectionReductResolved]).
    final resolved = _projectionReductResolved;
    final reduct = resolved != null && identical(resolved.term, t)
        ? resolved.reduct
        : _projectionReduct(t);
    if (reduct != null) return reduct;
    // Nothing to unfold after all: the term as it is (the caller has spent
    // an unfolding on it, so a retry still ends).
    if (unfolding == null) return t;
    // A recursive unfolding (since 0.88.0): its match reduced, the arm
    // [_unfoldableHead] found.
    if (_isRecursiveUnfolding(head.ref, unfolding)) {
      final found = _recursiveReductResolved;
      if (found != null && identical(found.term, t)) return found.reduct;
      return _recursiveReduct(head, unfolding, args)!;
    }
    var unfolded = _atLevelsOf(head, unfolding);
    for (final a in args) {
      unfolded = IrApp.indexed(unfolded, a, span: t.span);
    }
    return unfolded;
  }

  /// [x] and [y], which did not unify as they are, unified after unfolding
  /// a transparent extern at the head of one of them: both when they have
  /// the same head (their arguments did not unify), else [x]'s if it has
  /// one, else [y]'s — a later attempt unfolds the other if still needed.
  /// False when neither has one, or [unify]'s budget is spent. For
  /// [_unify].
  bool _unfoldAndRetry(IrTerm x, IrTerm y) {
    final left = _unfoldingsLeft;
    if (left == null || left <= 0) return false;
    final hx = _unfoldableHead(x);
    final hy = _unfoldableHead(y);
    if (hx == null && hy == null) return false;
    _unfoldingsLeft = left - 1;
    if (hx != null && hx == hy) return _unify(_unfold(x), _unfold(y));
    return hx != null ? _unify(_unfold(x), y) : _unify(x, _unfold(y));
  }

  /// The value of [t] when it is closed natural-number arithmetic: a
  /// numeral at ℕ, or a sum or product of such, or (since 0.107.0) Lean's
  /// `Nat.succ` of such ([_succArgument]); null otherwise. For [unify] and
  /// [_offset].
  BigInt? _natValue(IrTerm t) {
    final x = whnf(t);
    if (_succArgument(x) case final n?) {
      final v = _natValue(n);
      return v == null ? null : v + BigInt.one;
    }
    switch (x) {
      case IrNatLit(:final value, :final type) when _isNat(type):
        return value;
      case IrBinary(op: IrBinaryOp.add, :final left, :final right):
        final a = _natValue(left);
        final b = a == null ? null : _natValue(right);
        return b == null ? null : a! + b;
      // ℕ's subtraction stops at 0 (since 0.147.0): `ListVector(α, 1 - 1)`.
      case IrBinary(op: IrBinaryOp.sub, :final left, :final right):
        final a = _natValue(left);
        final b = a == null ? null : _natValue(right);
        if (b == null) return null;
        return a! < b ? BigInt.zero : a - b;
      case IrBinary(op: IrBinaryOp.mul, :final left, :final right):
        final a = _natValue(left);
        final b = a == null ? null : _natValue(right);
        return b == null ? null : a! * b;
      // Lean's own form of a numeral, `@OfNat.ofNat ℕ 1 (instOfNatNat 1)`,
      // which an instance's type may keep (since 0.145.0): `NeZero (0 + 1)`
      // is `NeZero 1`.
      case IrApp(fn: IrApp(fn: IrApp(:final IrConst fn, arg: final type)))
          when leanNameOf?.call(fn.ref) == 'OfNat.ofNat' && _isNat(type):
        final [_, numeral, instance] = appSpine(x).$2;
        return switch (appSpine(instance).$1) {
          IrHole() => _natValue(numeral),
          IrConst(:final ref) when leanNameOf?.call(ref) == 'instOfNatNat' =>
            _natValue(numeral),
          // By ℕ's own `1` or `0` (since 0.157.0), as a lemma over any `[One R]`
          // is at ℕ: `Fact (1 < p)` of `NeZero.of_gt'`.
          IrConst(:final ref)
              when const {
                'One.toOfNat1',
                'Zero.toOfNat0',
              }.contains(leanNameOf?.call(ref)) =>
            _natValue(numeral),
          _ => null,
        };
      default:
        return null;
    }
  }

  /// [t] as `a + b` when it is Lean's own form of a sum at ℕ, `@HAdd.hAdd ℕ ℕ ℕ
  /// _ a b` (since 0.157.0), as a definition over any `[Add α]` has it at ℕ: the
  /// objects `X (n + 1)` of `ChainComplex.of`. Any other term as it is, and one
  /// at an instance that mentions a local variable, which may be another sum.
  /// For [_unify].
  IrTerm _naturalSum(IrTerm t) {
    if (t is! IrApp || t.fn is! IrApp) return t;
    final (head, args) = appSpine(t);
    if (head is! IrConst ||
        args.length != 6 ||
        leanNameOf?.call(head.ref) != 'HAdd.hAdd' ||
        !args.take(3).every(_isNat) ||
        containsFVar(meta.instantiate(args[3]))) {
      return t;
    }
    return IrBinary(IrBinaryOp.add, args[4], args[5], span: t.span);
  }

  /// The numeral [t] is, when it is Lean's own form of one at a `Fin` type,
  /// `@OfNat.ofNat (Fin (n + 1)) 0 Fin.instOfNat` (since 0.147.0): an import
  /// states that instance, as search has no `NeZero (n + 1)` to find it by,
  /// where a numeral leaves it out (`Fin.cons`'s first entry, at `0`). Null at
  /// any other instance, and for any other term. For [_unify].
  IrNatLit? _finNumeral(IrTerm t) {
    if (t is! IrApp) return null;
    final (head, args) = appSpine(t);
    if (head is! IrConst ||
        args.length != 3 ||
        leanNameOf?.call(head.ref) != 'OfNat.ofNat') {
      return null;
    }
    final (instance, _) = appSpine(whnf(args[2]));
    if (instance is! IrConst ||
        leanNameOf?.call(instance.ref) != 'Fin.instOfNat') {
      return null;
    }
    final value = _natValue(args[1]);
    return value == null ? null : IrNatLit(value, args[0]);
  }

  /// The numeral `0` [t] is, when it is Lean's own form of a category's zero
  /// arrow, its instance stated (since 0.148.0): `@OfNat.ofNat (X ⟶ Y) 0
  /// (Zero.toOfNat0 (HasZeroMorphisms.zero X Y))`, as `ShortComplex.mk`'s
  /// `f ≫ g = 0` is imported, where `HomologicalComplex.d_comp_d` has the
  /// numeral. Null at any other instance, and for any other term. Asked of a
  /// term against a numeral only, whose instance is not written: between two
  /// such terms the instances are compared. For [_unify].
  IrNatLit? _statedZeroArrow(IrTerm t) {
    if (t is! IrApp) return null;
    final lean = leanNameOf;
    final (head, args) = appSpine(t);
    if (lean == null ||
        head is! IrConst ||
        args.length != 3 ||
        lean(head.ref) != 'OfNat.ofNat' ||
        _natValue(args[1]) != BigInt.zero) {
      return null;
    }
    final (toNumeral, own) = appSpine(whnf(args[2]));
    if (toNumeral is! IrConst ||
        own.length != 2 ||
        lean(toNumeral.ref) != 'Zero.toOfNat0') {
      return null;
    }
    final (zero, _) = appSpine(whnf(own[1]));
    return zero is IrConst &&
            lean(zero.ref) == 'CategoryTheory.Limits.HasZeroMorphisms.zero'
        ? IrNatLit(BigInt.zero, args[0])
        : null;
  }

  /// The numeral [t] is, when it is Lean's own form of `0` or `1` whose
  /// instance is left to search (since 0.151.0): `@OfNat.ofNat R 1
  /// (One.toOfNat1 _)`, as the unfolding of `Quaternion R` has it, a definition
  /// over any `[One R]`, once `Quaternion(R)` is written without its instance.
  /// Search finds one for both, as for any two `_`. Null at an instance that is
  /// known, and for any other term. For [_unify], against a numeral.
  IrNatLit? _openNumeral(IrTerm t) {
    if (t is! IrApp) return null;
    final (head, args) = appSpine(t);
    if (head is! IrConst ||
        args.length != 3 ||
        leanNameOf?.call(head.ref) != 'OfNat.ofNat') {
      return null;
    }
    final value = _natValue(args[1]);
    final (toNumeral, own) = appSpine(whnf(args[2]));
    if (value == null || toNumeral is! IrConst || own.length != 2) return null;
    return const {
              'One.toOfNat1',
              'Zero.toOfNat0',
            }.contains(leanNameOf?.call(toNumeral.ref)) &&
            whnf(own[1]) is IrHole
        ? IrNatLit(value, args[0])
        : null;
  }

  /// [t] as `-a`, when it is Lean's `@Neg.neg R _ a`, its instance left to
  /// search (since 0.151.0), as [_openNumeral]; else null. For [_unify],
  /// against a negation.
  IrUnary? _openNegation(IrTerm t) {
    if (t is! IrApp) return null;
    final (head, args) = appSpine(t);
    return head is IrConst &&
            args.length == 3 &&
            leanNameOf?.call(head.ref) == 'Neg.neg' &&
            whnf(args[1]) is IrHole
        ? IrUnary(IrUnaryOp.neg, args[2], span: t.span)
        : null;
  }

  /// [succ], Lean's `Fin.succ` applied to a bound `n` and a numeral `v` at
  /// `Fin(n)`, against [numeral], a numeral at a `Fin` type (since
  /// 0.107.0): equal when [numeral]'s value is `v + 1`, as Lean evaluates
  /// `Fin.succ ⟨v, _⟩` to `⟨v + 1, _⟩` (`Fin.succ 0` is `1 : Fin 2`, a
  /// `Fin.cons` motive at the second index). Only for `v < n`, where the
  /// numeral `v` is `v` itself and not reduced modulo `n`, and for a
  /// [numeral] whose type unifies with `Fin.succ`'s result type
  /// (`Fin(n + 1)`, by [typeOfTerm]) and whose value is below `n + 1` (not
  /// reduced either). True when the values agree; null otherwise, left to
  /// the other rules (structural unification, unfolding), never a refusal.
  /// For [unify].
  bool? _finSuccNumeral(IrTerm succ, IrTerm numeral) {
    final (head, args) = appSpine(whnf(succ));
    if (head is! IrConst ||
        args.length != 2 ||
        leanNameOf?.call(head.ref) != 'Fin.succ') {
      return null;
    }
    final bound = _natValue(args[0]);
    final inner = whnf(args[1]);
    final other = whnf(numeral);
    if (bound == null ||
        inner is! IrNatLit ||
        other is! IrNatLit ||
        _isNat(inner.type) ||
        _isNat(other.type) ||
        inner.value >= bound ||
        other.value > bound ||
        other.value != inner.value + BigInt.one) {
      return null;
    }
    // The numeral at `Fin.succ`'s own type, `Fin(n + 1)`: not a numeral of
    // that value at `ℤ` or at another `Fin`. Unknown, nothing is read.
    final succType = typeOfTerm?.call(meta.instantiate(succ));
    if (succType == null) return null;
    final mark = meta.assignmentCount;
    if (unify(other.type, succType)) return true;
    meta.rollback(mark);
    return null;
  }

  /// Whether [t], instantiated, is a constant applied to arguments
  /// (`Fin(2)`, `ℕ` is not one), or one at stated levels (since 0.142.0:
  /// `Ordinal.{u}`, which may be `Ordinal.{?u}`): a type known enough for two
  /// numerals at it to be compared. For [_structural]'s numerals.
  bool _isConstApplied(IrTerm t) {
    final (head, args) = appSpine(meta.instantiate(t));
    return head is IrConst && (args.isNotEmpty || head.levels.isNotEmpty);
  }

  /// Whether [t] (a call's result type) is a family indexed by `Nat.succ`
  /// of an unassigned metavariable ([_succArgument]): itself, or a
  /// function's domain, a constant applied with such an argument
  /// (`Fin(Nat.succ(?n)) → α`, a `Matrix.vecCons`'s type before its length
  /// is known), since 0.107.0. Lean's elaborator meets such a call's type
  /// with the expected one before its arguments, so `?n.succ =?= 2` solves
  /// `?n` as the numeral `1`, where the arguments' types first would give
  /// `Nat.succ(0)`. Not a `Nat.succ` deeper inside (a proposition's, a
  /// length inside another argument). For the elaborator's propagation of
  /// an expected type.
  bool isIndexedBySuccOfMVar(IrTerm t) {
    var type = whnf(meta.instantiate(t));
    if (type is IrPi) type = whnf(meta.instantiate(type.binder.type));
    final (head, args) = appSpine(type);
    if (head is! IrConst) return false;
    for (final a in args) {
      if (_succArgument(whnf(meta.instantiate(a))) case final IrMVar m
          when !meta.isAssigned(m.id)) {
        return true;
      }
    }
    return false;
  }

  /// `n` when [t] is Lean's `Nat.succ` applied to it (an imported extern,
  /// told by Lean name, [leanNameOf]); null otherwise (since 0.107.0).
  /// Lean's unifier reads `Nat.succ n` as `n + 1`: `Fin (Nat.succ
  /// (Nat.succ 0))`, `Matrix.vecCons`'s type at a two-element vector,
  /// is `Fin 2`. For [_natValue] and [_offset]. An application is checked
  /// before its head's name is looked up: [_natValue] asks of every term
  /// unified.
  IrTerm? _succArgument(IrTerm t) {
    if (t is! IrApp || t.fn is! IrConst) return null;
    final (head, args) = appSpine(t);
    if (head is! IrConst ||
        args.length != 1 ||
        leanNameOf?.call(head.ref) != 'Nat.succ') {
      return null;
    }
    return args.single;
  }

  /// ℕ, the std type (named here: this layer imports only the IR).
  static const _nat = IrConst(ConstRef.std('ℕ'));

  /// Whether [t] is ℕ (its metavariables resolved). For [_natValue].
  bool _isNat(IrTerm t) => meta.instantiate(t) == _nat;

  /// [numeral] (closed arithmetic at ℕ, [_natValue]) against [sum], `t +
  /// c` with `c` a numeral no greater, or `Nat.succ(t)` (since 0.107.0): `t`
  /// unified with the difference. Both `Nat.succ`s (since 0.110.0): their
  /// arguments first, part by part. Null when the two have no such shapes
  /// (left to structural unification); false when the numeral is smaller.
  /// For [unify].
  bool? _offset(IrTerm numeral, IrTerm sum) {
    final k = _natValue(numeral);
    if (k == null) return null;
    final s = whnf(sum);
    // `Nat.succ(?n)` against `Nat.succ(Nat.succ(0))` (since 0.110.0): the
    // arguments meet part by part, `?n := Nat.succ(0)`, as Lean's unifier
    // solves it, not as the numeral `1` from the value (which hashes
    // otherwise). Each `Nat.succ` told by Lean name, so two externs naming
    // it meet too. Where they do not, the value rules below decide, as
    // before.
    if (_succArgument(whnf(numeral)) case final n?) {
      if (_succArgument(s) case final t?) {
        final mark = meta.assignmentCount;
        if (unify(t, n)) return true;
        meta.rollback(mark);
      }
    }
    // `Nat.succ(t)` (since 0.107.0, [_succArgument]) as `t + 1`.
    if (_succArgument(s) case final t? when _natValue(t) == null) {
      if (k < BigInt.one) return false;
      return unify(t, IrNatLit(k - BigInt.one, _nat));
    }
    if (s is! IrBinary || s.op != IrBinaryOp.add) return null;
    final c = _natValue(s.right);
    if (c == null || _natValue(s.left) != null) return null;
    if (k < c) return false;
    return unify(s.left, IrNatLit(k - c, _nat));
  }

  /// Whether [x], `Nat.succ(n)` or `t - 1` at ℕ, is [y] read as Lean defines
  /// them (since 0.147.0), neither being a closed number ([_offset] has
  /// those):
  ///
  /// - `Nat.succ(n)` is `n + 1`: against `t + c`, `n` is `t + (c - 1)`
  ///   (`Fin(Nat.succ(n))` against `Fin(n + 1)`, `Fin.cons`'s type). Two
  ///   `Nat.succ`s are left to structural unification;
  /// - `Nat.succ(n) - 1` and `(n + 1) - 1` are `n` (`Vector.tail`'s length).
  ///
  /// False where it is neither, or they do not meet, with nothing assigned:
  /// the other rules then decide. For [_unify], both ways round.
  bool _successorsMeet(IrTerm x, IrTerm y) {
    final mark = meta.assignmentCount;
    if (_succArgument(x) case final n?) {
      final less = _predecessor(y);
      if (less == null || _succArgument(y) != null) return false;
      if (unify(n, less)) return true;
      meta.rollback(mark);
      return false;
    }
    if (x case IrBinary(op: IrBinaryOp.sub, :final left, :final right)
        when _natValue(right) == BigInt.one) {
      final less = _predecessor(whnf(left));
      if (less == null) return false;
      if (unify(less, y)) return true;
      meta.rollback(mark);
    }
    return false;
  }

  /// Whether [x] and [y], two sums at ℕ each ending in a numeral, are equal
  /// once those numerals are added up (since 0.148.0), as Lean's unifier
  /// compares them: `n + 1 + 1` and `n + 2` (`Fin(n + 1 + 1)` against `Fin(n +
  /// 2)`, the maps of the simplex category), or `t + 1` against `n + 2`, where
  /// `t` is then `n + 1`. For [_unify], once the two differ as written.
  bool _sumsMeet(IrTerm x, IrTerm y) {
    final (left, added) = _splitNumeral(x);
    final (right, addedRight) = _splitNumeral(y);
    if (added == BigInt.zero || addedRight == BigInt.zero) return false;
    // What is over on one side once the smaller numeral is taken from both.
    IrTerm rest(IrTerm t, BigInt over) => over <= BigInt.zero
        ? t
        : IrBinary(IrBinaryOp.add, t, IrNatLit(over, _nat));
    final leftRest = rest(left, added - addedRight);
    final rightRest = rest(right, addedRight - added);
    // Nothing new to compare: `a + 1` and `b + 1` have just been.
    if (added == addedRight &&
        x is IrBinary &&
        y is IrBinary &&
        leftRest == x.left &&
        rightRest == y.left) {
      return false;
    }
    final mark = meta.assignmentCount;
    if (_unify(leftRest, rightRest)) return true;
    meta.rollback(mark);
    return false;
  }

  /// [t] without the numerals added to it on the right, and their sum: `n`
  /// and 2 for `n + 1 + 1`; [t] itself and 0 when it is no such sum. For
  /// [_sumsMeet].
  (IrTerm, BigInt) _splitNumeral(IrTerm t) {
    var rest = t;
    var sum = BigInt.zero;
    while (true) {
      if (rest case IrBinary(op: IrBinaryOp.add, :final left, :final right)) {
        final added = _natValue(right);
        if (added == null) return (rest, sum);
        sum += added;
        rest = whnf(left);
      } else {
        return (rest, sum);
      }
    }
  }

  /// `n` when [t] is `Nat.succ(n)` or `n + 1`, and `n + (c - 1)` when it is `n
  /// + c` for a numeral `c` above one; null otherwise. For
  /// [_successorsMeet].
  IrTerm? _predecessor(IrTerm t) {
    if (_succArgument(t) case final n?) return n;
    if (t case IrBinary(op: IrBinaryOp.add, :final left, :final right)) {
      final c = _natValue(right);
      if (c == null || c < BigInt.one) return null;
      return c == BigInt.one
          ? left
          : IrBinary(IrBinaryOp.add, left, IrNatLit(c - BigInt.one, _nat));
    }
    return null;
  }

  /// `a + 1 ≤ b` when [less] is `a < b` at ℕ and [other] is a `≤` (since
  /// 0.147.0), as Lean defines `Nat.lt`: `hi: i < n` given where `i + 1 ≤ n`
  /// is expected (`ComposableArrows.homMk`). Null otherwise: at any other type
  /// `<` is not so defined. For [_unify].
  IrTerm? _natLessAsSuccessor(IrTerm less, IrTerm other) {
    if (less is! IrBinary ||
        less.op != IrBinaryOp.lt ||
        other is! IrBinary ||
        other.op != IrBinaryOp.le) {
      return null;
    }
    final type =
        less.at ?? typeOfTerm?.call(less.left) ?? typeOfTerm?.call(less.right);
    if (type == null || !_isNat(type)) return null;
    return IrBinary(
      IrBinaryOp.le,
      IrBinary(IrBinaryOp.add, less.left, IrNatLit(BigInt.one, _nat)),
      less.right,
      at: less.at,
    );
  }

  /// [t] as a Miller pattern: an unassigned metavariable applied to distinct
  /// bound variables (`?m x y`), outermost argument first; null otherwise
  /// (no arguments included: a bare metavariable is [_assign]'s). With
  /// [locals] (since 0.65.0), the arguments may also be distinct local
  /// variables (free: a declaration's parameters), as Lean's patterns may
  /// be. For [unify].
  (IrMVar, List<IrTerm>)? _pattern(IrTerm t, {bool locals = false}) {
    final args = <IrTerm>[];
    var h = t;
    while (h is IrApp) {
      final a = whnf(h.arg);
      final variable = a is IrBVar || (locals && a is IrFVar);
      if (!variable || args.contains(a)) return null;
      args.insert(0, a);
      h = whnf(h.fn);
    }
    if (args.isEmpty || h is! IrMVar || meta.isAssigned(h.id)) return null;
    return (h, args);
  }

  /// Assigns [mvar] := `λ x₁ … xₙ, value` where the bound variables [vars]
  /// (by index, outermost argument first) become the λ's: true when done;
  /// null when [value] mentions a bound variable outside [vars] (no such λ:
  /// left to structural unification). Each λ binder is typed as its
  /// variable's binder ([_binderTypes]), as Lean's solution is (the solved
  /// implicit argument is part of the elaborated term, and its hash); a
  /// type that depends on other bound variables is a hole. For [unify].
  bool? _assignPattern(IrMVar mvar, List<IrTerm> vars, IrTerm value) {
    final v = meta.instantiate(value);
    var occurs = false;
    var outside = false;
    final n = vars.length;
    final body = transformTerm(v, (t, depth) {
      if (t is IrMVar && t.id == mvar.id) occurs = true;
      if (t is IrBVar && t.index >= depth) {
        final j = vars.indexOf(IrBVar(t.index - depth, t.name));
        if (j < 0) {
          outside = true;
          return t;
        }
        // Argument j is the λ's j-th binder: index n - 1 - j inside them.
        return IrBVar(depth + n - 1 - j, t.name, span: t.span);
      }
      // A local variable among the arguments (since 0.65.0) is abstracted
      // as a bound one is; any other stays (it is in scope where the
      // metavariable is).
      if (t is IrFVar) {
        final j = vars.indexOf(t);
        if (j >= 0) return IrBVar(depth + n - 1 - j, t.name, span: t.span);
      }
      return null;
    });
    if (outside) return null;
    if (occurs) return false;
    // η-reduced: `g x₁ … xₙ` (the pattern's variables, in order, last) is
    // `g`, what first-order unification found before 0.52.0, so solutions
    // (and the hashes that include them) stay as they were.
    final (head, args) = appSpine(body);
    if (args.length >= n) {
      var eta = true;
      for (var j = 0; j < n && eta; j++) {
        final a = args[args.length - n + j];
        eta = a is IrBVar && a.index == n - 1 - j;
      }
      if (eta) {
        var g = head;
        for (final a in args.sublist(0, args.length - n)) {
          g = IrApp.indexed(g, a);
        }
        if (!hasLooseBVars(g)) {
          meta.assign(mvar.id, g);
          return true;
        }
      }
    }
    // A constant solution (`?β self` against `α`, the body mentioning no
    // pattern variable: a coercion's result family) is typed by the
    // metavariable's own Π (since 0.92.0), as [_constantApproximation]'s
    // is: Lean's family comes from the instance's type (`EquivLike.toFunLike
    // : FunLike (α ≃ β) α (fun _ => β)`, its binder the coercion's domain,
    // `SetElem(s)`), not from the local's type (`Subtype(…)`, its
    // unfolding).
    if (!hasLooseBVars(body)) {
      final binders = <IrBinder>[];
      var type = meta.typeOf(mvar.id);
      for (var i = 0; i < n; i++) {
        final pi = type == null ? null : whnf(meta.instantiate(type));
        // Only a solved binder type: an open one (`?β : ?α → Type`, from
        // an implicit not solved yet) would leave the solution, and so
        // the term, undetermined where the local's type determines it.
        if (pi is! IrPi || containsMVar(meta.instantiate(pi.binder.type))) {
          break;
        }
        binders.add(IrBinder('x', pi.binder.type));
        type = pi.body;
      }
      if (binders.length == n) {
        IrTerm lam = body;
        for (final b in binders.reversed) {
          lam = IrLam(b, lam);
        }
        meta.assign(mvar.id, lam);
        return true;
      }
    }
    IrTerm lam = body;
    for (var j = n - 1; j >= 0; j--) {
      // A bound variable's type is its binder's ([_binderTypes]); a local
      // one's, its declaration's ([localType]).
      final type = switch (vars[j]) {
        IrBVar(index: final k) when _binderTypes.length - 1 - k >= 0 =>
          _binderTypes[_binderTypes.length - 1 - k],
        IrFVar(:final id) => _overEarlierBinders(localType?.call(id), vars, j),
        _ => null,
      };
      lam = IrLam(
        IrBinder(
          'x',
          // A local's type may refer to the earlier λs (abstracted by
          // [_overEarlierBinders]); a bound variable's, to binders outside
          // the pattern, which the solution cannot: a hole then.
          type == null || (vars[j] is IrBVar && hasLooseBVars(type))
              ? const IrHole()
              : meta.instantiate(type),
        ),
        lam,
      );
    }
    meta.assign(mvar.id, lam);
    return true;
  }

  /// The type [type] of the pattern's local variable `vars[j]` as its λ
  /// binder's type: an earlier pattern variable it mentions (`y: T(x)` in
  /// `?β x y`) becomes that λ's own bound variable, as in Lean's `fun x (y
  /// : T x) => …` (so the solution, and the hash including it, is Lean's).
  /// Null stays null. For [_assignPattern].
  IrTerm? _overEarlierBinders(IrTerm? type, List<IrTerm> vars, int j) {
    if (type == null) return null;
    return transformTerm(meta.instantiate(type), (t, depth) {
      if (t is! IrFVar) return null;
      final k = vars.indexOf(t);
      if (k < 0 || k >= j) return null;
      // Under binders 0 … j - 1, binder k is index j - 1 - k.
      return IrBVar(depth + j - 1 - k, t.name, span: t.span);
    });
  }

  bool _assign(IrMVar mvar, IrTerm value) {
    final v = meta.instantiate(value);
    if (v is IrMVar && v.id == mvar.id) return true;
    // Occurs check, and no loose bound variables: a metavariable lives in
    // the outer context and cannot capture a binder it sits under.
    var occurs = false;
    visitTerm(v, (t, _) {
      if (t is IrMVar && t.id == mvar.id) occurs = true;
    });
    if (occurs || hasLooseBVars(v)) return false;
    meta.assign(mvar.id, v);
    return true;
  }
}
