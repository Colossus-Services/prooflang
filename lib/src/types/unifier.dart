// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';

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

  IrMVar fresh([MVarOrigin origin = MVarOrigin.general]) {
    final id = _nextId++;
    _origins[id] = origin;
    return IrMVar(id);
  }

  bool isAssigned(int id) => _assignments.containsKey(id);

  void assign(int id, IrTerm value) {
    assert(!isAssigned(id), 'mvar ?m$id assigned twice');
    _assignments[id] = value;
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
  /// value.
  IrTerm instantiate(IrTerm term) {
    if (!containsMVar(term)) return term;
    return transformTerm(term, (t, _) {
      if (t is IrMVar) {
        final v = _assignments[t.id];
        return v == null ? t : instantiate(v);
      }
      return null;
    });
  }
}

/// The prefix of a used constant's universe variable at a use
/// ([flexibleLevels]): no ProofLang universe name starts with it.
const flexibleLevelPrefix = '?';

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
  return transformTerm(type, (t, _) {
    if (t is IrSort) return IrSort(flex(t.level), span: t.span);
    return null;
  });
}

/// Whether [term] mentions a level renamed by [flexibleLevels]. For the
/// elaborator's check of what it stores.
bool hasFlexibleLevel(IrTerm term) {
  bool flexible(IrLevel l) => switch (l) {
    LevelParam(:final name) => name.startsWith(flexibleLevelPrefix),
    LevelSucc(:final of) => flexible(of),
    LevelMax(:final a, :final b) => flexible(a) || flexible(b),
    _ => false,
  };
  var found = false;
  visitTerm(term, (t, _) {
    if (t is IrSort && flexible(t.level)) found = true;
  });
  return found;
}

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
final class Unifier {
  final MetaContext meta;

  Unifier(this.meta);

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

  /// The types of the binders [unify] is under (outermost first), each
  /// under the ones before it: a Miller pattern's variables take their
  /// types from it ([_assignPattern]).
  final List<IrTerm> _binderTypes = [];

  /// [body] with the binder type of [a] or [b] (the two binders [unify]
  /// matched: the one that is no hole, instantiated) pushed onto
  /// [_binderTypes] for its duration. For [unify]'s Π, Σ and λ cases.
  T _under<T>(IrTerm a, IrTerm b, T Function() body) {
    _binderTypes.add(meta.instantiate(a is IrHole ? b : a));
    try {
      return body();
    } finally {
      _binderTypes.removeLast();
    }
  }

  /// Weak-head normal form: resolves assigned metavariables at the head and
  /// β-reduces `(λ x ↦ b) a`.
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
        if (!identical(fn, t.fn)) t = IrApp(fn, t.arg, span: t.span);
      }
      return t;
    }
  }

  /// Makes [a] and [b] equal by assigning metavariables, or returns false.
  /// A failed unification may leave partial assignments; callers report an
  /// error and abandon the declaration, so this never needs undoing.
  bool unify(IrTerm a, IrTerm b) {
    final x = whnf(a);
    final y = whnf(b);
    if (x == y) return true;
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
    switch ((x, y)) {
      case (IrSort(level: final l1), IrSort(level: final l2)):
        return l1 == l2 || _levelsMayUnify(l1, l2);
      case (final IrApp a, final IrApp b):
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
      case (final IrBinary a, final IrBinary b) when a.op == b.op:
        return unify(a.left, b.left) && unify(a.right, b.right);
      case (final IrUnary a, final IrUnary b) when a.op == b.op:
        return unify(a.operand, b.operand);
      default:
        return meta.instantiate(x) == meta.instantiate(y);
    }
  }

  /// The value of [t] when it is closed natural-number arithmetic: a
  /// numeral at ℕ, or a sum or product of such; null otherwise. For
  /// [unify] and [_offset].
  BigInt? _natValue(IrTerm t) {
    final x = whnf(t);
    switch (x) {
      case IrNatLit(:final value, :final type) when _isNat(type):
        return value;
      case IrBinary(op: IrBinaryOp.add, :final left, :final right):
        final a = _natValue(left);
        final b = a == null ? null : _natValue(right);
        return b == null ? null : a! + b;
      case IrBinary(op: IrBinaryOp.mul, :final left, :final right):
        final a = _natValue(left);
        final b = a == null ? null : _natValue(right);
        return b == null ? null : a! * b;
      default:
        return null;
    }
  }

  /// ℕ, the std type (named here: this layer imports only the IR).
  static const _nat = IrConst(ConstRef.std('ℕ'));

  /// Whether [t] is ℕ (its metavariables resolved). For [_natValue].
  bool _isNat(IrTerm t) => meta.instantiate(t) == _nat;

  /// [numeral] (closed arithmetic at ℕ, [_natValue]) against [sum], `t +
  /// c` with `c` a numeral no greater: `t` unified with the difference.
  /// Null when the two have no such shapes (left to structural
  /// unification); false when the numeral is smaller. For [unify].
  bool? _offset(IrTerm numeral, IrTerm sum) {
    final k = _natValue(numeral);
    if (k == null) return null;
    final s = whnf(sum);
    if (s is! IrBinary || s.op != IrBinaryOp.add) return null;
    final c = _natValue(s.right);
    if (c == null || _natValue(s.left) != null) return null;
    if (k < c) return false;
    return unify(s.left, IrNatLit(k - c, _nat));
  }

  /// [t] as a Miller pattern: an unassigned metavariable applied to distinct
  /// bound variables (`?m x y`), with their indices; null otherwise (no
  /// arguments included: a bare metavariable is [_assign]'s). For [unify].
  (IrMVar, List<int>)? _pattern(IrTerm t) {
    final args = <int>[];
    var h = t;
    while (h is IrApp) {
      final a = whnf(h.arg);
      if (a is! IrBVar || args.contains(a.index)) return null;
      args.insert(0, a.index);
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
  bool? _assignPattern(IrMVar mvar, List<int> vars, IrTerm value) {
    final v = meta.instantiate(value);
    var occurs = false;
    var outside = false;
    final n = vars.length;
    final body = transformTerm(v, (t, depth) {
      if (t is IrMVar && t.id == mvar.id) occurs = true;
      if (t is IrBVar && t.index >= depth) {
        final j = vars.indexOf(t.index - depth);
        if (j < 0) {
          outside = true;
          return t;
        }
        // Argument j is the λ's j-th binder: index n - 1 - j inside them.
        return IrBVar(depth + n - 1 - j, t.name, span: t.span);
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
          g = IrApp(g, a);
        }
        if (!hasLooseBVars(g)) {
          meta.assign(mvar.id, g);
          return true;
        }
      }
    }
    IrTerm lam = body;
    for (var j = n - 1; j >= 0; j--) {
      final k = vars[j];
      final at = _binderTypes.length - 1 - k;
      final type = at >= 0 ? _binderTypes[at] : null;
      lam = IrLam(
        IrBinder(
          'x',
          type == null || hasLooseBVars(type)
              ? const IrHole()
              : meta.instantiate(type),
        ),
        lam,
      );
    }
    meta.assign(mvar.id, lam);
    return true;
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
