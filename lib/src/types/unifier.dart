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

/// First-order unification with metavariable assignment, plus weak-head
/// normalization (β-reduction only: definitions are never unfolded, which
/// is what keeps the Dart checker an *under*-approximation of Lean's).
final class Unifier {
  final MetaContext meta;

  Unifier(this.meta);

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
    switch ((x, y)) {
      case (IrSort(level: final l1), IrSort(level: final l2)):
        return l1 == l2;
      case (final IrApp a, final IrApp b):
        return unify(a.fn, b.fn) && unify(a.arg, b.arg);
      case (final IrPi a, final IrPi b):
        return unify(a.binder.type, b.binder.type) && unify(a.body, b.body);
      case (final IrSigma a, final IrSigma b):
        return unify(a.binder.type, b.binder.type) && unify(a.body, b.body);
      case (final IrLam a, final IrLam b):
        return unify(a.binder.type, b.binder.type) && unify(a.body, b.body);
      case (final IrBinary a, final IrBinary b) when a.op == b.op:
        return unify(a.left, b.left) && unify(a.right, b.right);
      case (final IrUnary a, final IrUnary b) when a.op == b.op:
        return unify(a.operand, b.operand);
      default:
        return meta.instantiate(x) == meta.instantiate(y);
    }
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
