// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_name.dart';

/// The theorems of the native environment indexed by the shape of their
/// conclusion (since 0.50.0): the native side of `strategy search`'s
/// library step, which Lean's `exact?` takes over the module's imports.
///
/// A conclusion's key is its relation (or predicate) and the head constants
/// of its two sides: `Nat.totient p = p - 1` is `Eq`, `Nat.totient`,
/// `HSub.hSub`. A side that is a variable (`a ∣ b * a`'s `a`) matches any
/// head. A `↔` (`Nat.coprime_comm : Coprime n m ↔ Coprime m n`) is also
/// indexed by each side, as `Iff.mp` and `Iff.mpr` conclude them.
///
/// A conclusion of variables only (`le_trans`'s `a ≤ c`,
/// `Nat.Coprime.symm`'s `Coprime m n`) would match every goal of its
/// relation: it is offered only when the goal's hypotheses have the heads
/// of all its explicit premises (`h : Coprime a b` for `Nat.Coprime.symm`),
/// which is when `exact?` would close them from the hypotheses too.
///
/// Only Lean's own names: `ProofLang.Native.*` (the ℝ facts of
/// `NativeReal.lean`, which Lean does not have) is not offered, so the
/// native side finds no lemma Lean could not.
final class NativeLemmaLibrary {
  /// Relation → its entries.
  final Map<String, List<LibraryLemma>> _byRelationCache = {};

  /// The theorems of [env] at the time of the call.
  NativeLemmaLibrary(KernelEnv env) {
    for (final d in env.decls) {
      // Universe-polymorphic ones too: `apply` instantiates their levels.
      if (d is! TheoremDecl) continue;
      final name = '${d.name}';
      if (name.startsWith('ProofLang.') || name.startsWith('_')) continue;
      final premises = _premiseHeads(d.type);
      // [extra]: a direction's other side, its premise too.
      void add(Expr conclusion, String form, [Expr? extra]) {
        final key = keyOf(conclusion);
        if (key == null) return;
        final (relation, left, right) = key;
        final (eh, _) = extra == null ? (null, null) : appSpine(extra);
        final all = [...premises, if (eh is Const) '${eh.name}'];
        // Variables only, and no premise to narrow it down: never offered.
        if (left == null && right == null && all.isEmpty) return;
        _byRelationCache
            .putIfAbsent(relation, () => [])
            .add(LibraryLemma(d.name, form, left, right, all));
      }

      final conclusion = _conclusion(d.type);
      add(conclusion, 'apply');
      final (head, args) = appSpine(conclusion);
      if (head is Const && '${head.name}' == 'Iff' && args.length == 2) {
        add(args[1], 'mp', args[0]);
        add(args[0], 'mpr', args[1]);
      }
    }
  }

  /// The most entries [candidates] offers: each is an `apply` attempt.
  static const maxCandidates = 8;

  /// The entries whose conclusion has [goal]'s key, best first: both
  /// sides' heads equal before one, then none (offered by its premises,
  /// [hypothesisHeads] the heads of the goal's hypotheses), then by name
  /// (deterministic).
  List<LibraryLemma> candidates(Expr goal, Set<String> hypothesisHeads) {
    final key = keyOf(goal);
    if (key == null) return const [];
    final (relation, left, right) = key;
    final ranked = <(LibraryLemma, int)>[];
    for (final l in _byRelationCache[relation] ?? const <LibraryLemma>[]) {
      if (l.left != null && l.left != left) continue;
      if (l.right != null && l.right != right) continue;
      final specific = (l.left != null ? 1 : 0) + (l.right != null ? 1 : 0);
      if (specific == 0 && !l.premises.every(hypothesisHeads.contains)) {
        continue;
      }
      ranked.add((l, specific));
    }
    ranked.sort((a, b) {
      final c = b.$2.compareTo(a.$2);
      return c != 0 ? c : a.$1.text.compareTo(b.$1.text);
    });
    return [for (final (l, _) in ranked.take(maxCandidates)) l];
  }

  /// [type] under its Πs.
  static Expr _conclusion(Expr type) {
    var t = type;
    while (t is Pi) {
      t = t.body;
    }
    return t;
  }

  /// The head constants of [type]'s explicit premises whose type has one
  /// (`Nat.Coprime` of `(H : Nat.Coprime n m)`), not depended on by what
  /// follows (a premise, not a variable: `(n : ℕ)` is depended on).
  static List<String> _premiseHeads(Expr type) {
    final heads = <String>[];
    var t = type;
    while (t is Pi) {
      if (t.info == BinderInfo.defaultInfo && !_occurs(t.body, 0)) {
        final (h, _) = appSpine(t.type);
        if (h is Const) heads.add('${h.name}');
      }
      t = t.body;
    }
    return heads;
  }

  /// Whether the bound variable [index] occurs loose in [e]. For
  /// [_premiseHeads].
  static bool _occurs(Expr e, int index) {
    if (e.looseBVarRange <= index) return false;
    return switch (e) {
      BVar(index: final i) => i == index,
      App(:final fn, :final arg) => _occurs(fn, index) || _occurs(arg, index),
      Lam(:final type, :final body) || Pi(:final type, :final body) =>
        _occurs(type, index) || _occurs(body, index + 1),
      Let(:final type, :final value, :final body) =>
        _occurs(type, index) ||
            _occurs(value, index) ||
            _occurs(body, index + 1),
      Proj(:final of) => _occurs(of, index),
      _ => false,
    };
  }

  /// The key of [type]'s conclusion (after its Πs): its head constant, and
  /// the heads of its last two explicit sides as the relations take them
  /// (`Eq α a b`, `LE.le α inst a b`, `Iff a b`, `Dvd.dvd α inst a b`);
  /// for a predicate, its first and last arguments' (`Nat.Coprime (∏ …)
  /// n`), or its only one's. Null when the head is not a constant.
  static (String, String?, String?)? keyOf(Expr type) {
    var t = type;
    while (t is Pi) {
      t = t.body;
    }
    final (head, args) = appSpine(t);
    if (head is! Const) return null;
    var relation = '${head.name}';
    // `a > b` is `b < a`, `a ≥ b` is `b ≤ a` (what they unfold to, and how
    // the library states them): one key for both.
    var sides = args;
    if ((relation == 'GT.gt' || relation == 'GE.ge') && args.length == 4) {
      relation = relation == 'GT.gt' ? 'LT.lt' : 'LE.le';
      sides = [args[0], args[1], args[3], args[2]];
    }
    String? headOf(Expr e) {
      final (h, _) = appSpine(e);
      return h is Const ? '${h.name}' : null;
    }

    final (l, r) = switch ((relation, sides.length)) {
      ('Eq' || 'Ne' || 'HEq', 3) => (sides[1], sides[2]),
      ('Iff', 2) => (sides[0], sides[1]),
      ('LE.le' || 'LT.lt' || 'Dvd.dvd', 4) => (sides[2], sides[3]),
      // A predicate: its first and last arguments (`Nat.Coprime (∏ …) n`).
      _ when sides.isEmpty => (null, null),
      _ when sides.length == 1 => (sides.single, null),
      _ => (sides.first, sides.last),
    };
    return (
      '$relation/${sides.length}',
      l == null ? null : headOf(l),
      r == null ? null : headOf(r),
    );
  }
}

/// A theorem of [NativeLemmaLibrary], as it concludes a goal: applied
/// itself (`form` `apply`), or a `↔`'s direction (`mp`: its right side
/// from its left, `mpr` the other way); with its key's two sides (null: a
/// variable) and its explicit premises' heads.
final class LibraryLemma {
  final KName name;
  final String form;
  final String? left, right;
  final List<String> premises;

  const LibraryLemma(
    this.name,
    this.form,
    this.left,
    this.right,
    this.premises,
  );

  /// The `apply` step for it, in the native tactics' (and Lean's) syntax:
  /// `@_root_.L` (every argument a hole to unify), or for a direction
  /// `Iff.mp _root_.L` (its implicit arguments inserted).
  String get text => switch (form) {
    'mp' => 'apply Iff.mp _root_.$name',
    'mpr' => 'apply Iff.mpr _root_.$name',
    _ => 'apply @_root_.$name',
  };
}
