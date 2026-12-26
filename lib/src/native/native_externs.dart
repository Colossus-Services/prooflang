// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_term.dart' hide BinderInfo;
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../std/prelude.dart';

/// A polymorphic library constant an `extern` may name (since 0.36.0), at
/// the one type ProofLang supports it: `extern Sup(S: Set(ℝ)) → ℝ = sSup`
/// is `@SupSet.sSup ℝ Real.instSupSet S` in Lean.
///
/// The one place that says what such an extern means:
/// - natively, it compiles to the snapshot's helper
///   (`ProofLang.Native.Real.extern.<leanName>`), whose value must be
///   [term] exactly;
/// - offline, a certified `@SupSet.sSup ℝ Real.instSupSet S` converts back
///   to the extern only with exactly these implicit arguments (any other
///   instance is another statement), and only for an extern of
///   [matchesSignature].
final class PolymorphicExtern {
  /// The name an extern writes (`sSup`, an export of [constant]).
  final String leanName;

  /// The kernel constant (`SupSet.sSup`).
  final String constant;

  /// The implicit leading arguments Lean elaborates, in order, each a
  /// constant without universe parameters (`Real`, `Real.instSupSet`).
  final List<String> implicitArguments;

  /// [constant]'s universe levels at them (`SupSet.sSup.{0}`).
  final List<Level> levels;

  /// Whether an extern's ProofLang signature is the one this instance is
  /// for (`Set(ℝ) → ℝ`).
  final bool Function(IrExtern extern) matchesSignature;

  const PolymorphicExtern({
    required this.leanName,
    required this.constant,
    required this.implicitArguments,
    required this.levels,
    required this.matchesSignature,
  });

  /// The constant at its implicit arguments: what the extern denotes.
  Expr get term => mkApp(Const(KName.parse(constant), levels), [
    for (final a in implicitArguments) Const(KName.parse(a), const []),
  ]);

  /// The snapshot helper the native build compiles the extern to.
  KName get helper => KName.parse('ProofLang.Native.Real.extern.$leanName');
}

/// How many leading binders of [type] are implicit or instance binders:
/// the arguments Lean fills that an extern's call does not write. For the
/// native build, which refuses an extern of such a constant unless
/// [polymorphicExterns] has it.
int implicitLeadingBinders(Expr type) {
  var count = 0;
  var t = type;
  while (t is Pi && t.info != BinderInfo.defaultInfo) {
    count++;
    t = t.body;
  }
  return count;
}

/// `Set(ℝ) → ℝ`, as an extern declares it: one parameter, a set of reals.
/// Not one whose uses may state levels (since 0.142.0): this instance is at
/// the levels ℝ has, whatever a use states.
bool _setOfRealsToReal(IrExtern e) =>
    e.levelParams.isEmpty &&
    e.params.length == 1 &&
    e.params.single.binder.type == IrApp(Prelude.set.term, Prelude.real.term) &&
    e.type == Prelude.real.term;

/// `(ℕ → ℝ) → ℝ`, as an extern declares it: one parameter, a real
/// sequence (`⨆ n, u n` of `extern SupSeq(u: ℕ → ℝ) → ℝ = iSup`). Not one
/// whose uses may state levels, as [_setOfRealsToReal].
bool _sequenceToReal(IrExtern e) {
  if (e.levelParams.isNotEmpty) return false;
  if (e.params.length != 1 || e.type != Prelude.real.term) return false;
  final t = e.params.single.binder.type;
  return t is IrPi &&
      t.binder.type == Prelude.nat.term &&
      t.body == Prelude.real.term;
}

/// The polymorphic constants externs may name, by the name they write.
final Map<String, PolymorphicExtern> polymorphicExterns = {
  'sSup': PolymorphicExtern(
    leanName: 'sSup',
    constant: 'SupSet.sSup',
    implicitArguments: const ['Real', 'Real.instSupSet'],
    levels: const [LZero()],
    matchesSignature: _setOfRealsToReal,
  ),
  // Since 0.41.0: the infimum, and the supremum of a sequence's values
  // (`iSup u` is `sSup (Set.range u)` by definition).
  'sInf': PolymorphicExtern(
    leanName: 'sInf',
    constant: 'InfSet.sInf',
    implicitArguments: const ['Real', 'Real.instInfSet'],
    levels: const [LZero()],
    matchesSignature: _setOfRealsToReal,
  ),
  'iSup': PolymorphicExtern(
    leanName: 'iSup',
    constant: 'iSup',
    implicitArguments: const ['Real', 'Nat', 'Real.instSupSet'],
    // `iSup.{u, v}` at `ℝ : Type` and `ℕ : Sort 1`.
    levels: [const LZero(), LSucc(const LZero())],
    matchesSignature: _sequenceToReal,
  ),
};
