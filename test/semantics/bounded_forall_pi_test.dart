// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// A bounded `∀` against a Π (0.114.0): `∀ a ∈ S: P` is Lean's `(a: α) →
/// a ∈ S → P`, so a λ proving it, whose type is that Π, meets it
/// (`Mathlib.Data.Set.Basic`'s `Equiv.setSubtypeComm_apply`, a subtype's
/// proof `λ x ↦ λ h ↦ ExistsFst(h)`).
void main() {
  // A subtype of the sets whose members all satisfy `p`, built from a
  // proof, as an import declares them.
  const externs = '''
extern Holds(α: Type, p: α → Prop, s: Set(α), h: ∀ a ∈ s: p(a)) → ℕ = Holds
''';

  test('a λ meets a bounded ∀', () {
    expectClean(
      compileOne('''
$externs
theorem t(α: Type, p: α → Prop, s: Set(α), f: (x: α) → x ∈ s → p(x)): Holds(α, p, s, (λ x: α ↦ λ h: x ∈ s ↦ f(x, h))) = Holds(α, p, s, (λ x: α ↦ λ h: x ∈ s ↦ f(x, h)))
'''),
    );
  });

  test('not a λ at another set', () {
    expect(
      errorCodes(
        compileOne('''
$externs
theorem t(α: Type, p: α → Prop, s: Set(α), u: Set(α), f: (x: α) → x ∈ u → p(x)): Holds(α, p, s, (λ x: α ↦ λ h: x ∈ u ↦ f(x, h))) = Holds(α, p, s, (λ x: α ↦ λ h: x ∈ u ↦ f(x, h)))
'''),
      ),
      contains('PL3001'),
    );
  });
}
