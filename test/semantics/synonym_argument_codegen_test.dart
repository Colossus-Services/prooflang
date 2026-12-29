// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The Lean written for arguments whose type is a synonym's where another is
/// expected (`Additive M` at `M`), which Lean rejected before 0.150.0. Lean
/// itself checks them on `Algebra.Group.AddChar` and
/// `RingTheory.Spectrum.Prime.Basic` (the `import_roundtrip_*_test.dart`
/// pins).
void main() {
  const synonym = '''
extern class HasZero(α: Type) → Type = Foo.HasZero from Foo

extern Synonym(α: Type) → Type = Foo.Synonym from Foo unfolds to α

extern ZeroMap(A: Type, N: Type, z: HasZero(N)) → Type = Foo.ZeroMap from Foo

extern ToFun({A: Type}, {N: Type}, z: HasZero(N), f: ZeroMap(A, N)) → (A → N) = Foo.ZeroMap.toFun from Foo

extern Plain({A: Type}, {N: Type}, f: ZeroMap(A, N)) → ℕ = Foo.plain from Foo

extern Apply({A: Type}, {M: Type}, f: (a: A) → M) → ℕ = Foo.apply from Foo
''';

  /// The statement of theorem `t` in the Lean generated for [source].
  String statement(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    final text = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      unfoldingOf: env.anyUnfolding,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    return text.substring(text.indexOf('theorem t'));
  }

  test('a result an instance is of keeps its own type', () {
    // Shown at `A → M` first, Lean looked for a zero of `M`.
    final text = statement('''
$synonym
theorem t(A: Type, M: Type, z: HasZero(Synonym(M)), f: ZeroMap(A, Synonym(M))): Apply{A := A, M := M}(ToFun(f)) = 0
''');
    expect(text, contains('(Foo.ZeroMap.toFun f : A → Foo.Synonym M)'));
  });

  test('one written with every argument is given no type', () {
    // Its type leaves out the instance it is at, which search need not find
    // (`colimit.pre_post`).
    final text = statement('''
$synonym
theorem t(A: Type, M: Type, z: HasZero(Synonym(M)), f: ZeroMap(A, Synonym(M))): Apply{A := A, M := M}(ToFun{z}(f)) = 0
''');
    expect(text, contains('from (@Foo.ZeroMap.toFun A (Foo.Synonym M) z f))'));
  });

  test('a λ into a synonym is stated at the type expected of it', () {
    final text = statement('''
$synonym
extern class Order(α: Type) → Type = Foo.Order from Foo

extern Monotone({α: Type}, {β: Type}, o: Order(β), f: (a: α) → β) → Prop = Foo.Monotone from Foo

theorem t(A: Type, o: Order(Synonym(ℕ)), g: (a: A) → ℕ, h: Monotone{β := Synonym(ℕ)}(λ a: A ↦ g(a))): 0 = 0
''');
    expect(text, contains('A → Foo.Synonym ℕ'));
  });
}
