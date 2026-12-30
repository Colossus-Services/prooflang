// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// An operator meets its form at a stated instance (since 0.101.0): `a ≤ b`
/// leaves its instance to Lean's search, so it meets `le{i}(a, b)` where
/// search finds `i` (`OrderIso`'s unfolding against `OrderIso.ofUnique`'s
/// `le{PreorderToLE{p}}`): a local instance's, while no other local may
/// provide the operator (since 0.102.0).
void main() {
  // A class with an `LE` projection, as an import declares Mathlib's.
  const preorder = '''
extern class Preorder(α: Type(u)) → Type(u) = Preorder

extern PreorderToLE({α: Type(u)}, self: Preorder(α)) → LE(α) = Preorder.toLE

extern PreorderToLT({α: Type(u)}, self: Preorder(α)) → LT(α) = Preorder.toLT
''';

  /// `h: given` passed where `expected` is, with the local instance `p`
  /// and, after it, the locals [more] (`q: Preorder(α)`).
  String passed(String given, String expected, {String more = ''}) =>
      '''
$preorder
theorem t(α: Type, p: Preorder(α), ${more.isEmpty ? '' : '$more, '}a: α, b: α, h: $given, k: (m: $expected) → ℕ): k(h) = 0
''';

  test('a ≤ b meets le at a stated instance, both ways', () {
    expectClean(compileOne(passed('a ≤ b', 'le{PreorderToLE{p}}(a, b)')));
    expectClean(compileOne(passed('le{PreorderToLE{p}}(a, b)', 'a ≤ b')));
  });

  test('a < b meets lt at a stated instance', () {
    expectClean(compileOne(passed('a < b', 'lt{PreorderToLT{p}}(a, b)')));
  });

  test('not at other operands', () {
    expect(
      errorCodes(compileOne(passed('a ≤ b', 'le{PreorderToLE{p}}(b, a)'))),
      contains('PL3001'),
    );
  });

  test('not another operator', () {
    expect(
      errorCodes(compileOne(passed('a < b', 'le{PreorderToLE{p}}(a, b)'))),
      contains('PL3001'),
    );
  });

  test('a ≥ b meets le with its operands swapped', () {
    expectClean(compileOne(passed('a ≥ b', 'le{PreorderToLE{p}}(b, a)')));
    expect(
      errorCodes(compileOne(passed('a ≥ b', 'le{PreorderToLE{p}}(a, b)'))),
      contains('PL3001'),
    );
  });

  test('not at a constant instance, which search may not find', () {
    // `OrderDual`'s instance reverses the order: `le{dual}(a, b)` is Lean's
    // `b ≤ a`.
    final c = compileOne('''
$preorder
extern DualLE({α: Type(u)}, p: Preorder(α)) → LE(α) = OrderDual.instLE

theorem t(α: Type, p: Preorder(α), a: α, b: α, h: a ≤ b, k: (m: le{DualLE{p}}(a, b)) → ℕ): k(h) = 0
''');
    expect(errorCodes(c), contains('PL3001'));
  });

  test('not at another type than the operands\'', () {
    final c = compileOne('''
$preorder
theorem t(α: Type, β: Type, p: Preorder(β), a: α, b: α, h: a ≤ b, k: (m: le{β, PreorderToLE{p}}(a, b)) → ℕ): k(h) = 0
''');
    expect(c.hasErrors, isTrue);
  });

  group('min and max (0.102.0)', () {
    // A class with `Min` and `Max` projections, as `Lattice`'s.
    const lattice = '''
extern class Lattice(α: Type(u)) → Type(u) = Lattice

extern LatticeToMin({α: Type(u)}, self: Lattice(α)) → Min(α) = Lattice.toMin

extern LatticeToMax({α: Type(u)}, self: Lattice(α)) → Max(α) = Lattice.toMax

extern ConstMin({α: Type(u)}, self: Lattice(α)) → Min(α) = OrderDual.instMin

extern class SizeOf(α: Sort(u)) → Sort(max(1, u)) = SizeOf
''';

    /// `h: given = c` passed where `expected = c` is (`min(a, b)` is no
    /// proposition, so each side is an equation), with the local instance
    /// `l` and, after it, the locals [more] (`l2: Lattice(α)`).
    String passedAt(String given, String expected, {String more = ''}) =>
        '''
$lattice
theorem t(α: Type, l: Lattice(α), ${more.isEmpty ? '' : '$more, '}a: α, b: α, c: α, h: $given = c, k: (m: $expected = c) → ℕ): k(h) = 0
''';

    test('min(a, b) meets min at a stated instance, both ways', () {
      expectClean(
        compileOne(passedAt('min(a, b)', 'min{LatticeToMin{l}}(a, b)')),
      );
      expectClean(
        compileOne(passedAt('min{LatticeToMin{l}}(a, b)', 'min(a, b)')),
      );
    });

    test('max likewise, not at min', () {
      expectClean(
        compileOne(passedAt('max(a, b)', 'max{LatticeToMax{l}}(a, b)')),
      );
      expect(
        errorCodes(
          compileOne(passedAt('max(a, b)', 'min{LatticeToMin{l}}(a, b)')),
        ),
        contains('PL3001'),
      );
    });

    test('not at a constant instance', () {
      expect(
        errorCodes(compileOne(passedAt('min(a, b)', 'min{ConstMin{l}}(a, b)'))),
        contains('PL3001'),
      );
    });

    test('not while another local instance may provide it', () {
      // Lean's `min a b` takes the most recent instance (`l2`'s, `o`'s),
      // which is not `l`'s.
      for (final more in ['l2: Lattice(α)', 'o: LinearOrder(α)']) {
        expect(
          errorCodes(
            compileOne(
              passedAt('min(a, b)', 'min{LatticeToMin{l}}(a, b)', more: more),
            ),
          ),
          contains('PL3001'),
          reason: more,
        );
      }
    });

    test('but beside an instance at another type, or of another class', () {
      // `SizeOf` provides no operator (`InfHom.mk.sizeOf_spec`'s).
      for (final more in [
        'β: Type, l2: Lattice(β)',
        'p: LE(α)',
        's: SizeOf(α)',
      ]) {
        expectClean(
          compileOne(
            passedAt('min(a, b)', 'min{LatticeToMin{l}}(a, b)', more: more),
          ),
        );
      }
    });
  });

  test('not while another local instance may provide the operator', () {
    for (final more in ['q: Preorder(α)', 'q: PartialOrder(α)']) {
      expect(
        errorCodes(
          compileOne(passed('a ≤ b', 'le{PreorderToLE{p}}(a, b)', more: more)),
        ),
        contains('PL3001'),
        reason: more,
      );
    }
    // Not `≤`'s, `<`'s.
    expectClean(
      compileOne(
        passed('a ≤ b', 'le{PreorderToLE{p}}(a, b)', more: 'q: LT(α)'),
      ),
    );
  });

  group('`≤` between sets is `⊆` (0.132.0)', () {
    // `h: s ≤ t` passed where a constant takes `s ⊆ t`, beside [local].
    String passedSets(String type, String local) =>
        'theorem t(${local.isEmpty ? '' : '$local, '}s: $type, t: $type, '
        'h: s ≤ t, k: (m: s ⊆ t) → ℕ): k(h) = 0\n';

    test('beside no order that may be it', () {
      for (final type in ['Set(ℕ)', 'Finset(ℕ)']) {
        for (final local in [
          '',
          'o: LE(ℕ)',
          'o: LE(List(ℕ))',
          'o: (β: Type) → LE(List(β))',
        ]) {
          expectClean(compileOne(passedSets(type, local)));
        }
      }
    });

    test('not beside one of those sets, or a family that may be', () {
      for (final type in ['Set', 'Finset']) {
        for (final local in [
          'o: LE($type(ℕ))',
          'o: (β: Type) → LE(β)',
          'o: (β: Type) → LE($type(β))',
        ]) {
          expect(
            errorCodes(compileOne(passedSets('$type(ℕ)', local))),
            contains('PL3001'),
            reason: local,
          );
        }
      }
    });
  });

  test("a < b meets lt at the lattice of a linear order, beside a ring's "
      'instance (0.153.0)', () {
    // `[NonAssocRing R] [LinearOrder R]`, where Lean's `0 < p` is found through
    // `instDistribLatticeOfLinearOrder`.
    String passed({required String lattice, String local = 'NonAssocRing'}) =>
        '''
extern class Local(α: Type(u)) → Type(u) = $local

extern class DistribLattice(α: Type(u)) → Type(u) = DistribLattice

extern OfLinear({α: Type(u)}, i: LinearOrder(α)) → DistribLattice(α) = $lattice

extern LatticeToLT({α: Type(u)}, self: DistribLattice(α)) → LT(α) = DistribLattice.toLT

theorem t(α: Type, r: Local(α), l: LinearOrder(α), a: α, b: α, h: lt{LatticeToLT{OfLinear{l}}}(a, b), k: (m: a < b) → ℕ): k(h) = 0
''';
    const lattice = 'instDistribLatticeOfLinearOrder';
    expectClean(compileOne(passed(lattice: lattice)));
    // Not at another constant, whose order may be any.
    expect(
      errorCodes(compileOne(passed(lattice: 'Foo.lattice'))),
      contains('PL3001'),
    );
    // Nor beside a class that may have an order of its own.
    expect(
      errorCodes(compileOne(passed(lattice: lattice, local: 'Lattice'))),
      contains('PL3001'),
    );
  });

  test('two forms at other instances do not meet', () {
    expect(
      errorCodes(
        compileOne(
          passed(
            'le{PreorderToLE{p}}(a, b)',
            'le{PreorderToLE{q}}(a, b)',
            more: 'q: Preorder(α)',
          ),
        ),
      ),
      contains('PL3001'),
    );
  });
}
