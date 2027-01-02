// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// `∈` through Mathlib's `SetLike` (since 0.135.0): at a type with an
/// instance of it in scope, and at the types of subobjects Mathlib gives a
/// global one (`Subgroup`, `Submodule`). And `x ∈ ↑s`, the coercion to a
/// set, read as `x ∈ s`. `test/lean/offline_verify_membership_test.dart`
/// checks with Lean that it means the same.
void main() {
  const setLike = '''
extern class SetLike(A: Type(u_1), B: outParam(Type(u_2))) → Sort(max(u_1 + 1, u_2 + 1)) = SetLike

extern SetLikeCoe({A: Type(u_1)}, {B: outParam(Type(u_2))}, self: SetLike(A, B), a: A) → Set(B) = SetLike.coe

''';
  const subgroup =
      'extern Subgroup(G: Type(u), a: Group(G)) → Type(u) = Subgroup\n';

  group('∈ at a type with a SetLike instance in scope', () {
    test('reads its elements\' type, bounded and negated too', () {
      expectClean(
        compileOne('''
${setLike}theorem t(S: Type, G: Type, i: SetLike(S, G), K: S, L: S, x: G, h: x ∉ K, k: ∀ y ∈ K: y ∈ L): x ∉ K ∧ (∃ y: G: y ∈ L ∨ y = x)
'''),
      );
    });

    test('however the instance is bound', () {
      // `InvMemClass.inv_mem`'s own `∀ {x: SetLike(S, G)}`, an instance to
      // Lean as any local of a class type is.
      expectClean(
        compileOne('''
${setLike}theorem t(S: Type, G: Type): ∀ {i: SetLike(S, G)}: ∀ K: S: ∀ x: G: x ∈ K → x ∈ K
'''),
      );
    });

    test("after a list's own, which Lean's search takes first", () {
      // `SetLike.instMembership` has priority 100.
      expectClean(
        compileOne('''
${setLike}theorem t(α: Type, β: Type, i: SetLike(List(α), β), l: List(α), x: α): x ∈ l
'''),
      );
      expect(
        errorCodes(
          compileOne('''
${setLike}theorem t(α: Type, β: Type, i: SetLike(List(α), β), l: List(α), x: β): x ∈ l
'''),
        ),
        contains('PL3001'),
      );
    });

    test('checks the element against it', () {
      final c = compileOne('''
${setLike}theorem t(S: Type, G: Type, i: SetLike(S, G), K: S, x: S): x ∈ K
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('not at another type, nor for another class of that shape', () {
      expect(
        errorCodes(
          compileOne('''
${setLike}theorem t(S: Type, T: Type, G: Type, i: SetLike(S, G), K: T, x: G): x ∈ K
'''),
        ),
        contains('PL3010'),
      );
      expect(
        errorCodes(
          compileOne('''
extern class Other(A: Type, B: Type) → Type = Other
theorem t(S: Type, G: Type, i: Other(S, G), K: S, x: G): x ∈ K
'''),
        ),
        contains('PL3010'),
      );
    });

    test('gives no ∪, ∩, ⊆ or \\', () {
      for (final statement in [
        '(K ∪ K) = K',
        '(K ∩ K) = K',
        'K ⊆ K',
        '(K \\ K) = K',
      ]) {
        expect(
          errorCodes(
            compileOne(
              '${setLike}theorem t(S: Type, G: Type, i: SetLike(S, G), K: S): '
              '$statement\n',
            ),
          ),
          contains('PL3010'),
          reason: statement,
        );
      }
    });
  });

  group("∈ at Mathlib's types of subobjects", () {
    test('a subgroup, in every position', () {
      expectClean(
        compileOne('''
${subgroup}theorem t(G: Type, i: Group(G), H: Subgroup(G), K: Subgroup(G), x: G, h: x ∈ H, k: ∀ y ∈ H: y ∈ K): x ∉ H ∨ (∃ y ∈ K: y = x)
'''),
      );
    });

    test('a submodule, whose elements are of its second argument', () {
      const submodule =
          'extern Submodule(R: Type, M: Type) → Type = Submodule\n';
      expectClean(
        compileOne(
          '${submodule}theorem t(R: Type, M: Type, N: Submodule(R, M), '
          'm: M): m ∈ N → m ∈ N\n',
        ),
      );
      expect(
        errorCodes(
          compileOne(
            '${submodule}theorem t(R: Type, M: Type, N: Submodule(R, M), '
            'r: R): r ∈ N\n',
          ),
        ),
        contains('PL3001'),
      );
    });

    test('an affine subspace, whose elements are points (0.146.0)', () {
      // Lean's `AffineSubspace (k) {V} (P)`: its vectors are implicit.
      const affine =
          'extern AffineSubspace(k: Type, {V: Type}, P: Type, a: AddCommGroup(V)) → '
          'Type = AffineSubspace\n';
      String member(String x) =>
          '${affine}theorem t(k: Type, V: Type, P: Type, a: AddCommGroup(V), '
          's: AffineSubspace(k){V := V}(P), v: V, p: P): $x ∈ s → $x ∈ s\n';
      expectClean(compileOne(member('p')));
      expect(errorCodes(compileOne(member('v'))), contains('PL3001'));
    });

    test('every other type of Mathlib with a ∈ of its own (0.151.0)', () {
      // The element type is each one's first argument, but as given.
      for (final (type, element) in [
        ('Part', 'A'),
        ("Stream'.Seq", 'A'),
        ('NonemptyInterval', 'A'),
        ('ConvexBody', 'A'),
        ('Ultrafilter', 'Set(A)'),
        ('GroupFilterBasis', 'Set(A)'),
      ]) {
        final extern = 'extern C(A: Type) → Type = $type\n';
        expectClean(
          compileOne(
            '${extern}theorem t(A: Type, c: C(A), x: $element): x ∈ c → x ∈ c\n',
          ),
        );
        expect(
          errorCodes(
            compileOne('${extern}theorem t(A: Type, c: C(A)): c ∈ c\n'),
          ),
          contains('PL3001'),
          reason: type,
        );
      }
      // `LieIdeal R L`, an abbreviation, whose elements are of `L`.
      expectClean(
        compileOne(
          'extern Ideal(R: Type, L: Type) → Type = LieIdeal\n'
          'theorem t(R: Type, L: Type, I: Ideal(R, L), x: L): x ∈ I → x ∈ I\n',
        ),
      );
    });

    test('one whose elements are of a type built of its arguments (0.159.0)', () {
      // A Young diagram's cells, a congruence's pairs, a complex's faces.
      for (final (extern, type, element) in [
        ('extern C → Type = YoungDiagram', 'C', 'ℕ × ℕ'),
        ('extern C(A: Type, m: Mul(A)) → Type = Con', 'C(A)', 'A × A'),
        (
          'extern C(A: Type) → Type = AbstractSimplicialComplex',
          'C(A)',
          'Finset(A)',
        ),
      ]) {
        String theorem(String member) =>
            'extern class Mul(A: Type) → Type = Mul\n$extern\n'
            'theorem t(A: Type, m: Mul(A), c: $type, x: $member, y: A): '
            'x ∈ c → x ∈ c\n';
        expectClean(compileOne(theorem(element)));
        expect(
          errorCodes(compileOne(theorem('A'))),
          contains('PL3001'),
          reason: type,
        );
      }
      // A structure groupoid's partial homeomorphisms, which the module names.
      const groupoid =
          'extern class Space(X: Type) → Type = TopologicalSpace\n'
          'extern Partial(X: Type, Y: Type, a: Space(X), b: Space(Y)) → Type = '
          'OpenPartialHomeomorph\n'
          'extern Groupoid(H: Type, a: Space(H)) → Type = StructureGroupoid\n';
      String member(String type) =>
          '${groupoid}theorem t(H: Type, M: Type, a: Space(H), b: Space(M), '
          'G: Groupoid(H), e: $type): e ∈ G → e ∈ G\n';
      expectClean(compileOne(member('Partial(H, H)')));
      expect(
        errorCodes(compileOne(member('Partial(M, H)'))),
        contains('PL3001'),
      );
    });

    test('one whose elements are of its own type (0.153.0)', () {
      // The members of a `ZFSet` are `ZFSet`s.
      const zfSet = 'extern Z → Type = ZFSet\n';
      expectClean(
        compileOne('${zfSet}theorem t(a: Z, b: Z, h: ∀ x ∈ a: x ∈ b): a ∈ b\n'),
      );
      expect(
        errorCodes(
          compileOne('${zfSet}theorem t(A: Type, a: A, b: Z): a ∈ b\n'),
        ),
        contains('PL3001'),
      );
    });

    test('a box, and a partition of one, whose elements are of the type of '
        'its argument (0.153.0)', () {
      const partition =
          'extern Box(ι: Type) → Type = BoxIntegral.Box\n'
          'extern Partition({ι: Type}, I: Box(ι)) → Type = '
          'BoxIntegral.Prepartition\n';
      String theorem(String statement) =>
          '${partition}theorem t(ι: Type, I: Box(ι), J: Box(ι), '
          'π: Partition(I), x: ι → ℝ, y: ι): $statement\n';
      expectClean(compileOne(theorem('∀ K ∈ π: x ∈ K')));
      expectClean(compileOne(theorem('J ∈ π → x ∈ J')));
      for (final wrong in ['x ∈ π', 'J ∈ I', 'y ∈ I']) {
        expect(
          errorCodes(compileOne(theorem(wrong))),
          contains('PL3001'),
          reason: wrong,
        );
      }
    });

    test('one read by what it unfolds to, as the opens of a scheme '
        '(0.151.0)', () {
      String member(String x) =>
          'extern Points(X: Type) → Type = Foo.Points\n'
          'extern Opens(A: Type) → Type = TopologicalSpace.Opens\n'
          'extern SchemeOpens(X: Type) → Type = '
          'AlgebraicGeometry.Scheme.Opens unfolds to Opens(Points(X))\n'
          'theorem t(X: Type, U: SchemeOpens(X), x: X, p: Points(X)): '
          '$x ∈ U → $x ∈ U\n';
      expectClean(compileOne(member('p')));
      expect(errorCodes(compileOne(member('x'))), contains('PL3001'));
    });

    test('a first-order theory, a set of sentences (0.151.0)', () {
      expectClean(
        compileOne(
          'extern Sentence(L: Type) → Type = FirstOrder.Language.Sentence\n'
          'extern Theory(L: Type) → Type = FirstOrder.Language.Theory '
          'unfolds to Set(Sentence(L))\n'
          'theorem t(L: Type, T: Theory(L), U: Theory(L), x: Sentence(L), '
          'h: T ⊆ U): x ∈ T → x ∈ T ∪ U\n',
        ),
      );
    });

    test('a subspace, an abbreviation of a submodule (0.145.0)', () {
      expectClean(
        compileOne(
          'extern Subspace(K: Type, V: Type) → Type = Subspace\n'
          'theorem t(K: Type, V: Type, W: Subspace(K, V), v: V): '
          'v ∈ W → v ∈ W\n',
        ),
      );
    });

    test("an order's ideal, filter, flag or cofinal set, and a graph's "
        'component (0.143.0)', () {
      for (final type in [
        'Order.Ideal',
        'Order.PFilter',
        'Order.Cofinal',
        'Flag',
      ]) {
        final extern = 'extern C(P: Type, a: LE(P)) → Type = $type\n';
        expectClean(
          compileOne(
            '${extern}theorem t(P: Type, i: LE(P), I: C(P), x: P): '
            'x ∈ I → x ∈ I\n',
          ),
        );
      }
      const component =
          'extern Graph(V: Type) → Type = SimpleGraph\n'
          'extern Component({V: Type}, G: Graph(V)) → Type = '
          'SimpleGraph.ConnectedComponent\n';
      expectClean(
        compileOne(
          '${component}theorem t(V: Type, G: Graph(V), C: Component(G), '
          'v: V): v ∈ C → v ∈ C\n',
        ),
      );
      // Its elements are vertices.
      expect(
        errorCodes(
          compileOne(
            '${component}theorem t(V: Type, G: Graph(V), C: Component(G)): '
            'G ∈ C\n',
          ),
        ),
        contains('PL3001'),
      );
    });

    test('a subalgebra and the like, by the position of their elements '
        '(0.138.0)', () {
      for (final type in [
        'Subalgebra',
        'NonUnitalSubalgebra',
        'IntermediateField',
        'SubMulAction',
        // Since 0.148.0.
        'SubAddAction',
        'ConvexCone',
        'LieSubalgebra',
        'NonUnitalStarSubalgebra',
      ]) {
        final extern = 'extern $type(R: Type, A: Type) → Type = $type\n';
        expectClean(
          compileOne(
            '${extern}theorem t(R: Type, A: Type, S: $type(R, A), '
            'a: A): a ∈ S → a ∈ S\n',
          ),
        );
        expect(
          errorCodes(
            compileOne(
              '${extern}theorem t(R: Type, A: Type, S: $type(R, A), r: R): '
              'r ∈ S\n',
            ),
          ),
          contains('PL3001'),
          reason: type,
        );
      }
    });

    test(
      'compact sets, open subgroups, sublattices and the like (0.148.0)',
      () {
        for (final leanName in [
          'TopologicalSpace.Compacts',
          'TopologicalSpace.NonemptyCompacts',
          'TopologicalSpace.PositiveCompacts',
          'TopologicalSpace.CompactOpens',
          'TopologicalSpace.Clopens',
          'TopologicalSpace.IrreducibleCloseds',
          'OpenSubgroup',
          'OpenAddSubgroup',
          'OpenNormalSubgroup',
          'ClosedSubgroup',
          'Sublattice',
          'CompleteSublattice',
          'BooleanSubalgebra',
          'ValuationSubring',
        ]) {
          String membership(String element) =>
              'extern C(X: Type) → Type = $leanName\n'
              'theorem t(X: Type, Y: Type, K: C(X), x: X, y: Y): '
              '$element ∈ K → $element ∈ K\n';
          expectClean(compileOne(membership('x')));
          expect(
            errorCodes(compileOne(membership('y'))),
            contains('PL3001'),
            reason: leanName,
          );
        }
        // `LieSubmodule R L M`'s elements are of its third argument.
        expectClean(
          compileOne(
            'extern N(R: Type, L: Type, M: Type) → Type = LieSubmodule\n'
            'theorem t(R: Type, L: Type, M: Type, K: N(R, L, M), m: M): '
            'm ∈ K → m ∈ K\n',
          ),
        );
      },
    );

    test('has no ∪, which Lean has not', () {
      final c = compileOne(
        '${subgroup}theorem t(G: Type, i: Group(G), H: Subgroup(G)): '
        '(H ∪ H) = H\n',
      );
      expect(errorCodes(c), contains('PL3010'));
    });

    test('is told by the Lean name', () {
      final c = compileOne('''
extern Subgroup(G: Type) → Type = My.Subgroup
theorem t(G: Type, H: Subgroup(G), x: G): x ∈ H
''');
      expect(errorCodes(c), contains('PL3010'));
    });
  });

  group('x ∈ ↑s is x ∈ s', () {
    /// A theorem passing a proof of [given] where one of [expected] is
    /// needed, with a `SetLike` type `S`, `K: S`, and `s: Finset(G)`.
    String passing(String given, String expected) =>
        '''
${setLike}theorem t(S: Type, G: Type, i: SetLike(S, G), K: S, s: Finset(G), a: G, b: G, h: $given, g: (m: $expected) → ℕ): g(h) = 0
''';

    test('either way, at a local instance and at a finite set', () {
      for (final collection in ['K', 's']) {
        final coerced = 'a ∈ (SetLikeCoe($collection): Set(G))';
        expectClean(compileOne(passing(coerced, 'a ∈ $collection')));
        expectClean(compileOne(passing('a ∈ $collection', coerced)));
        expectClean(
          compileOne(
            passing('a ∉ (SetLikeCoe($collection): Set(G))', 'a ∉ $collection'),
          ),
        );
      }
    });

    test('not of another element, nor of another collection', () {
      for (final expected in ['b ∈ s', 'a ∈ K']) {
        final c = compileOne(passing('a ∈ (SetLikeCoe(s): Set(G))', expected));
        expect(errorCodes(c), contains('PL3001'), reason: expected);
      }
    });

    test('an unknown finite set is s, not the set ↑s', () {
      // `Finset.mem_cons_of_mem`'s `{s: Finset(α)}`: `?s := ↑s` made
      // `grow(hx)` a proof about a set where a finite set is needed.
      expectClean(
        compileOne('''
${setLike}extern Grown({α: Type}, s: Finset(α)) → Finset(α) = Grown

theorem t(α: Type, s: Finset(α), a: α, grow: ∀ {u: Finset(α)}: ∀ {b: α}: b ∈ u → b ∈ Grown(u), h: a ∈ (SetLikeCoe(s): Set(α)), g: (m: a ∈ Grown(s)) → ℕ): g(grow(h)) = 0
'''),
      );
    });

    test('nor where it is ∉, or bounds a quantifier', () {
      const grown =
          'extern Grown({α: Type}, s: Finset(α)) → Finset(α) = Grown\n\n';
      expectClean(
        compileOne('''
$setLike${grown}theorem t(α: Type, s: Finset(α), a: α, grow: ∀ {u: Finset(α)}: ∀ {b: α}: b ∉ u → b ∉ Grown(u), h: a ∉ (SetLikeCoe(s): Set(α)), g: (m: a ∉ Grown(s)) → ℕ): g(grow(h)) = 0
'''),
      );
      for (final (quantifier, body) in [('∀', 'p(b)'), ('∃', 'p(b)')]) {
        expectClean(
          compileOne('''
$setLike${grown}theorem t(α: Type, s: Finset(α), p: α → Prop, grow: ∀ {u: Finset(α)}: ($quantifier b ∈ u: $body) → ($quantifier b ∈ Grown(u): $body), h: $quantifier b ∈ (SetLikeCoe(s): Set(α)): $body, g: (m: $quantifier b ∈ Grown(s): $body) → ℕ): g(grow(h)) = 0
'''),
        );
      }
    });

    test('nor at a type variable with a SetLike instance', () {
      expectClean(
        compileOne('''
${setLike}theorem t(S: Type, G: Type, i: SetLike(S, G), K: S, a: G, f: S → S, grow: ∀ {u: S}: ∀ {b: G}: b ∈ u → b ∈ f(u), h: a ∈ (SetLikeCoe(K): Set(G)), g: (m: a ∈ f(K)) → ℕ): g(grow(h)) = 0
'''),
      );
    });

    test('not beside another instance that may give ∈', () {
      // `a ∈ K` is then at the local `Membership`, or at either `SetLike`,
      // which `↑K` need not be at: Lean rejects the proof.
      const membership =
          'extern class Membership(α: outParam(Type), γ: Type) → Type = '
          'Membership\n\n';
      for (final other in [
        'm: Membership(G, S)',
        'm: (T: Type) → Membership(G, T)',
        'm: SetLike(S, G)',
      ]) {
        final c = compileOne('''
$setLike${membership}theorem t(S: Type, G: Type, i: SetLike(S, G), $other, K: S, a: G, h: a ∈ (SetLikeCoe(K): Set(G)), g: (m: a ∈ K) → ℕ): g(h) = 0
''');
        expect(errorCodes(c), contains('PL3001'), reason: other);
      }
      // Through a synonym, on either side.
      expect(
        errorCodes(
          compileOne('''
$setLike${membership}extern Syn(S: Type) → Type = Syn unfolds to S
theorem t(S: Type, G: Type, i: SetLike(S, G), m: Membership(G, Syn(S)), K: S, a: G, h: a ∈ (SetLikeCoe(K): Set(G)), g: (m: a ∈ K) → ℕ): g(h) = 0
'''),
        ),
        contains('PL3001'),
      );
      // Bound inside the propositions compared.
      expect(
        errorCodes(
          compileOne('''
$setLike${membership}theorem t(S: Type, G: Type, i: SetLike(S, G), K: S, a: G, h: ∀ {m: Membership(G, S)}: a ∈ (SetLikeCoe(K): Set(G)), g: (m: ∀ {m: Membership(G, S)}: a ∈ K) → ℕ): g(h) = 0
'''),
        ),
        contains('PL3001'),
      );
      // One local `SetLike` at a type with a global one: `h`'s `↑s` was
      // written before it.
      expect(
        errorCodes(
          compileOne('''
${setLike}theorem t(α: Type, s: Finset(α), a: α, h: a ∈ (SetLikeCoe(s): Set(α)), j: SetLike(Finset(α), α), g: (m: a ∈ s) → ℕ): g(h) = 0
'''),
        ),
        contains('PL3001'),
      );
      // One at another type gives nothing here.
      expectClean(
        compileOne('''
$setLike${membership}theorem t(S: Type, T: Type, G: Type, i: SetLike(S, G), j: SetLike(T, G), n: Membership(G, T), K: S, a: G, h: a ∈ (SetLikeCoe(K): Set(G)), g: (m: a ∈ K) → ℕ): g(h) = 0
'''),
      );
    });

    test('where it bounds a quantifier, against s itself', () {
      for (final quantifier in ['∀', '∃']) {
        for (final (given, expected) in [
          ('(SetLikeCoe(s): Set(α))', 's'),
          ('s', '(SetLikeCoe(s): Set(α))'),
        ]) {
          expectClean(
            compileOne('''
${setLike}theorem t(α: Type, s: Finset(α), p: α → Prop, h: $quantifier b ∈ $given: p(b), g: (m: $quantifier b ∈ $expected: p(b)) → ℕ): g(h) = 0
'''),
          );
        }
      }
      expect(
        errorCodes(
          compileOne('''
${setLike}theorem t(α: Type, s: Finset(α), u: Finset(α), p: α → Prop, h: ∀ b ∈ (SetLikeCoe(s): Set(α)): p(b), g: (m: ∀ b ∈ u: p(b)) → ℕ): g(h) = 0
'''),
        ),
        contains('PL3001'),
      );
    });

    test('an unknown set still is ↑s', () {
      expectClean(
        compileOne('''
${setLike}theorem t(α: Type, s: Finset(α), a: α, keep: ∀ {u: Set(α)}: ∀ {b: α}: b ∈ u → b ∈ u, h: a ∈ (SetLikeCoe(s): Set(α)), g: (m: a ∈ (SetLikeCoe(s): Set(α))) → ℕ): g(keep(h)) = 0
'''),
      );
    });
  });
}
