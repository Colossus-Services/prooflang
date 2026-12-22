// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// A definition whose `≤` states its order instance, as imports write one
/// since 0.129.0 (`le{x}(b, a)`): the definition at two orders of one type
/// unfolds to two terms. As `b ≤ a`, which drops the order, the checker took
/// a proof of one for a proof of the other; Lean rejected it.
void main() {
  const preorderToLE = '''
extern PreorderToLE({α: Type(u_2)}, self: Preorder(α)) → LE(α) = Preorder.toLE from Mathlib.Order.Defs.PartialOrder
''';

  // `Mono` as an import writes it, and two functions of a proof: of `Mono`
  // at a given preorder, and of what it unfolds to, in plain `≤`.
  const mono =
      '''
$preorderToLE
definition Mono({α: Type(u)}, x: Preorder(α), f: α → α) → Prop: ∀ ⦃a: α⦄: ∀ ⦃b: α⦄: le{PreorderToLE{x}}(a, b) → le{PreorderToLE{x}}(f(a), f(b))

extern OfMono({α: Type}, y: Preorder(α), f: α → α, h: Mono{y}(f)) → ℕ = Foo.ofMono

extern OfPlain({α: Type}, y: Preorder(α), f: α → α, h: ∀ ⦃a: α⦄: ∀ ⦃b: α⦄: a ≤ b → f(a) ≤ f(b)) → ℕ = Foo.ofPlain
''';

  // The errors of [source]: not the warning that its theorem has no proof,
  // and all type mismatches, so a refusal below is no other error's.
  List<String> messages(String source) {
    final errors = compileOne(source).diagnostics
        .where((d) => d.severity == Severity.error)
        .toList();
    expect(errors.map((d) => d.code.id), everyElement('PL3001'));
    return [for (final d in errors) d.message];
  }

  test('at another order of the type is another proposition', () {
    final found = messages('''
definition IsTop({α: Type(u)}, x: LE(α), a: α) → Prop: ∀ b: α: le{x}(b, a)

extern OfTop({α: Type}, y: LE(α), a: α, h: IsTop{y}(a)) → ℕ = Foo.ofTop

theorem t(α: Type, x: LE(α), y: LE(α), a: α, h: IsTop{x}(a)): OfTop{y}(a, h) = 0
''');
    // Printed alike, the message says what differs: not the order dual.
    expect(
      found.single,
      contains('the two differ in an implicit or instance argument'),
    );
  });

  test('through a preorder too', () {
    expect(
      messages('''
$mono
theorem t(α: Type, x: Preorder(α), y: Preorder(α), f: α → α, h: Mono{x}(f)): OfMono{y}(f, h) = 0
'''),
      hasLength(1),
    );
  });

  test('at the same order is the same', () {
    expect(
      messages('''
$mono
theorem t(α: Type, x: Preorder(α), y: Preorder(α), f: α → α, h: Mono{x}(f)): OfMono{x}(f, h) = 0
'''),
      isEmpty,
    );
  });

  group('unfolds to the plain ≤', () {
    test('at a stated order', () {
      expect(
        messages('''
$mono
theorem t(α: Type, x: Preorder(α), f: α → α, h: Mono{x}(f)): OfPlain(f, h) = 0
'''),
        isEmpty,
      );
    });

    test('at an order left to search, the only one there is', () {
      expect(
        messages('''
$mono
theorem t(α: Type, x: Preorder(α), f: α → α, h: Mono(f)): OfPlain(f, h) = 0
'''),
        isEmpty,
      );
    });

    test('not where search could take another for the ≤', () {
      // The `LE(α)`, more recent, is the plain `≤`'s; `Mono(f)`'s is `x`'s.
      expect(
        messages('''
$mono
theorem t(α: Type, x: Preorder(α), l: LE(α), f: α → α, h: Mono(f)): OfPlain(f, h) = 0
'''),
        isNotEmpty,
      );
    });

    test('at an imported order class, the only instance there is', () {
      // `Lattice(α)`, whose ancestors the checker does not track: at a type
      // variable, nothing else provides either.
      expect(
        messages('''
$mono
extern class Lat(α: Type(u)) → Type(u) = Lattice

theorem t(α: Type, x: Lat(α), f: α → α, h: Mono(f)): OfPlain(f, h) = 0
'''),
        isEmpty,
      );
    });

    group('at a type made of others (0.130.0)', () {
      // `Mono(f)` at `α × α`, its order built from one at `α`.
      String atPair(String instances) =>
          '''
$mono
theorem t(α: Type, $instances, f: α × α → α × α, h: Mono(f)): OfPlain(f, h) = 0
''';

      test('from the only order there is', () {
        expect(messages(atPair('x: Preorder(α)')), isEmpty);
      });

      test('not where search could build it from another', () {
        // Lean's `≤` at `α × α` is `Prod.instLE` of `l`, `Mono(f)`'s of `x`.
        expect(messages(atPair('x: Preorder(α), l: LE(α)')), isNotEmpty);
      });

      test('nor where it could be built or taken as it is', () {
        expect(messages(atPair('x: Preorder(α × α), l: LE(α)')), isNotEmpty);
      });

      test('from one order at each of its types', () {
        expect(
          messages('''
$mono
theorem t(α: Type, β: Type, x: Preorder(α), y: Preorder(β), f: α × β → α × β, h: Mono(f)): OfPlain(f, h) = 0
'''),
          isEmpty,
        );
      });

      // At a family's type, its order from a family of them.
      String atFamily(String instances) =>
          '''
$mono
theorem t(ι: Type, π: ι → Type, $instances, f: ((i: ι) → π(i)) → ((i: ι) → π(i)), h: Mono(f)): OfPlain(f, h) = 0
''';

      test('from the only family of orders', () {
        expect(messages(atFamily('x: (i: ι) → Preorder(π(i))')), isEmpty);
      });

      test('not beside another family', () {
        expect(
          messages(
            atFamily('x: (i: ι) → Preorder(π(i)), l: (i: ι) → LE(π(i))'),
          ),
          isNotEmpty,
        );
      });
    });

    test('at a number type, whose instances are its own', () {
      expect(
        messages('''
$mono
theorem t(f: ℕ → ℕ, h: Mono(f)): OfPlain(f, h) = 0
'''),
        isEmpty,
      );
    });

    test('of sets, as ⊆', () {
      const ofSubset = '''
extern OfSubset({α: Type}, f: Set(α) → Set(α), h: ∀ ⦃a: Set(α)⦄: ∀ ⦃b: Set(α)⦄: a ⊆ b → f(a) ⊆ f(b)) → ℕ = Foo.ofSubset
''';
      expect(
        messages('''
$mono
$ofSubset
theorem t(α: Type, f: Set(α) → Set(α), h: Mono(f)): OfSubset(f, h) = 0
'''),
        isEmpty,
      );
      // Not at another order of the sets, stated or found by search.
      expect(
        messages('''
$mono
$ofSubset
theorem t(α: Type, x: Preorder(Set(α)), f: Set(α) → Set(α), h: Mono{x}(f)): OfSubset(f, h) = 0
'''),
        isNotEmpty,
      );
      expect(
        messages('''
$mono
$ofSubset
theorem t(α: Type, x: Preorder(Set(α)), f: Set(α) → Set(α), h: Mono(f)): OfSubset(f, h) = 0
'''),
        isNotEmpty,
      );
    });

    test('not with a later order, which only the ≤ would take', () {
      // Lean reads `h` at `x`, and the `≤` written after `l` at `l`.
      expect(
        messages('''
definition IsTop({α: Type(u)}, x: LE(α), a: α) → Prop: ∀ b: α: le{x}(b, a)

extern OfTop({α: Type}, y: LE(α), a: α, h: ∀ b: α: b ≤ a) → ℕ = Foo.ofTop

theorem t(α: Type, x: LE(α), a: α, h: IsTop(a), l: LE(α)): OfTop(a, h) = 0
'''),
        isNotEmpty,
      );
    });

    test('not at the order dual', () {
      expect(
        messages('''
$preorderToLE
extern OrderDual(α: Type(u)) → Type(u) = OrderDual unfolds to α

definition Below({α: Type(u)}, x: Preorder(α), a: α, b: α) → Prop: le{PreorderToLE{x}}(a, b)

extern OfLe({α: Type}, y: Preorder(α), a: α, b: α, h: a ≤ b) → ℕ = Foo.ofLe

theorem t(α: Type, x: Preorder(α), a: α, b: α, h: Below((a: OrderDual(α)), (b: OrderDual(α)))): OfLe(a, b, h) = 0
'''),
        isNotEmpty,
      );
    });
  });
}
