// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// Strict offline verification of the project's harder types (Lean-made
/// certificate): a class, a structure extending another, mutual, indexed
/// and nested inductive types. Each links to ProofLang's native
/// compilation by digest, so a theorem over it is linked by hash.
void main() {
  final f = OfflineFixture();

  const source = '''
module Off

class Pointed(α: Type):
    point: α

theorem point_refl(α: Type, inst: Pointed(α), a ∈ α): a = point → point = a
proof point_refl: by: intro h; exact h.symm

class Named(α: Type) extends Pointed(α):
    other: α

theorem named_refl(α: Type, inst: Named(α), a ∈ α): a = other → other = a
proof named_refl: by: intro h; exact h.symm

structure Base:
    x: ℕ

structure Ext extends Base:
    y: ℕ

theorem ext_fields(e ∈ Ext): e.x + e.y = e.x + e.y
proof ext_fields: by: rfl

mutual inductive Even:
    ezero
    esucc(o: Odd)

mutual inductive Odd:
    osucc(e: Even)

theorem even_zero: ezero = ezero
proof even_zero: by: rfl

inductive Vec(α: Type) → ℕ → Type:
    vnil → Vec(α, 0)
    vcons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)

theorem vec_refl(v: Vec(ℕ, 1)): v = v
proof vec_refl: by: rfl

inductive Rose:
    node(children: List(Rose))

theorem rose_refl(r ∈ Rose): r = r
proof rose_refl: by: rfl
''';

  group('classes, parents, mutual, indexed and nested types', skip: f.skip, () {
    f.certifiedProject(source, 6);

    for (final t in [
      'point_refl',
      'named_refl',
      'ext_fields',
      'even_zero',
      'vec_refl',
      'rose_refl',
    ]) {
      test('$t links strictly, by hash', () async {
        final r = await f.offlineRecords(f.tmp.path);
        expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
        expect(r[t]!['link'], 'hash', reason: t);
      }, timeout: const Timeout(Duration(minutes: 10)));
    }
  });

  // Since 0.62.0: definitions over a nested type linked by proof, each in
  // a shape the linker must read right.
  const nestedDefinitions = '''
module Off

inductive Rose(α: Type):
    node(label: α, kids: List(Rose(α)))

-- A mutual pair whose results are functions: its shared parameters are
-- counted from the values' λs, not the types' arrows.
mutual definition shift(r: Rose(ℕ)) → ℕ → ℕ:
    match r:
        node(x, ks) ↦ shifts(ks)

mutual definition shifts(ks: List(Rose(ℕ))) → ℕ → ℕ:
    match ks:
        nil ↦ λ k ∈ ℕ ↦ k + 1
        cons(r, rest) ↦ shifts(rest)

theorem shift_leaf(x, k ∈ ℕ): shift(node(x, nil))(k) = k + 1
proof shift_leaf: strategy automatic

-- A match that does not recurse: by cases.
definition root(α: Type, r: Rose(α)) → α:
    match r:
        node(x, _) ↦ x

theorem root_leaf(x ∈ ℕ): root(ℕ, node(x, nil)) = x
proof root_leaf: strategy automatic

-- A pair generic in the labels, only one member of which Lean's
-- compilation of the theorem mentions: both are in the certificate.
mutual definition count(α: Type, r: Rose(α)) → ℕ:
    match r:
        node(_, ks) ↦ counts(α, ks) + 1

mutual definition counts(α: Type, ks: List(Rose(α))) → ℕ:
    match ks:
        nil ↦ 0
        cons(r, rest) ↦ count(α, r) + counts(α, rest)

theorem count_leaf(x ∈ ℕ): count(ℕ, node(x, nil)) = 1
proof count_leaf: strategy automatic
''';

  group('definitions over a nested type (0.62.0)', skip: f.skip, () {
    f.certifiedProject(nestedDefinitions, 3);

    for (final t in ['shift_leaf', 'root_leaf', 'count_leaf']) {
      test('$t links strictly', () async {
        final r = await f.offlineRecords(f.tmp.path);
        expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
      }, timeout: const Timeout(Duration(minutes: 10)));
    }
  });
}
