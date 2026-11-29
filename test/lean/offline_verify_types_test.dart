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
}
