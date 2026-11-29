// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'dart:io';

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// Strict offline verification of a project's structures, laws and
/// instance laws (Lean-made certificate): the structure, its constructor
/// and projections link to ProofLang's native compilation by digest,
/// definitions over it convert back through their field accesses, a law
/// links as a definition proved equal to ProofLang's, and an instance law
/// links by hash. A certificate whose projection was tampered with does
/// not.
void main() {
  final f = OfflineFixture();

  const source = '''
module Off

structure Pair:
    x: ℕ
    y: ℕ

definition total(p: Pair) → ℕ: p.x + p.y

theorem x_is_x(p ∈ Pair): p.x = p.x
proof x_is_x: by: rfl

theorem total_le(p ∈ Pair): p.x ≤ total(p)
proof total_le: by: unfold total; omega

law commutative(α: Type, op: α → α → α):
    ∀ a, b ∈ α: op(a, b) = op(b, a)

structure Magma:
    carrier: Type
    op: carrier → carrier → carrier
    laws:
        commutative(carrier, op)

instance NatAddMagma: Magma:
    carrier := ℕ
    op := λ a, b ↦ a + b
    laws:
        commutative: by: exact Nat.add_comm

structure Fn:
    f: ℕ → ℕ

theorem fn_app(s ∈ Fn): s.f(0) = s.f(0)
proof fn_app: by: rfl

class Pointed(α: Type):
    point: α

theorem point_refl(α: Type, inst: Pointed(α), a ∈ α): a = point → point = a
proof point_refl: by: intro h; exact h.symm
''';

  group('structures, laws and instance laws', skip: f.skip, () {
    f.certifiedProject(source, 5);

    test('link strictly, by hash', () async {
      final r = await f.offlineRecords(f.tmp.path);
      // `fn_app` applies a function-valued field: Lean's over-applied
      // projection `Fn.f s 0` converts to `s.f(0)`.
      for (final t in ['x_is_x', 'total_le', 'commutative', 'fn_app']) {
        expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
        expect(r[t]!['link'], 'hash', reason: t);
      }
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a class field is not taken for a field access', () async {
      // ProofLang elaborates `point` as the class's constant, not as a
      // projection: the statement must not convert to another meaning (a
      // hard failure). Classes are not linked yet, so it is unlinked:
      // refused strictly, accepted with --trust-elaboration.
      final strict = await f.offlineRecords(f.tmp.path);
      expect(strict['point_refl']!['status'], 'failed');
      expect(strict['point_refl']!['reason'], contains('not fully linked'));
      final trusted = await f.offlineRecords(f.tmp.path, trust: true);
      expect(trusted['point_refl']!['status'], 'verified');
      expect(trusted['point_refl']!['link'], 'source');
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a tampered projection is not linked', () async {
      // `Off.Pair.x := λ self, self.1` → `self.2`: still well typed (both
      // fields are ℕ), and `x_is_x`'s proof still checks, but `Pair.x` is
      // no longer ProofLang's projection.
      final cert = File(
        '${f.tmp.path}/generated/certificate/certificate.plcert',
      );
      final lines = cert.readAsLinesSync();
      String nameId(String parent, String component) => lines
          .firstWhere((l) => l == 'N ${l.split(' ')[1]} $parent s "$component"')
          .split(' ')[1];
      final pair = nameId(nameId('0', 'Off'), 'Pair');
      final x = nameId(pair, 'x');
      // `D DEF name type value …`; its value is `l … (j <Pair> 0 <self>)`.
      final def = lines.firstWhere((l) => l.startsWith('D DEF $x '));
      final lam = lines.firstWhere(
        (l) => l.startsWith('E ${def.split(' ')[4]} l '),
      );
      final body = lam.split(' ')[6];
      final proj = lines.indexWhere((l) => l.startsWith('E $body j $pair 0 '));
      expect(proj, isNonNegative, reason: 'the projection body');
      final parts = lines[proj].split(' ')..[4] = '1';
      lines[proj] = parts.join(' ');
      cert.writeAsStringSync('${lines.join('\n')}\n');

      final r = await f.offlineRecords(f.tmp.path);
      expect(r['x_is_x']!['status'], 'failed', reason: '${r['x_is_x']}');
      expect(r['x_is_x']!['reason'], contains('Off.Pair'));
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
