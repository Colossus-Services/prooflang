// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// A number as an element of a ring, `(n: R)`, and a matrix's entry,
/// `M(i, j)` (since 0.136.0): the generated Lean means what ProofLang
/// reads, and offline verification links each by hash.
void main() {
  final f = OfflineFixture();

  group('offline verification, casts and matrices', skip: f.skip, () {
    f.certifiedProject('''
module Off

theorem atRing(R: Type(u), i: Ring(R), m: ℕ, n: ℕ): ((m + n: ℕ): R) = (m: R) + (n: R)
proof atRing: by: exact Nat.cast_add m n

theorem fromIntegers(R: Type(u), i: Ring(R), z: ℤ): ((-z: ℤ): R) = -(z: R)
proof fromIntegers: by: exact Int.cast_neg z

theorem ofNumeral(R: Type(u), i: Ring(R)): ((3: ℕ): R) = (3: R)
proof ofNumeral: by: exact Nat.cast_ofNat

theorem ofNumeralReal(x ∈ ℝ, h: x = ((3: ℕ): ℝ)): x = 3
proof ofNumeralReal: by: exact h.trans Nat.cast_ofNat

theorem ofMaximum: ((max(2, 3) - 5: ℕ): ℝ) = 0
proof ofMaximum: by: exact Nat.cast_zero

theorem ofPower(R: Type(u), i: Ring(R), n: ℕ): ((2 ^ n: ℕ): R) = (2: R) ^ n
proof ofPower: by: exact (Nat.cast_pow 2 n).trans (congrArg (fun x => x ^ n) Nat.cast_ofNat)

theorem atMatrix(ι: Type(u), R: Type(v), d: DecidableEq(ι), f: Fintype(ι), i: CommRing(R), n: ℕ, a: ι): (n: Matrix(ι, ι, R))(a, a) = (n: R)
proof atMatrix: by: exact Matrix.diagonal_apply_eq _ a

theorem atFunction(ι: Type(u), R: Type(v), i: Ring(R), n: ℕ, a: ι): (n: ι → R)(a) = (n: R)
proof atFunction: by: exact rfl

theorem entry(m: Type(u), n: Type(v), α: Type(w), M: Matrix(m, n, α), i: m, j: n): transpose(M)(j, i) = M(i, j)
proof entry: by: exact rfl

theorem determinant(n: Type(u), R: Type(v), d: DecidableEq(n), f: Fintype(n), i: CommRing(R), M: Matrix(n, n, R)): det(transpose(M)) = det(M)
proof determinant: by: exact Matrix.det_transpose M
''', 10);

    test('are linked by hash', () async {
      final r = await f.offlineRecords(f.tmp.path);
      for (final name in [
        'atRing',
        'fromIntegers',
        'ofNumeral',
        // To Lean `(↑3 : ℝ)` is the numeral 3 of ℝ, no cast.
        'ofNumeralReal',
        // …and `(↑(max 2 3 - 5) : ℝ)` would be -2.
        'ofMaximum',
        'ofPower',
        'atMatrix',
        'atFunction',
        'entry',
        'determinant',
      ]) {
        expect(r[name]!['link'], 'hash', reason: '${r[name]}');
        expect(r[name]!['status'], 'verified', reason: '${r[name]}');
      }
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
