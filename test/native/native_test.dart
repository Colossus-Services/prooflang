// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_check.dart';
import 'package:prooflang/src/kernel/kernel_env.dart' as k;
import 'package:prooflang/src/kernel/kernel_expr.dart' as k;
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/kernel/kernel_writer.dart';
import 'package:prooflang/src/native/native_elaborator.dart';
import 'package:prooflang/src/native/native_prover.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// Proving without Lean: ProofLang statements elaborated to kernel terms
/// (`NativeElaborator`), proved by `NativeProver`, and the proofs checked
/// by ProofLang's kernel against the `Init` snapshot.
void main() {
  late CheckedCertificate snapshot;
  setUpAll(() {
    snapshot = checkCertificate(
      File('lib/src/native/init_snapshot.plcert').readAsLinesSync(),
    );
  });

  /// The statement of theorem `t` in [source], as a kernel term.
  k.Expr statementOf(String source) {
    final c = compileOne(source);
    expectClean(c);
    final o = moduleNamed(c, 'M').obligations.single;
    return NativeElaborator().statement(o.context, o.goal);
  }

  var counter = 0;

  /// Proves [source]'s theorem natively; the kernel must then accept it.
  bool provesNatively(String source, {bool induction = false}) {
    final statement = statementOf(source);
    final proof = NativeProver(snapshot.env)
        .prove(statement, induction: induction);
    if (proof == null) return false;
    Kernel(snapshot.env).add(
      k.TheoremDecl(
        KName.parse('native_${counter++}'),
        const [],
        statement,
        proof,
      ),
    );
    return true;
  }

  group('proved and kernel-checked', () {
    for (final (name, source) in [
      ('rfl by computation', 'theorem t(n ∈ ℕ): n + 0 = n'),
      ('closed arithmetic', 'theorem t: 2 ^ 10 = 1024'),
      ('a closed inequality (decide)', 'theorem t: 7 < 2 ^ 3'),
      ('a closed negation (decide)', 'theorem t: ¬ (2 + 2 = 5)'),
      ('≠ (decide)', 'theorem t: 3 ≠ 4'),
      ('≥ (decide)', 'theorem t: 10 ≥ 3 ∧ 3 > 1'),
      ('a ≤ a', 'theorem t(n ∈ ℕ): n * 2 ≤ n * 2'),
      ('an assumption', 'theorem t(n ∈ ℕ, h: n > 5): n > 5'),
    ]) {
      test(name, () => expect(provesNatively(source), isTrue));
    }

    for (final (name, source) in [
      ('linear: n + n + n = 3 * n', 'theorem t(n ∈ ℕ): n + n + n = 3 * n'),
      ('linear ≤ over atoms', 'theorem t(a, b ∈ ℕ): a * b ≤ a * b + 2 * a'),
      ('linear <', 'theorem t(n ∈ ℕ): n < n + 1'),
      ('linear ≠', 'theorem t(n ∈ ℕ): 2 * n ≠ 2 * n + 1'),
    ]) {
      test(name, () => expect(provesNatively(source), isTrue));
    }

    test('induction uses the hypotheses before its variable', () {
      // The base case computes to `m = 7`: it needs `h`, bound before `n`
      // (and no closer proves it at the top, where linear arithmetic does
      // not use hypotheses).
      expect(
        provesNatively(
          'theorem t(m ∈ ℕ, h: m = 7, n ∈ ℕ): m + (0 + n) = 7 + n',
          induction: true,
        ),
        isTrue,
      );
    });

    test('induction: 0 + n = n', () {
      expect(
        provesNatively('theorem t(n ∈ ℕ): 0 + n = n', induction: true),
        isTrue,
      );
    });
  });

  test('a false statement is not proved', () {
    expect(provesNatively('theorem t: 2 + 2 = 5'), isFalse);
    expect(
      provesNatively('theorem t(n ∈ ℕ): n + 1 = n', induction: true),
      isFalse,
    );
  });

  test('outside the fragment: left to Lean', () {
    expect(
      () => statementOf('theorem t(x ∈ ℝ): x = x'),
      throwsA(isA<NativeUnsupported>()),
    );
  });

  test('a native certificate round-trips through the writer', () {
    // The snapshot, written back and re-read, is accepted again.
    final lines = writeCertificate(snapshot.env.decls.toList(), snapshot.roots);
    final again = checkCertificate(lines);
    expect(again.env.length, snapshot.env.length);
  });
}
