// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/kernel/kernel_env.dart';
import 'package:prooflang/src/kernel/kernel_expr.dart';
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/native/native_library.dart';
import 'package:test/test.dart';

import 'native_support.dart';

/// The native library index of `strategy search` (since 0.50.0): the
/// snapshot's theorems by the shape of their conclusion.
void main() {
  late NativeModule m;
  setUpAll(() {
    m = NativeModule('''
theorem totient(p ∈ ℕ, hp: Prime(p)): φ(p) = p - 1
theorem two_le(p ∈ ℕ, hp: Prime(p)): p ≥ 2
theorem symm(a, b ∈ ℕ, h: Coprime(a, b)): Coprime(b, a)
theorem bare(a, b ∈ ℕ): Coprime(b, a)
''', mathlib: true);
  });

  /// The goal of theorem [name] (under its binders) and the heads of its
  /// binders' types (`_librarySearch` takes the hypotheses' only; a
  /// variable's `Nat` changes nothing here).
  (Expr, Set<String>) goalOf(String name) {
    var (statement, count) = m.statements[name]!;
    final heads = <String>{};
    for (var i = 0; i < count && statement is Pi; i++) {
      final (h, _) = appSpine(statement.type);
      if (h is Const) heads.add('${h.name}');
      statement = statement.body;
    }
    return (statement, heads);
  }

  List<String> offered(String name) {
    final (goal, heads) = goalOf(name);
    return [for (final l in m.prover.library.candidates(goal, heads)) l.text];
  }

  test('a conclusion by its relation and the heads of its sides', () {
    expect(offered('totient'), contains('apply @_root_.Nat.totient_prime'));
  });

  test('≥ is keyed as the ≤ it unfolds to', () {
    final (goal, _) = goalOf('two_le');
    final (relation, left, right) = NativeLemmaLibrary.keyOf(goal)!;
    expect(relation, 'LE.le/4');
    expect(left, 'OfNat.ofNat');
    expect(right, isNull);
    expect(offered('two_le'), contains('apply @_root_.Nat.Prime.two_le'));
  });

  test('a conclusion of variables only, offered by its premises', () {
    // `Coprime(b, a)` from `h: Coprime(a, b)`: `Nat.coprime_comm`'s
    // direction (or `Nat.Coprime.symm`), whose premise the hypothesis has.
    expect(
      offered('symm'),
      anyOf(
        contains('apply Iff.mp _root_.Nat.coprime_comm'),
        contains('apply @_root_.Nat.Coprime.symm'),
      ),
    );
    // Without that hypothesis, nothing of the kind is offered (an `↔`'s
    // direction takes its other side as its premise).
    expect(
      offered(
        'bare',
      ).where((t) => t.contains('Coprime.symm') || t.contains('coprime_comm')),
      isEmpty,
    );
  });

  test('the ℝ facts of NativeReal.lean are not offered (Lean has none)', () {
    for (final name in ['totient', 'two_le', 'symm']) {
      expect(offered(name).where((t) => t.contains('ProofLang.')), isEmpty);
    }
  });

  test('internal names are never offered, as by exact?', () {
    for (final name in ['totient', 'two_le', 'symm']) {
      for (final text in offered(name)) {
        final lemma = text.split(' ').last.replaceFirst('@', '');
        expect(
          lemma.split('.').any((c) => c.startsWith('_') && c != '_root_'),
          isFalse,
          reason: text,
        );
      }
    }
  });

  test('a theorem proved after the first search is offered next', () {
    // `M.my_totient`, added once the index exists (a project theorem
    // proved later in the build): the next search indexes it.
    final (statement, _) = m.statements['totient']!;
    final (goal, heads) = goalOf('totient');
    m.prover.library.candidates(goal, heads);
    final p = statement as Pi;
    final hp = p.body as Pi;
    final proof = Lam(
      p.name,
      p.type,
      Lam(
        hp.name,
        hp.type,
        mkApp(Const(KName.parse('Nat.totient_prime'), const []), [
          BVar(1),
          BVar(0),
        ]),
      ),
    );
    m.kernel.add(
      TheoremDecl(KName.parse('M.my_totient'), const [], statement, proof),
    );
    expect(offered('totient'), contains('apply @_root_.M.my_totient'));
  });
}
