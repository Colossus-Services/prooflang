// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// End-to-end tests against the real Lean toolchain (`doc/testing.md` §1).
///
/// They need `lake`/`lean` on PATH and a built Mathlib at the pinned
/// revision, found exactly as `prooflang build` finds it: from
/// `PROOFLANG_LEAN_PACKAGES`, or automatically in a cache folder
/// (`<cache>/prooflang/mathlib-v4.36.0`). Without one they are skipped
/// (never silently passed). Run with `dart test -t lean`.
void main() {
  String? packages;
  String? skip;
  try {
    packages = hostMathlibLocator().locate().packagesDir;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  Future<(int, String)> run(List<String> args) async {
    final out = StringBuffer();
    final err = StringBuffer();
    final code = await runCli(
      [...args, '--lean-packages', packages!],
      out: out,
      err: err,
    );
    return (code, '$out$err');
  }

  Future<Map<String, Map<String, Object?>>> records(List<String> args) async {
    final out = StringBuffer();
    await runCli(
      [...args, '--format', 'json', '--lean-packages', packages!],
      out: out,
      err: StringBuffer(),
    );
    final text = out.toString();
    final json =
        jsonDecode(text.substring(text.lastIndexOf('{\n  "version"'))) as Map;
    return {
      for (final r in (json['records'] as List).cast<Map<String, Object?>>())
        (r['declaration'] as String).split('.').last: r,
    };
  }

  group('acceptance (first release)', skip: skip, () {
    test('all benchmark obligations are kernel-verified', () async {
      final (code, out) = await run(['verify', 'example/benchmark']);
      expect(code, 0, reason: out);
      expect(out, contains('23 obligations: 23 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 20)));

    test('the multi-module example project is verified', () async {
      final (code, out) = await run(['verify', 'example/prooflang_project']);
      expect(code, 0, reason: out);
      expect(out, contains('4 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a no-op rebuild runs no Lean at all', () async {
      // Twice: the first build of a fresh checkout finds benchmark 20's search
      // script, and the second compiles the module that replays it. A test
      // before this one may have done so, but not where it runs in another
      // shard.
      await run(['build', 'example/benchmark']);
      await run(['build', 'example/benchmark']);
      final watch = Stopwatch()..start();
      final (_, out) = await run(['build', 'example/benchmark']);
      watch.stop();
      // 20 benchmark modules, plus the `prooflang_search` support module
      // (benchmark 20 uses `strategy search`).
      expect(out, contains('(Lean: 0 compiled, 21 cached)'));
      expect(watch.elapsed, lessThan(const Duration(seconds: 10)));
    }, timeout: const Timeout(Duration(minutes: 20)));

    test('the generated project builds with plain `lake build`', () async {
      await run(['build', 'example/prooflang_project']);
      final r = await Process.run('lake', [
        'build',
      ], workingDirectory: leanOutputDir('example/prooflang_project'));
      expect(r.exitCode, 0, reason: '${r.stdout}${r.stderr}');
    }, timeout: const Timeout(Duration(minutes: 10)));
  });

  group('negative suite: nothing false is ever verified', skip: skip, () {
    late Directory tmp;
    setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_neg_'));
    tearDown(() => tmp.deleteSync(recursive: true));

    test('false, incomplete, unproved and axiom-dependent theorems', () async {
      File('${tmp.path}/Neg.prooflang').writeAsStringSync('''
module Neg

theorem false_auto: 1 = 2
proof false_auto: strategy automatic

theorem false_tactic(n ∈ ℕ): n + 1 = n
proof false_tactic: by: simp

theorem uses_sorry: 1 = 1
proof uses_sorry: by: sorry

theorem unproved: 2 = 2

axiom big: ∀ n ∈ ℕ: n ≥ 0

theorem uses_axiom(n ∈ ℕ): n ≥ 0
proof uses_axiom: by: exact big n

theorem first_copy(n ∈ ℕ): n + 0 = n
proof first_copy: strategy automatic

theorem second_copy(m ∈ ℕ): m + 0 = m
proof second_copy: strategy automatic
''');
      final r = await records(['build', tmp.path]);
      String status(String d) => r[d]!['status'] as String;

      expect(status('false_auto'), 'failed');
      expect(status('false_tactic'), 'failed');
      expect(status('uses_sorry'), 'failed');
      expect(r['uses_sorry']!['reason'], contains('sorry'));
      expect(status('unproved'), 'open');
      expect(status('uses_axiom'), 'verified');
      expect(r['uses_axiom']!['axioms'], contains('Neg.big'));
      expect(status('first_copy'), 'verified');
      // Same semantic hash as `first_copy`: proved by direct resolution.
      expect(status('second_copy'), 'verified');
      final lean = File(
        '${tmp.path}/generated/lean/ProofLangGenerated/Neg.lean',
      ).readAsStringSync();
      expect(lean, contains('exact Neg.first_copy m'));

      // `verify` fails unless everything is verified; `build` fails on the
      // Lean errors.
      expect((await run(['verify', tmp.path])).$1, 1);
      expect((await run(['build', tmp.path])).$1, 1);
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a module importing a failed module is not verified', () async {
      File('${tmp.path}/prooflang.toml')
          .writeAsStringSync('[project]\nname = "neg"\n');
      File('${tmp.path}/A.prooflang').writeAsStringSync(
        'definition k → ℕ: 1\ntheorem broken: k = 2\n'
        'proof broken: by: rfl\n',
      );
      File('${tmp.path}/B.prooflang').writeAsStringSync(
        'import A\ntheorem fine: A.k = A.k\nproof fine: by: rfl\n',
      );
      final (code, out) = await run(['build', tmp.path]);
      expect(code, 1);
      expect(out, contains("imported module 'ProofLangGenerated.A' failed"));
      expect(out, contains('✗ failed    B.fine'));
      expect(out, isNot(contains('✓ verified  B.fine')));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'an extern is checked by Lean: right type verifies, wrong fails',
      () async {
        File('${tmp.path}/Good.prooflang').writeAsStringSync(
          'module Good\n'
          'extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime '
          'from Mathlib.Data.Nat.Prime.Defs\n'
          'theorem two_prime: NatPrime(2)\n'
          'proof two_prime: by: exact Nat.prime_two\n',
        );
        final good = await records(['build', tmp.path]);
        expect(good['two_prime']!['status'], 'verified');

        // Same theorem, but the extern claims Nat.Prime returns ℕ: Lean
        // rejects the claim, and the theorem must not be verified even though
        // it compiles against the real Nat.Prime.
        File('${tmp.path}/Good.prooflang').deleteSync();
        File('${tmp.path}/Bad.prooflang').writeAsStringSync(
          'module Bad\n'
          'extern NatPrime(p ∈ ℕ) → ℕ = Nat.Prime '
          'from Mathlib.Data.Nat.Prime.Defs\n'
          'theorem same(n ∈ ℕ): NatPrime(n) = NatPrime(n)\n'
          'proof same: by: rfl\n',
        );
        final (code, out) = await run(['build', tmp.path]);
        expect(code, 1);
        expect(out, contains('✗ failed    Bad.same'));
        expect(out, isNot(contains('✓ verified  Bad.same')));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'a finite filter over a user-defined predicate compiles (decidability)',
      () async {
        // A user `definition … → Prop` has no Decidable instance; the
        // generated `open Classical` must supply one for Finset.filter.
        File('${tmp.path}/Dec.prooflang').writeAsStringSync(
          'module Dec\n'
          'definition Coprime(a ∈ ℕ, b ∈ ℕ) → Prop: gcd(a, b) = 1\n'
          'definition Residues(n ∈ ℕ) → Finset(ℕ): '
          '{r ∈ range(n) | Coprime(n, r)}\n'
          'theorem sub(n ∈ ℕ): Residues(n) ⊆ range(n)\n'
          'proof sub: by: exact Finset.filter_subset _ _\n',
        );
        final r = await records(['build', tmp.path]);
        expect(r['sub']!['status'], 'verified');
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'a user class: generic theorems and instance search are verified',
      () async {
        File('${tmp.path}/Cls.prooflang').writeAsStringSync(
          'module Cls\n'
          'class MyMonoid(α: Type):\n'
          '    op: α → α → α\n'
          '    unit: α\n'
          '    laws:\n'
          '        left_unit: ∀ a ∈ α: op(unit, a) = a\n'
          'instance NatAdd: MyMonoid(ℕ):\n'
          '    op := λ a, b ↦ a + b\n'
          '    unit := 0\n'
          '    laws:\n'
          '        left_unit: strategy automatic\n'
          'theorem twice(α: Type, inst: MyMonoid(α), a ∈ α): '
          'op(unit, op(unit, a)) = a\n'
          'proof twice: by: simp [MyMonoid.left_unit]\n'
          // Only true through the instance Lean finds for ℕ.
          'theorem at_nat(n ∈ ℕ): op(unit, n) = n\n'
          'proof at_nat: by: exact MyMonoid.left_unit n\n',
        );
        final r = await records(['build', tmp.path]);
        expect(r['twice']!['status'], 'verified');
        expect(r['at_nat']!['status'], 'verified');
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'a structured proof: each claim and the goal are kernel-checked',
      () async {
        File('${tmp.path}/Steps.prooflang').writeAsStringSync(
          'module Steps\n'
          'theorem sq_sum_le(a ∈ ℝ, b ∈ ℝ): (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)\n'
          'proof sq_sum_le:\n'
          '    have diff: 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2\n'
          '    have nonneg: (a - b) ^ 2 ≥ 0\n'
          '        by: positivity\n'
          '    strategy automatic\n'
          // A false claim must fail the theorem, even if the goal is true.
          'theorem bad(n ∈ ℕ): n = n\n'
          'proof bad:\n'
          '    have wrong: n + 1 = n\n'
          '    by: rfl\n',
        );
        final r = await records(['build', tmp.path]);
        expect(r['sq_sum_le']!['status'], 'verified');
        expect(r['bad']!['status'], isNot('verified'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test('user coercions: inserted, chained into the number tower', () async {
      File('${tmp.path}/Coe.prooflang').writeAsStringSync(
        'module Coe\n'
        'structure Point2:\n'
        '    x: ℤ\n'
        '    y: ℤ\n'
        'definition taxicab(p: Point2) → ℤ: |p.x| + |p.y|\n'
        'coercion taxicab\n'
        'theorem nonneg(p: Point2): (p : ℤ) ≥ 0\n'
        'proof nonneg: by: simp only [taxicab]; positivity\n'
        'theorem real_nonneg(p: Point2): (p : ℝ) ≥ 0\n'
        'proof real_nonneg: by: simp only [taxicab]; positivity\n',
      );
      final r = await records(['build', tmp.path]);
      expect(r['nonneg']!['status'], 'verified');
      expect(r['real_nonneg']!['status'], 'verified');
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('indexed and mutual inductives, and well-founded recursion', () async {
      File('${tmp.path}/Fam.prooflang').writeAsStringSync(
        'module Fam\n'
        'inductive Vec(α: Type) → ℕ → Type:\n'
        '    nil → Vec(α, 0)\n'
        '    cons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)\n'
        'definition head({n ∈ ℕ}, v: Vec(α, n + 1)) → α:\n'
        '    match v:\n'
        '        cons(x, _) ↦ x\n'
        'definition length({n ∈ ℕ}, v: Vec(α, n)) → ℕ:\n'
        '    match v:\n'
        '        nil ↦ 0\n'
        '        cons(_, xs) ↦ length(xs) + 1\n'
        'theorem head_cons(x ∈ ℕ): head(cons(x, nil)) = x\n'
        'proof head_cons: by: rfl\n'
        'theorem length_eq({n ∈ ℕ}, v: Vec(ℕ, n)): length(v) = n\n'
        'proof length_eq: strategy induction(on = v)\n'
        'mutual inductive IsEven → ℕ → Prop:\n'
        '    zero → IsEven(0)\n'
        '    succ_odd(n ∈ ℕ, h: IsOdd(n)) → IsEven(n + 1)\n'
        'mutual inductive IsOdd → ℕ → Prop:\n'
        '    succ_even(n ∈ ℕ, h: IsEven(n)) → IsOdd(n + 1)\n'
        'theorem two_even: IsEven(2)\n'
        'proof two_even: by: exact IsEven.succ_odd 1 '
        '(IsOdd.succ_even 0 IsEven.zero)\n'
        'definition log2(n ∈ ℕ) → ℕ:\n'
        '    if n ≤ 1 then 0 else 1 + log2(n / 2)\n'
        '    termination_by n\n'
        '    decreasing by: omega\n'
        'theorem log2_eight: log2(8) = 3\n'
        'proof log2_eight: by: simp [log2]\n',
      );
      final r = await records(['build', tmp.path]);
      for (final t in ['head_cons', 'length_eq', 'two_even', 'log2_eight']) {
        expect(r[t]!['status'], 'verified', reason: t);
      }
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'universe polymorphism: one definition used at two universes',
      () async {
        File('${tmp.path}/Univ.prooflang').writeAsStringSync(
          'module Univ\n'
          'definition identity({α: Sort(u)}, x: α) → α: x\n'
          'theorem at_nat(n ∈ ℕ): identity(n) = n\n'
          'proof at_nat: by: rfl\n'
          'theorem at_type: identity(ℕ) = ℕ\n'
          'proof at_type: by: rfl\n'
          'definition comp({α: Type(u)}, {β: Type(v)}, {γ: Type(w)}, '
          'g: β → γ, f: α → β) → (α → γ): λ x ↦ g(f(x))\n'
          'theorem comp_apply({α: Type(u)}, {β: Type(v)}, {γ: Type(w)}, '
          'f: α → β, g: β → γ, x: α): comp(g, f)(x) = g(f(x))\n'
          'proof comp_apply: by: rfl\n',
        );
        final r = await records(['build', tmp.path]);
        for (final t in ['at_nat', 'at_type', 'comp_apply']) {
          expect(r[t]!['status'], 'verified', reason: t);
        }
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'calculations: as a whole proof and closing a structured proof',
      () async {
        File('${tmp.path}/Calc.prooflang').writeAsStringSync(
          'module Calc\n'
          'theorem sq_sum_le(a ∈ ℝ, b ∈ ℝ): (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)\n'
          'proof sq_sum_le:\n'
          '    calc:\n'
          '        (a + b) ^ 2\n'
          '        = a ^ 2 + 2 * a * b + b ^ 2\n'
          '        ≤ 2 * (a ^ 2 + b ^ 2)\n'
          '            by: nlinarith [sq_nonneg (a - b)]\n'
          'theorem chain(x ∈ ℝ, h: x > 1): x ^ 2 > 1\n'
          'proof chain:\n'
          '    have pos: x > 0\n'
          '    calc:\n'
          '        x ^ 2\n'
          '        = x * x\n'
          '        > 1 * 1\n'
          '            by: nlinarith\n'
          '        = 1\n',
        );
        final r = await records(['build', tmp.path]);
        expect(r['sq_sum_le']!['status'], 'verified');
        expect(r['chain']!['status'], 'verified');
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'induction, simplify (explicit and indexed) and rewrite are verified',
      () async {
        File('${tmp.path}/Strat.prooflang').writeAsStringSync(
          'module Strat\n'
          'definition sum_to(n ∈ ℕ) → ℕ:\n'
          '    match n:\n'
          '        0 ↦ 0\n'
          '        k + 1 ↦ sum_to(k) + (k + 1)\n'
          'theorem gauss(n ∈ ℕ): 2 * sum_to(n) = n * (n + 1)\n'
          'proof gauss: strategy induction(on = n)\n'
          'theorem ge: ∀ n ∈ ℕ: sum_to(n) ≥ n\n'
          'proof ge: strategy induction(on = n)\n'
          'definition double(n ∈ ℕ) → ℕ: n + n\n'
          'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
          'proof d: strategy simplify(using = [double])\n'
          'theorem p(n ∈ ℕ): double(n) + n = 3 * n\n'
          'proof p: strategy simplify\n'
          'theorem c(a ∈ ℕ, b ∈ ℕ): a * b + 0 = b * a\n'
          'proof c: strategy rewrite(using = [Nat.add_zero, Nat.mul_comm])\n',
        );
        final r = await records(['build', tmp.path]);
        for (final t in ['gauss', 'ge', 'd', 'p', 'c']) {
          expect(r[t]!['status'], 'verified', reason: t);
        }
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'an inductive type: recursion by constructor patterns and induction',
      () async {
        File('${tmp.path}/Trees.prooflang').writeAsStringSync(
          'module Trees\n'
          'inductive Tree(α: Type):\n'
          '    leaf\n'
          '    node(left: Tree(α), value ∈ α, right: Tree(α))\n'
          'definition size(t: Tree(α)) → ℕ:\n'
          '    match t:\n'
          '        leaf ↦ 0\n'
          '        node(l, v, r) ↦ size(l) + 1 + size(r)\n'
          'definition mirror(t: Tree(α)) → Tree(α):\n'
          '    match t:\n'
          '        leaf ↦ leaf\n'
          '        node(l, v, r) ↦ node(mirror(r), v, mirror(l))\n'
          'theorem single(x ∈ ℕ): size(node(leaf, x, leaf)) = 1\n'
          'proof single: by: rfl\n'
          'theorem size_mirror(t: Tree(ℕ)): size(mirror(t)) = size(t)\n'
          'proof size_mirror: strategy induction(on = t)\n',
        );
        final r = await records(['build', tmp.path]);
        expect(r['single']!['status'], 'verified');
        expect(r['size_mirror']!['status'], 'verified');
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'search finds a multi-step induction proof, and fails on a false goal',
      () async {
        File('${tmp.path}/Srch.prooflang').writeAsStringSync(
          'module Srch\n'
          'definition sum_to(n ∈ ℕ) → ℕ:\n'
          '    match n:\n'
          '        0 ↦ 0\n'
          '        k + 1 ↦ sum_to(k) + (k + 1)\n'
          'theorem gauss(n ∈ ℕ): 2 * sum_to(n) = n * (n + 1)\n'
          'proof gauss: strategy search(depth = 3, timeout = 60s)\n'
          'theorem false_claim: (1 : ℕ) = 2\n'
          'proof false_claim: strategy search(depth = 2, timeout = 5s)\n',
        );
        final r = await records(['build', tmp.path]);
        expect(r['gauss']!['status'], 'verified');
        // The script the search found is reported, and contains induction.
        final scripts = (r['gauss']!['search'] as List).cast<String>();
        expect(scripts.single, contains('induction n'));
        expect(r['false_claim']!['status'], 'failed');
        expect(r['false_claim']!['reason'], contains('ProofLang search'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test('a found script is stored and replayed by the next build', () async {
      const gauss =
          'module Srch\n'
          'definition sum_to(n ∈ ℕ) → ℕ:\n'
          '    match n:\n'
          '        0 ↦ 0\n'
          '        k + 1 ↦ sum_to(k) + (k + 1)\n'
          'theorem gauss(n ∈ ℕ): 2 * sum_to(n) = n * (n + 1)\n'
          'proof gauss: strategy search(depth = 3, timeout = 60s)\n';
      final file = File('${tmp.path}/Srch.prooflang')..writeAsStringSync(gauss);
      final first = await records(['build', tmp.path]);
      expect(first['gauss']!['status'], 'verified');
      final script = (first['gauss']!['search'] as List).single as String;

      // Stored under the obligation id.
      final store = File('${tmp.path}/generated/lean/.prooflang-search.json');
      final scripts =
          (jsonDecode(store.readAsStringSync()) as Map)['scripts'] as Map;
      expect(scripts.values, [script]);

      // Edit the module (so the build cache misses and Lean runs again):
      // the same goal now replays the script before any search.
      file.writeAsStringSync(
        '$gauss'
        'theorem other: (1 : ℕ) + 1 = 2\n'
        'proof other: by: rfl\n',
      );
      final second = await records(['build', tmp.path]);
      expect(second['gauss']!['status'], 'verified');
      // A successful replay runs no search, so reports no found script.
      expect(second['gauss']!['search'], anyOf(isNull, isEmpty));
      final lean = File(
        '${tmp.path}/generated/lean/ProofLangGenerated/Srch.lean',
      ).readAsStringSync();
      expect(lean, contains('| ($script; done)'));
      // The store keeps the entry although this run found nothing new.
      expect(
        ((jsonDecode(store.readAsStringSync()) as Map)['scripts'] as Map)
            .values,
        [script],
      );
    }, timeout: const Timeout(Duration(minutes: 10)));
  });

  group('std prelude', skip: skip, () {
    late Directory tmp;
    setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_std_'));
    tearDown(() => tmp.deleteSync(recursive: true));

    // Uses every std entry, so their Lean names and imports are checked by
    // Lean itself — the `#check` job of `doc/lean_backend.md` §7.
    test('every entry compiles through its Lean name and imports', () async {
      File('${tmp.path}/Std.prooflang').writeAsStringSync('''
module StdCheck

theorem numbers(n ∈ ℕ, z ∈ ℤ, q ∈ ℚ, r ∈ ℝ, c ∈ ℂ): n = n ∧ z = z ∧ q = q ∧ r = r ∧ c = c
proof numbers: by: exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem functions(x ∈ ℝ): max(sqrt(x), min(x, x)) = max(sqrt(x), min(x, x))
proof functions: by: rfl

theorem containers(s: Set(ℕ), l: List(ℕ), f: Fin(3), t: String): s = s ∧ l = l ∧ f = f ∧ t = t
proof containers: by: exact ⟨rfl, rfl, rfl, rfl⟩

theorem classes(G: Type, g: Group(G), a: G): inv(inv(a)) = a
proof classes: by: exact inv_inv a

theorem more_classes(R: Type, i: CommRing(R), F: Type, j: Field(F), L: Type, k: LinearOrder(L), x: R): x = x
proof more_classes: by: rfl

theorem finite(n ∈ ℕ): (∑ i ∈ range(n): i) + (∏ i ∈ range(n): i) + card({r ∈ range(n) | gcd(n, r) = 1}) + card({2 * i | i ∈ range(n)}) = (∑ i ∈ range(n): i) + (∏ i ∈ range(n): i) + card({r ∈ range(n) | gcd(n, r) = 1}) + card({2 * i | i ∈ range(n)})
proof finite: by: rfl

theorem set_image(s: Set(ℕ)): {x + 1 | x ∈ s} = {x + 1 | x ∈ s}
proof set_image: by: rfl

theorem number_theory(n, a, b, p ∈ ℕ): (Prime(p) → Prime(p)) ∧ (Coprime(a, b) → Coprime(a, b)) ∧ (ModEq(n, a, b) → ModEq(n, a, b)) ∧ φ(n) = totient(n) ∧ divisors(n) = divisors(n) ∧ factorial(n) = factorial(n)
proof number_theory: by: exact ⟨id, id, id, rfl, rfl, rfl⟩

theorem analysis(a: ℕ → ℝ, L ∈ ℝ, P: Type, p: Preorder(P), X: Type, t: TopologicalSpace(X), f: Filter(X)): (Tendsto(a, atTop, nhds(L)) → Tendsto(a, atTop, nhds(L))) ∧ a[0] = a(0)
proof analysis: by: exact ⟨id, rfl⟩

theorem pairs_and_let(p: ℕ × ℕ, a, n ∈ ℕ): (let s := p.1 + p.2: s = p.2 + p.1) ∧ (a ≡ a (mod n)) ∧ n! ≥ 1
proof pairs_and_let: by: exact ⟨Nat.add_comm _ _, Nat.ModEq.refl a, Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)⟩

theorem more_library(n, k ∈ ℕ, f: ℕ → ℕ, X: Type, t: TopologicalSpace(X), g: X → X, x: X, M: Matrix(Fin(2), Fin(2), ℤ)): choose(n, k) = choose(n, k) ∧ (Injective(f) → Injective(f)) ∧ (Surjective(f) → Surjective(f)) ∧ (Bijective(f) → Bijective(f)) ∧ (Associative(λ a, b ∈ ℕ ↦ a + b) → true) ∧ (Commutative(λ a, b ∈ ℕ ↦ a + b) → true) ∧ (Continuous(g) → ContinuousAt(g, x)) ∧ det(transpose(M)) = det(transpose(M))
proof more_library: by: exact ⟨rfl, id, id, id, fun _ => trivial, fun _ => trivial, fun h => h.continuousAt, rfl⟩
''');
      final (code, out) = await run(['verify', tmp.path]);
      expect(code, 0, reason: out);
      // The regression this guards: a std import that Mathlib deprecated
      // (it still resolves, so only the warning shows it). Other warnings —
      // e.g. this file's deliberately unused instance binders — are fine.
      expect(out, isNot(contains('deprecated')), reason: out);
      expect(out, contains('11 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
