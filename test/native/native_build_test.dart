// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:test/test.dart';

/// `build --native` end to end, through the CLI (no Lean needed).
void main() {
  late Directory tmp;
  setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_nb_'));
  tearDown(() => tmp.deleteSync(recursive: true));

  /// Builds a one-module project of [source] natively; (stdout, stderr).
  Future<(String, String)> build(String source, {bool json = false}) async {
    File(p.join(tmp.path, 'M.prooflang')).writeAsStringSync(source);
    final out = StringBuffer(), err = StringBuffer();
    await runCli(
      [
        'build',
        tmp.path,
        '--native',
        if (json) ...['--format', 'json'],
      ],
      out: out,
      err: err,
    );
    return ('$out', '$err');
  }

  /// The `unproved` reasons of the native manifest.
  Map<String, Object?> unproved() {
    final manifest = File(
      p.join(tmp.path, 'generated', 'certificate-native', 'manifest.json'),
    );
    final j = jsonDecode(manifest.readAsStringSync()) as Map<String, Object?>;
    return (j['unproved'] as Map<String, Object?>?) ?? const {};
  }

  test('claims and calculations are proved natively', () async {
    // Each claim and link proved on its own, then assembled; the kernel
    // checks the result against the statement.
    final (out, _) = await build('''
module M

theorem steps(a, b ∈ ℕ, h: a ≤ b): a + 1 ≤ b + 2
proof steps:
    have one: a + 1 ≤ b + 1
    have two: b + 1 ≤ b + 2
    strategy automatic

theorem chain(a, b ∈ ℕ, h: a ≤ b): a * 2 < b + b + 1
proof chain:
    calc:
        a * 2
        = a + a
        ≤ b + b
        < b + b + 1

theorem mixed(a, b ∈ ℕ, h: a ≤ b): a < b + 1
proof mixed:
    calc:
        a
        ≤ b
        < b + 1
        = b + 1
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.steps'], 'verified', reason: '${unproved()}');
    expect(status['M.chain'], 'verified', reason: '${unproved()}');
    // `≤` then `<` then `=`: the strict link's instance carries on.
    expect(status['M.mixed'], 'verified', reason: '${unproved()}');
  });

  test('an obtain in parts takes its ∧ apart (0.28.0)', () async {
    // Three parts, the last an `∧` itself (kept whole): each used by name.
    final (out, _) = await build('''
module M

theorem parts(p, q, r, s: Prop, h: ∃ n ∈ ℕ: p ∧ q ∧ (r ∧ s)): q ∧ (r ∧ s)
proof parts:
    obtain n ∈ ℕ, hp: p, hq: q, hrs: r ∧ s
    have both: q ∧ (r ∧ s)
    strategy automatic

theorem bound(h: ∃ d ∈ ℕ: d > 2 ∧ d < 5): ∃ d ∈ ℕ: d > 1
proof bound:
    obtain d ∈ ℕ, big: d > 2, small: d < 5
    use d
    strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.parts'], 'verified', reason: '${unproved()}');
    expect(status['M.bound'], 'verified', reason: '${unproved()}');
  });

  test('a theorem restating an earlier one cites it under its steps '
      '(0.35.0)', () async {
    // `again`'s closing step is resolved against `base` over the theorem's
    // own context; natively it was applied to the steps' locals too, and
    // the kernel rejected it ("expected a function type").
    final (out, _) = await build('''
module M

theorem base(a, b ∈ ℕ, h: a ≤ b): a < b + 1
proof base:
    strategy automatic

theorem again(a, b ∈ ℕ, h: a ≤ b): a < b + 1
proof again:
    have one: a ≤ b + 1
    have two: b < b + 1
    strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.base'], 'verified', reason: '${unproved()}');
    expect(status['M.again'], 'verified', reason: '${unproved()}');
  });

  test('a lemma applied by search has its premises unified with the '
      'hypotheses first (0.35.0)', () async {
    // `weak`'s `d` is in its premises only: after `apply weak`, `?d : ℕ`
    // came first to the prover, which took the first natural at hand (`c`),
    // and `Above(g, c, a)` then failed beside `hg`.
    final (out, _) = await build('''
module M

definition Above(f: ℕ → ℕ, d, a ∈ ℕ) → Prop:
    ∀ n ∈ ℕ: n ≥ a → f(n) ≥ d

theorem weak(f: ℕ → ℕ, d, a ∈ ℕ, h: Above(f, d, a), hd: d > 0): ∀ n ∈ ℕ: n ≥ a → f(n) > 0
proof weak:
    by: intro n hn; have := h n hn; omega

theorem picked(f, g: ℕ → ℕ, c, e, a ∈ ℕ, hf: Above(f, c, a), hg: Above(g, e, a), he: e > 0): ∀ n ∈ ℕ: n ≥ a → g(n) > 0
proof picked:
    strategy search

theorem weak2(f: ℕ → ℕ, d, a ∈ ℕ, hd: d > 0, h: Above(f, d, a)): ∀ n ∈ ℕ: n ≥ a → f(n) > 0
proof weak2:
    by: intro n hn; have := h n hn; omega

theorem decoy(g: ℕ → ℕ, c, e, a ∈ ℕ, he: e > 0, hg: Above(g, e, a), hc: c > 0): ∀ n ∈ ℕ: n ≥ a → g(n) > 0
proof decoy:
    by: apply weak2
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.picked'], 'verified', reason: '${unproved()}');
    // `?d > 0` would match `hc` (the latest) and fix `?d := c`; the
    // premise about `g` is unified first, fixing `?d := e`.
    expect(status['M.decoy'], 'verified', reason: '${unproved()}');
  });

  test('an extern of a polymorphic constant needs the snapshot’s instance '
      '(0.36.0)', () async {
    // `id` has a universe and an implicit type: applied to the explicit
    // argument alone it would be ill-typed, so it is not compiled, and the
    // reason says so. (`sSup` has its instance, `extern.sSup`, in the
    // snapshot: the completeness example.)
    await build('''
module M

extern Same(x ∈ ℝ) → ℝ = id from Mathlib.Logic.Function.Defs

theorem t(x ∈ ℝ): Same(x) = Same(x)
proof t:
    strategy automatic
''');
    expect(
      '${unproved()['M.t']}',
      contains('id is polymorphic, and the native snapshot has no instance'),
    );
  });

  test(
    'an extern that declares its universe levels is refused (0.142.0)',
    () async {
      // Its uses may state them, and the native build compiles no
      // universe-polymorphic constant: not even one the snapshot has at ℝ's.
      await build('''
module M

extern Sup.{u}(S: Set(ℝ)) → ℝ = sSup from Mathlib.Algebra.Order.Archimedean.Real.Basic

theorem t(S: Set(ℝ)): Sup.{0}(S) = Sup.{0}(S)
proof t:
    strategy automatic
''');
      expect(
        '${unproved()['M.t']}',
        contains('sSup states its universe levels'),
      );
    },
  );

  test(
    'an extern of sSup at another type than ℝ is refused (0.36.0)',
    () async {
      // The snapshot's `extern.sSup` is `@SupSet.sSup ℝ _`: an extern at ℕ
      // would apply it to a `Set ℕ`. Refused, with the reason, instead.
      await build('''
module M

extern SupN(S: Set(ℕ)) → ℕ = sSup from Mathlib.Order.ConditionallyCompleteLattice.Basic

theorem t(S: Set(ℕ)): SupN(S) = SupN(S)
proof t:
    strategy automatic
''');
      expect(
        '${unproved()['M.t']}',
        contains('no instance of it at this type'),
      );
    },
  );

  test('strategy automatic knows the supremum’s facts (0.38.0)', () async {
    // `x ≤ Sup(S)` from `x ∈ S` and a bound (`le_csSup`), `Sup(S) ≤ b` from
    // a bound of a nonempty set (`csSup_le`), each through the project's
    // definitions, then linear arithmetic. Without a bound, nothing.
    final (out, _) = await build('''
module M

extern Sup(S: Set(ℝ)) → ℝ = sSup from Mathlib.Algebra.Order.Archimedean.Real.Basic

definition UpperBound(S: Set(ℝ), b ∈ ℝ) → Prop:
    ∀ x ∈ S: x ≤ b

definition BoundedAbove(S: Set(ℝ)) → Prop:
    ∃ b ∈ ℝ: UpperBound(S, b)

theorem below(S: Set(ℝ), x ∈ ℝ, hS: BoundedAbove(S), hx: x ∈ S, h3: Sup(S) < 3): x < 3
proof below:
    strategy automatic

theorem least(S: Set(ℝ), b ∈ ℝ, hne: ∃ y ∈ ℝ: y ∈ S, hb: UpperBound(S, b)): Sup(S) - 1 < b
proof least:
    strategy automatic

theorem unbounded(S: Set(ℝ), x ∈ ℝ, hx: x ∈ S): x ≤ Sup(S)
proof unbounded:
    strategy automatic

theorem inline(S: Set(ℝ), b ∈ ℝ, hne: ∃ y ∈ ℝ: y ∈ S, hb: ∀ x ∈ S: x ≤ b): Sup(S) ≤ b + 1
proof inline:
    strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.below'], 'verified', reason: '${unproved()}');
    expect(status['M.least'], 'verified', reason: '${unproved()}');
    // A bound written inline: `b` from its conclusion, as Lean infers it.
    expect(status['M.inline'], 'verified', reason: '${unproved()}');
    // False for an unbounded `S` (`sSup` is 0 there): no fact, no proof.
    expect(status['M.unbounded'], isNot('verified'));
  });

  test('strategy automatic knows the infimum and √a (0.41.0)', () async {
    final (out, _) = await build('''
module M

extern Inf(S: Set(ℝ)) → ℝ = sInf from Mathlib.Algebra.Order.Archimedean.Real.Basic

definition LowerBound(S: Set(ℝ), b ∈ ℝ) → Prop:
    ∀ x ∈ S: b ≤ x

definition BoundedBelow(S: Set(ℝ)) → Prop:
    ∃ b ∈ ℝ: LowerBound(S, b)

theorem above(S: Set(ℝ), x ∈ ℝ, hS: BoundedBelow(S), hx: x ∈ S, h3: Inf(S) > 3): x > 3
proof above:
    strategy automatic

theorem greatest(S: Set(ℝ), b ∈ ℝ, hne: ∃ y ∈ ℝ: y ∈ S, hb: LowerBound(S, b)): b - 1 < Inf(S)
proof greatest:
    strategy automatic

theorem root(x ∈ ℝ): sqrt(2) * sqrt(2) + sqrt(x) ≥ 2
proof root:
    strategy automatic

theorem mixed(S: Set(ℝ), x ∈ ℝ, hS: BoundedBelow(S), hx: x ∈ S): Inf(S) ≤ x + sqrt(2)
proof mixed:
    strategy automatic

theorem negated(a ∈ ℝ, h: sqrt(a) * sqrt(a) < a): a < 0
proof negated:
    strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.above'], 'verified', reason: '${unproved()}');
    expect(status['M.greatest'], 'verified', reason: '${unproved()}');
    // `√2 · √2 = 2` (2 ≥ 0 by itself) and `√x ≥ 0`.
    expect(status['M.root'], 'verified', reason: '${unproved()}');
    // The infimum's fact and `√2`'s, together.
    expect(status['M.mixed'], 'verified', reason: '${unproved()}');
    // `0 ≤ a` only from the negated goal: not taken (Lean's `linarith`,
    // before the goal is negated, could not take it either).
    expect(status['M.negated'], isNot('verified'));
  });

  test('an extern of iSup at another type is refused (0.41.0)', () async {
    await build('''
module M

extern SupN(u: ℕ → ℕ) → ℕ = iSup from Mathlib.Order.ConditionallyCompleteLattice.Basic

theorem t(u: ℕ → ℕ): SupN(u) = SupN(u)
proof t:
    strategy automatic
''');
    expect('${unproved()['M.t']}', contains('no instance of it at this type'));
  });

  test('never replaces the Lean-made certificate', () async {
    // What `build --certify` wrote stands for a Lean-made certificate.
    final lean = Directory(p.join(tmp.path, 'generated', 'certificate'))
      ..createSync(recursive: true);
    final marker = File(p.join(lean.path, 'manifest.json'))
      ..writeAsStringSync('{"lean": true}');
    await build(
      'module M\n\ntheorem t: 2 + 2 = 4\nproof t: strategy automatic\n',
    );
    expect(marker.readAsStringSync(), '{"lean": true}');
    expect(
      File(
        p.join(
          tmp.path,
          'generated',
          'certificate-native',
          'certificate.plcert',
        ),
      ).existsSync(),
      isTrue,
    );
  });

  test('--format json keeps stdout a single JSON document', () async {
    final (out, err) = await build(
      'module M\n\ntheorem t: 2 + 2 = 4\nproof t: strategy automatic\n',
      json: true,
    );
    final doc = jsonDecode(out) as Map<String, Object?>;
    expect(doc['records'], hasLength(1));
    expect(err, contains('Native: 1 proved without Lean'));
  });

  test('an instance Lean might take is not overruled natively', () async {
    // `inst: Monoid(ℕ)` in scope: Lean elaborates `a * 1` through it,
    // native elaboration would through `instMulNat`; statements link by a
    // hash that leaves instances out, so the native side must refuse
    // rather than verify another statement. Two local instances at one
    // carrier likewise (Lean takes the latest).
    await build('''
module M

theorem t:
    given:
        inst: Monoid(ℕ)
        a ∈ ℕ
    prove:
        a * 1 = a
proof t: strategy automatic

theorem u:
    given:
        G: Type
        inst1: Group(G)
        inst2: Group(G)
        e: G
    prove:
        e * 1 = e
proof u: strategy automatic
''');
    final reasons = unproved();
    expect('${reasons['M.t']}', contains('which Lean might take instead'));
    expect('${reasons['M.u']}', contains('which Lean might take instead'));
  });

  test('an order at Prop is no bad proof', () async {
    // `≤` at a `Prop`: through its class since 0.20.0 (an `LE Prop`
    // instance, found by the resolver), so well-typed, and not proved
    // natively; never an ill-typed term the kernel would reject.
    await build(
      'module M\n\ntheorem t(p ∈ Prop): p ≤ p\nproof t: strategy automatic\n',
    );
    final reasons = unproved().values.join('\n');
    expect(reasons, isNotEmpty);
    expect(reasons, isNot(contains('rejected by the kernel')));
  });

  test('a statement with an implicit binder links by hash (0.48.0)', () async {
    // `{n ∈ ℕ}` stays implicit in the native statement and in its
    // conversion back: the semantic hash includes binder infos.
    final (out, _) = await build('''
module M

inductive Vec(α: Type) → ℕ → Type:
    nil → Vec(α, 0)
    cons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)

definition length({n ∈ ℕ}, v: Vec(α, n)) → ℕ:
    match v:
        nil ↦ 0
        cons(_, xs) ↦ length(xs) + 1

theorem length_eq({n ∈ ℕ}, v: Vec(ℕ, n)): length(v) = n
proof length_eq: strategy induction(on = v)

theorem implicit_refl({n ∈ ℕ}): n = n
proof implicit_refl: strategy automatic

theorem implicit_hypothesis(n ∈ ℕ, {h: n > 0}): n ≥ 1
proof implicit_hypothesis: strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.length_eq'], 'verified', reason: '${unproved()} $out');
    expect(status['M.implicit_refl'], 'verified', reason: out);
    expect(status['M.implicit_hypothesis'], 'verified', reason: out);
  });

  test('a match that does not recurse on a nested type (0.62.0)', () async {
    // `Rose` nested through `List`: its recursor has a motive for `List
    // Rose` too, which is `PUnit` (refused before, with its reason). At
    // closed parameters and at the definition's own (`top(α, r)`).
    final (out, _) = await build('''
module M

inductive Rose(α: Type):
    node(label: α, children: List(Rose(α)))

definition zero(r: Rose(ℕ)) → ℕ:
    match r:
        node(_, cs) ↦ 0

theorem t(x ∈ ℕ): zero(node(x, nil)) = 0
proof t: strategy automatic

definition top(α: Type, r: Rose(α)) → α:
    match r:
        node(x, _) ↦ x

theorem u(x ∈ ℕ): top(ℕ, node(x, nil)) = x
proof u: strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.t'], 'verified', reason: '${unproved()} $out');
    expect(status['M.u'], 'verified', reason: '${unproved()} $out');
  });

  test('a recursive match on a nested type alone is refused', () async {
    // Outside a mutual group, a recursion through the nesting would need
    // the list's motive: refused with its reason, never an ill-typed term.
    await build('''
module M

inductive Rose:
    node(children: List(Rose))

definition loop(r: Rose) → ℕ:
    match r:
        node(cs) ↦ loop(r)

theorem t(r: Rose): loop(r) = loop(r)
proof t: strategy automatic
''');
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('unless the match does not recurse'));
    expect(reasons, isNot(contains('did not check')));
  });

  test('a mutual group whose member takes no parameter', () async {
    // Not `f(params, x: T) → R`: refused with its reason (a crash before
    // the review of 0.62.0), the build going on.
    final (out, _) = await build('''
module M

mutual definition one → ℕ: 1

mutual definition two → ℕ: one + 1

theorem t: two = 2
proof t: strategy automatic
''', json: true);
    expect(out, contains('"records"'));
  });

  test('a mutual pair generic in the parameters (0.62.0)', () async {
    // `count(α, r)`/`counts(α, ks)`: compiled under `α`, the block
    // recursor at `α`; a call passes `α` on.
    final (out, _) = await build('''
module M

inductive Rose(α: Type):
    node(label: α, children: List(Rose(α)))

mutual definition count(α: Type, r: Rose(α)) → ℕ:
    match r:
        node(_, ks) ↦ counts(α, ks) + 1

mutual definition counts(α: Type, ks: List(Rose(α))) → ℕ:
    match ks:
        nil ↦ 0
        cons(r, rest) ↦ count(α, r) + counts(α, rest)

theorem t(x ∈ ℕ): count(ℕ, node(x, cons(node(x, nil), nil))) = 2
proof t: strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.t'], 'verified', reason: '${unproved()} $out');
  });

  test(
    'a nested type with a parameter, and `match` on a list (0.59.0)',
    () async {
      // `Rose(α)` inside `List(Rose(α))`: the kernel's extended block (the
      // nesting's auxiliary types) binds the parameters at its own first
      // type, which crashed the build before. `len` is `List.rec` at its two
      // universes; `cons(…)` is `List.cons.{0} ℕ …`.
      final (out, _) = await build('''
module M

inductive Rose(α: Type):
    node(label: α, kids: List(Rose(α)))

theorem node_refl(x ∈ ℕ): node(x, nil) = node(x, nil)
proof node_refl: strategy automatic

definition len(xs: List(ℕ)) → ℕ:
    match xs:
        nil ↦ 0
        cons(_, rest) ↦ len(rest) + 1

theorem len_two: len(cons(1, cons(2, nil))) = 2
proof len_two: strategy automatic
''', json: true);
      final records = (jsonDecode(out) as Map)['records'] as List;
      final status = {
        for (final r in records.cast<Map<String, Object?>>())
          r['declaration']: r['status'],
      };
      expect(status['M.node_refl'], 'verified', reason: '${unproved()} $out');
      expect(status['M.len_two'], 'verified', reason: '${unproved()} $out');
    },
  );

  test('a mutual group whose block is `List` itself (0.59.0)', () async {
    // `count` alone in its component is about `List(Rose)` only, so its
    // block is `List`'s: `List.rec`'s motive's domain is `List.{u} …` until
    // its universe is set to the member's (`List.{0} Rose`).
    final (out, _) = await build('''
module M

inductive Rose:
    node(label: ℕ, kids: List(Rose))

mutual definition count(ks: List(Rose)) → ℕ:
    match ks:
        nil ↦ 0
        cons(r, rest) ↦ count(rest) + 1

theorem count_one(r: Rose): count(cons(r, nil)) = 1
proof count_one: strategy automatic
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final status = {
      for (final r in records.cast<Map<String, Object?>>())
        r['declaration']: r['status'],
    };
    expect(status['M.count_one'], 'verified', reason: '${unproved()} $out');
  });

  test('a mutual group with different parameters is refused', () async {
    // Compiled under the first type's parameters, `B` would silently get
    // `A`'s: refused instead.
    await build('''
module M

mutual inductive A(α: Type):
    a0
    a1(b: B(α))

mutual inductive B(β: Type):
    b0(x: A(β))

theorem t(α: Type, x: A(α)): x = x
proof t: strategy automatic
''');
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('different parameters'));
  });

  test('a match at an index of its own, and cases at a numeral', () async {
    // Since 0.54.0: `head` on `Vec(ℕ, n + 1)` (nil impossible), a
    // written-out vector's inferred lengths, `cases` at the index 1 and 0.
    final (out, _) = await build('''
module M

inductive Vec(α: Type) → ℕ → Type:
    nil → Vec(α, 0)
    cons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)

definition head({n ∈ ℕ}, v: Vec(ℕ, n + 1)) → ℕ:
    match v:
        cons(x, xs) ↦ x

theorem a: head(cons(3, nil)) = 3
proof a: strategy automatic

theorem b(v: Vec(ℕ, 1)): ∃ x ∈ ℕ: v = cons(x, nil)
proof b:
    by:
        cases v with
        | cons x xs =>
          cases xs
          exact ⟨x, rfl⟩

theorem c(v: Vec(ℕ, 0)): v = nil
proof c:
    by:
        cases v
        rfl
''');
    expect(out, contains('3 proved without Lean'));
  });

  test('a match at an index of its own with a reflexive field is left to '
      'Lean', () async {
    await build('''
module M

inductive W → ℕ → Type:
    leaf → W(0)
    lim({n ∈ ℕ}, f: ℕ → W(n)) → W(n + 1)

definition g({n ∈ ℕ}, w: W(n + 1)) → ℕ:
    match w:
        lim(f) ↦ 0

theorem t({n ∈ ℕ}, w: W(n + 1)): g(w) = 0
proof t: strategy automatic
''');
    expect(unproved().values.join('\n'), isNot(contains('did not check')));
  });

  test('a mutual block citing a sibling other than on a field is not '
      'native', () async {
    // Since 0.55.0 a call of a theorem of the group on a field is that
    // field's hypothesis; any other citation would be circular.
    await build('''
module M

mutual inductive Tree:
    node(label: ℕ, children: Forest)

mutual inductive Forest:
    nil
    cons(first: Tree, rest: Forest)

mutual theorem a(t: Tree): 1 = 0

mutual theorem b(f: Forest): 1 = 0

proof a:
    by:
        match t with
        | .node x f =>
          have h := b .nil
          exact h

proof b:
    by:
        match f with
        | .nil =>
          have h := b .nil
          exact h
        | .cons t g =>
          have h := a t
          exact h
''');
    // False statements, "proved" only by a circular citation: neither is
    // proved, and the group says why.
    final reasons = unproved();
    expect(reasons.keys, containsAll(['M.a', 'M.b']));
    expect(reasons.values.join('\n'), contains('other than on a field'));
  });

  test('a generic mutual block: a call not passing the shared variable on '
      'is not native (0.66.0)', () async {
    // `b ℕ []` cites `b` at another type, not the field's hypothesis (which
    // is `b α f`): circular, as in the test above.
    await build('''
module M

inductive Rose(α: Type):
    node(label: α, kids: List(Rose(α)))

mutual theorem a(α: Type, r: Rose(α)): 1 = 0

mutual theorem b(α: Type, ks: List(Rose(α))): 1 = 0

proof a:
    by:
        match r with
        | .node x ks =>
          have h := b ℕ []
          exact h

proof b:
    by:
        match ks with
        | .nil =>
          have h := b ℕ []
          exact h
        | .cons r rest =>
          have h := a α r
          exact h
''');
    final reasons = unproved();
    expect(reasons.keys, containsAll(['M.a', 'M.b']));
    expect(reasons.values.join('\n'), contains('other than on a field'));
  });

  test('a generic mutual block rebinding a shared variable is not native '
      '(0.66.0)', () async {
    // The arm names the label `T`, so `b T ks` passes the label, not the
    // shared `T`: it is no hypothesis about the shared one.
    await build('''
module M

inductive Rose(α: Type):
    node(label: α, kids: List(Rose(α)))

mutual theorem a(T: Type, r: Rose(T)): 1 = 0

mutual theorem b(T: Type, ks: List(Rose(T))): 1 = 0

proof a:
    by:
        match r with
        | .node T ks =>
          have h := b T ks
          exact h

proof b:
    by:
        match ks with
        | .nil =>
          have h := b ℕ []
          exact h
        | .cons r rest =>
          have h := a T r
          exact h
''');
    final reasons = unproved();
    expect(reasons.keys, contains('M.a'));
    expect(reasons.values.join('\n'), contains('rebinding the shared'));
  });

  test('a generic mutual group proves natively (0.66.0)', () async {
    // The shared `α` is opened once, the block recursor at `Rose α`.
    final (out, _) = await build('''
module M

inductive Rose(α: Type):
    node(label: α, kids: List(Rose(α)))

mutual definition count(α: Type, r: Rose(α)) → ℕ:
    match r:
        node(_, ks) ↦ counts(α, ks) + 1

mutual definition counts(α: Type, ks: List(Rose(α))) → ℕ:
    match ks:
        nil ↦ 0
        cons(r, rest) ↦ count(α, r) + counts(α, rest)

mutual theorem count_pos(α: Type, r: Rose(α)): 0 < count(α, r)

mutual theorem counts_nonneg(α: Type, ks: List(Rose(α))): 0 ≤ counts(α, ks)

proof count_pos:
    by:
        match r with
        | .node x ks =>
          have ih := counts_nonneg α ks
          simp only [count]
          omega

proof counts_nonneg:
    by:
        match ks with
        | .nil => simp only [counts]
        | .cons r rest =>
          have ih₁ := count_pos α r
          have ih₂ := counts_nonneg α rest
          omega
''');
    expect(out, contains('2 proved without Lean'), reason: '${unproved()}');
  });

  test('a mutual group under a shared value, by `strategy induction` '
      '(0.68.0)', () async {
    // The shared `n` opened once; each case proved by the portfolio under
    // it, its fields and hypotheses (the siblings at `n` and a field).
    final (out, _) = await build('''
module M

mutual inductive Tree:
    node(label: ℕ, children: Forest)

mutual inductive Forest:
    nil
    cons(first: Tree, rest: Forest)

mutual definition size(t: Tree) → ℕ:
    match t:
        node(_, f) ↦ sizeF(f) + 1

mutual definition sizeF(f: Forest) → ℕ:
    match f:
        nil ↦ 0
        cons(t, g) ↦ size(t) + sizeF(g)

mutual theorem a(n ∈ ℕ, t: Tree): n < n + size(t)

mutual theorem b(n ∈ ℕ, f: Forest): n ≤ n + sizeF(f)

proof a: strategy induction(on = t)

proof b: strategy induction(on = f)
''');
    expect(out, contains('2 proved without Lean'), reason: '${unproved()}');
  });

  test('mutual blocks: other blocks as before, comments, nested and inline '
      'arms', () async {
    // Since 0.55.0's review: a mutual theorem's block that is no `match x
    // with` (`omega`) is run as any block; a comment naming a sibling is no
    // citation; the top-level arm is taken, not a nested one; an inline
    // first tactic and a `have … := by` block keep their structure; a
    // `match` that `cases` declines goes to the prover.
    final (out, _) = await build('''
module M

mutual inductive Tree:
    node(label: ℕ, children: Forest)

mutual inductive Forest:
    nil
    cons(first: Tree, rest: Forest)

mutual definition size(t: Tree) → ℕ:
    match t:
        node(_, f) ↦ sizeF(f) + 1

mutual definition sizeF(f: Forest) → ℕ:
    match f:
        nil ↦ 0
        cons(t, g) ↦ size(t) + sizeF(g)

mutual theorem a(t: Tree): 0 ≤ size(t)

mutual theorem b(f: Forest): 0 ≤ sizeF(f)

proof a:
    by:
        omega

proof b:
    by:
        omega

mutual theorem c(t: Tree): 0 < size(t)

mutual theorem d(f: Forest): 0 ≤ sizeF(f)

proof c:
    by:
        match t with
        | .node x f =>
          -- d on the children is not even needed here
          simp [size]

proof d:
    by:
        match f with
        | .cons t g =>
          have ih := d g
          match g with
          | .nil => omega
          | .cons u h => omega
        | .nil => have h : 0 ≤ 0 := by
            omega
          exact h

theorem e(x: Tree, h: 0 < size(x)): 0 < size(x)

proof e:
    by:
        match x with
        | .node a f => exact h
''', json: true);
    final records = (jsonDecode(out) as Map)['records'] as List;
    final notVerified = [
      for (final r in records.cast<Map>())
        if (r['status'] != 'verified') r['declaration'],
    ];
    expect(notVerified, isEmpty, reason: unproved().toString());
  });

  test('a mutual group without a function per type says why', () async {
    // Since 0.53.0: the block recursor takes one motive per type; a group
    // defining only the forest's function is left to Lean.
    await build('''
module M

mutual inductive Tree:
    node(children: Forest)

mutual inductive Forest:
    nil
    cons(first: Tree, rest: Forest)

mutual definition count(f: Forest) → ℕ:
    match f:
        nil ↦ 0
        cons(t, g) ↦ count(g) + 1

theorem t: count(nil) = 0
proof t: strategy automatic
''');
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('one definition per type of the block'));
  });

  test('a constructor of a type not compiled says why', () async {
    // A field over ℂ is outside the fragment (no snapshot has `Complex`):
    // the statement meets the constructor `empty` first, and still gets
    // the type's reason.
    await build('''
module M

inductive Box:
    empty
    full(z ∈ ℂ)

theorem t: empty = empty
proof t: strategy automatic
''');
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('Box.empty'));
    expect(reasons, contains('is not compiled natively'));
  });

  test(
    'a pre-0.11.0 native certificate (explicit parameters) still links',
    () async {
      // 0.10.0 wrote a native constructor's type parameters as explicit;
      // since 0.11.0 they are implicit, as Lean's. Rewrite a fresh native
      // certificate to the old form, and verify it strictly offline.
      await build('''
module M

inductive Tree(α: Type):
    leaf
    node(left: Tree(α), value ∈ α, right: Tree(α))

definition size(t: Tree(α)) → ℕ:
    match t:
        leaf ↦ 0
        node(l, v, r) ↦ size(l) + 1 + size(r)

theorem size_leaf_node(v ∈ ℕ): size(node(leaf, v, leaf)) = 1
proof size_leaf_node: strategy automatic
''');
      final native = p.join(tmp.path, 'generated', 'certificate-native');
      final lean = Directory(p.join(tmp.path, 'generated', 'certificate'))
        ..createSync(recursive: true);
      final lines = File(p.join(native, 'certificate.plcert'))
          .readAsLinesSync();
      // Each `D CTOR name type induct …` of `M.Tree` (the certificate
      // also holds the Init snapshot's): its type's outer Π (the
      // parameter α), implicit `f i`, back to explicit `f d`.
      String nameId(String parent, String component) => lines
          .firstWhere((l) => l == 'N ${l.split(' ')[1]} $parent s "$component"')
          .split(' ')[1];
      final tree = nameId(nameId('0', 'M'), 'Tree');
      final ctorTypes = {
        for (final l in lines)
          if (l.startsWith('D CTOR ') && l.split(' ')[4] == tree)
            l.split(' ')[3],
      };
      var rewritten = 0;
      final old = [
        for (final l in lines)
          if (l.startsWith('E ') &&
              ctorTypes.contains(l.split(' ')[1]) &&
              l.split(' ')[2] == 'f' &&
              l.split(' ')[3] == 'i')
            () {
              rewritten++;
              final parts = l.split(' ')..[3] = 'd';
              return parts.join(' ');
            }()
          else
            l,
      ];
      expect(rewritten, 2, reason: 'leaf and node');
      File(p.join(lean.path, 'certificate.plcert'))
          .writeAsStringSync('${old.join('\n')}\n');
      for (final f in ['manifest.json', 'search.json']) {
        File(p.join(native, f)).copySync(p.join(lean.path, f));
      }
      final out = StringBuffer(), err = StringBuffer();
      final code = await runCli(
        ['verify', tmp.path, '--offline'],
        out: out,
        err: err,
      );
      expect(code, 0, reason: '$out$err');
      expect('$out', contains('1 verified'));
    },
  );

  test('instance laws are proved natively, and link by hash', () async {
    // `associative` is stated through a law (unfolded, its λ field
    // β-reduced); `left_unit` directly. Both by linear arithmetic.
    final (out, err) = await build('''
module M

law associative(α: Type, op: α → α → α):
    ∀ a, b, c ∈ α: op(op(a, b), c) = op(a, op(b, c))

structure Monoid:
    carrier: Type
    op: carrier → carrier → carrier
    unit: carrier
    laws:
        associative(carrier, op)
        left_unit: ∀ a ∈ carrier: op(unit, a) = a

instance NatAdd: Monoid:
    carrier := ℕ
    op := λ a, b ↦ a + b
    unit := 0
    laws:
        associative: strategy automatic
        left_unit: strategy automatic
''', json: true);
    expect(err, contains('Native: 2 proved without Lean'), reason: err);
    final records = (jsonDecode(out) as Map)['records'] as List;
    for (final r in records.cast<Map<String, Object?>>()) {
      expect(r['status'], 'verified', reason: '$r');
      expect(r['link'], 'hash', reason: '$r');
    }
  });

  test('an equation is elaborated at its inferred type', () async {
    // `=` takes its carrier from the kernel: here `Prop`, proved by rfl.
    final (_, err) = await build(
      'module M\n\ntheorem t(p ∈ Prop): p = p\nproof t: strategy automatic\n',
      json: true,
    );
    expect(err, contains('Native: 1 proved without Lean'));
  });

  test(
    'a step that reads the matched parameter itself is not compiled',
    () async {
      // In Lean f(4) = 4 + f(2) = 4 + 2 + f(0) = 6. A shared `Nat.rec` step
      // reading the outer `n` would add 4 each time (8): such a step is
      // refused, so neither statement is proved natively, and the false one
      // never is.
      for (final value in [6, 8]) {
        for (final arms in [
          '        0 ↦ 0\n        1 ↦ 0\n        k + 2 ↦ n + f(k)\n',
          '        0 ↦ 0\n        k + 1 ↦ n + f(k)\n',
        ]) {
          await build(
            'module M\n'
            '\n'
            'definition f(n ∈ ℕ) → ℕ:\n'
            '    match n:\n'
            '$arms'
            '\n'
            'theorem t: f(4) = $value\n'
            'proof t: strategy automatic\n',
          );
          expect(
            unproved().values.join('\n'),
            contains('mentions the matched parameter itself'),
            reason: '$arms = $value',
          );
        }
      }
    },
  );

  test('says why a definition it depends on did not compile', () async {
    await build('''
module M

definition f(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ 1
        2 ↦ 2
        3 ↦ 3
        4 ↦ 4
        k + 5 ↦ f(k)

theorem t(n ∈ ℕ): f(n) = f(n)
proof t: strategy automatic
''');
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('which is not compiled natively: '));
  });
}
