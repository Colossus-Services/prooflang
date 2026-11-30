// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'native_prover.dart';

// ===================================================================
// ℕ: linear combinations of any number of facts (since 0.32.0).
//
// [NativeProver._leFrom] proves `L ≤ R` from a combination `∑ cᵢ (loᵢ ≤
// hiᵢ)` by trying one or two facts with small coefficients. Fibonacci's
// bound needs four (`fib(n) = fib(k) + fib(k + 1)`, `fib(k) < 2^k`,
// `fib(k + 1) < 2^(k + 1)`, `2^(k + 1) = 2 · 2^k`, …). Over ℕ the check
// [NativeProver._leCombination] makes is linear validity of
//
//     L + ∑ cᵢ hiᵢ ≤ R + ∑ cᵢ loᵢ,
//
// which holds for all values of the atoms (each ≥ 0) exactly when every
// coefficient of `(R − L) + ∑ cᵢ (loᵢ − hiᵢ)`, the constant included, is
// nonnegative. So the coefficients are a nonnegative solution of a linear
// system, one row per monomial with a slack each, which the exact simplex
// (`native_simplex.dart`) finds: [_NaturalArithmetic._leByProgramme]. The
// search is untrusted, as ever: [NativeProver._leCombination] builds the
// proof and checks it by reflection.

/// The most facts [_NaturalArithmetic._leByProgramme] combines (the
/// newest): the simplex is cheap, but each fact's form is read by the
/// kernel's definitional equality on atoms.
const _maxProgrammeFacts = 12;

/// The largest common denominator [_NaturalArithmetic._leByProgramme]
/// scales a fractional solution by.
const _maxProgrammeScale = 64;

/// The most subtractions [_NaturalArithmetic._subtractionFacts] gives
/// facts for: each costs a linear proof of its side condition.
const _maxSubtractions = 4;

/// The most `a ≠ b` hypotheses [_NaturalArithmetic._byDisequalities]
/// splits on: each doubles the cases.
const _maxDisequalitySplits = 2;

/// The most `a / b`, `a % b` pairs [_NaturalArithmetic._natDivisionFacts]
/// gives facts for.
const _maxNatDivisionPairs = 4;

/// The most values [_NaturalArithmetic._natBoundedCases] splits a term
/// into (one case each).
const _maxNatBoundedCases = 12;

extension _NaturalArithmetic on NativeProver {
  /// `L ≤ R` over ℕ by contradiction: `R < L` (that is `R + 1 ≤ L`) joins
  /// [les], and `1 ≤ 0` follows by a combination (the simplex, see
  /// [_leByProgramme]); then `Nat.le_of_not_lt`. Null when it does not.
  /// Over ℕ the negation is tight: `1 ≤ q` fails exactly when `q ≤ 0`,
  /// which the rational simplex then refutes with `2q ≥ 1`, where it could
  /// not prove `q ≥ 1` from `2q ≥ 1` directly (since 0.33.0: `n / 2 ≥ 1`
  /// from `n ≥ 1` and `n % 2 = 0`, as Lean's `omega` has it). For
  /// [NativeProver._fromHypotheses], near the top of `_close`, last.
  Expr? _leByContradiction(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(Expr, Expr, Expr)> les,
    List<int> sources,
  ) {
    final nat = NativeProver._c('Nat');
    final lt = mkApp(NativeProver._c('LT.lt', [Level.zero]), [
      nat,
      NativeProver._c('instLTNat'),
      r,
      l,
    ]);
    final h = tc.mkLocal(KName.parse('h'), lt);
    final c = _comparison(tc, lt);
    if (c == null) return null;
    final (_, lo, hi) = c;
    final source = sources.fold(0, (a, b) => a > b ? a : b) + 1;
    final oneLeZero = _leFrom(
      tc,
      NativeProver._numeral(1),
      NativeProver._numeral(0),
      [...les, (lo, hi, h)],
      [...sources, source],
      programme: true,
    );
    if (oneLeZero == null) return null;
    final falsity = mkApp(NativeProver._c('Nat.not_succ_le_zero'), [
      NativeProver._numeral(0),
      oneLeZero,
    ]);
    return mkApp(NativeProver._c('Nat.le_of_not_lt'), [
      r,
      l,
      tc.lamOver([h], falsity),
    ]);
  }

  /// Facts of division for each `a / b` or `a % b` over ℕ in [goal]
  /// (outside binders, the first [_maxNatDivisionPairs] pairs): `b * (a /
  /// b) + a % b = a` (`Nat.div_add_mod`), and for a positive numeral `b`
  /// also `a % b < b` (`Nat.mod_lt`, its premise by `decide`), as (proof,
  /// type). The linear closers read `a / b` and `a % b` as atoms; with
  /// these they see `n = 2 * (n / 2)` from `n % 2 = 0`, as Lean's `omega`
  /// does (since 0.33.0, as ℤ's `_intDivisionFacts` since 0.30.0). For
  /// [NativeProver._fromHypotheses], near the top of `_close`.
  List<(Expr, Expr)> _natDivisionFacts(TypeChecker tc, Expr goal) {
    final pairs = <(Expr, Expr)>[];
    void visit(Expr e) {
      if (e.hasLooseBVars || pairs.length == _maxNatDivisionPairs) return;
      final (h, xs) = appSpine(e);
      if (h is Const &&
          ('${h.name}' == 'HDiv.hDiv' || '${h.name}' == 'HMod.hMod') &&
          xs.length == 6 &&
          _isNat(xs[0]) &&
          !pairs.any((p) => p.$1 == xs[4] && p.$2 == xs[5])) {
        pairs.add((xs[4], xs[5]));
      }
      xs.forEach(visit);
    }

    visit(goal);
    final out = <(Expr, Expr)>[];
    for (final (a, b) in pairs) {
      final identity = mkApp(NativeProver._c('Nat.div_add_mod'), [a, b]);
      out.add((identity, tc.infer(identity)));
      final d = NativeProver._literalOf(b);
      if (d == null || d <= BigInt.zero) continue;
      // `Nat.mod_lt a {b} (premise)`: the premise read off the lemma.
      final partial = mkApp(NativeProver._c('Nat.mod_lt'), [a, b]);
      final type = tc.whnf(tc.infer(partial));
      if (type is! Pi) continue;
      final premise = _decide(tc, type.type);
      if (premise == null) continue;
      final fact = App(partial, premise);
      out.add((fact, tc.infer(fact)));
    }
    return out;
  }

  /// A proof of a disjunction `t = c₀ ∨ t = c₁ ∨ …` over ℕ (one term `t`,
  /// numerals covering a range `lo … hi` with no gaps, in any order) from
  /// bounds `lo ≤ t` and `t ≤ hi` that [NativeProver._close] proves (at
  /// the depth that does not split again), or null: `n = 1 ∨ n = 2` from
  /// `n ≥ 1` and `n < 3` (Lean's `omega`, since 0.32.0). Case by case, as
  /// `_intBoundedCases` over ℤ: `t < v + 1 ∨ t ≥ v + 1` (`Nat.lt_or_ge`);
  /// in the first case `t = v` (`Nat.le_antisymm`), in the second the next
  /// value. A closer of [NativeProver._close], near the top.
  Expr? _natBoundedCases(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final disjuncts = <Expr>[];
    var rest = goal;
    while (true) {
      final (h, xs) = appSpine(tc.whnfCore(rest));
      if (h is Const && '${h.name}' == 'Or' && xs.length == 2) {
        disjuncts.add(xs[0]);
        rest = xs[1];
      } else {
        disjuncts.add(rest);
        break;
      }
    }
    if (disjuncts.length < 2 || disjuncts.length > _maxNatBoundedCases) {
      return null;
    }
    Expr? term;
    final values = <BigInt>[];
    for (final d in disjuncts) {
      final (h, xs) = appSpine(tc.whnfCore(d));
      if (h is! Const || '${h.name}' != 'Eq' || xs.length != 3) return null;
      if (!_isNat(xs[0])) return null;
      final v = NativeProver._literalOf(xs[2]);
      if (v == null) return null;
      if (term != null && !NativeProver._defEqWithin(tc, term, xs[1])) {
        return null;
      }
      term ??= xs[1];
      values.add(v);
    }
    final t = term!;
    final lo = values.reduce((a, b) => a < b ? a : b);
    final hi = values.reduce((a, b) => a > b ? a : b);
    if (hi - lo + BigInt.one != BigInt.from(values.toSet().length)) {
      return null;
    }
    final nat = NativeProver._c('Nat');
    Expr numeral(BigInt v) => NativeProver._numeral(v.toInt());
    Expr le(Expr a, Expr b) => mkApp(NativeProver._c('LE.le', [Level.zero]), [
      nat,
      NativeProver._c('instLENat'),
      a,
      b,
    ]);
    Expr lt(Expr a, Expr b) => mkApp(NativeProver._c('LT.lt', [Level.zero]), [
      nat,
      NativeProver._c('instLTNat'),
      a,
      b,
    ]);
    Expr ge(Expr a, Expr b) => mkApp(NativeProver._c('GE.ge', [Level.zero]), [
      nat,
      NativeProver._c('instLENat'),
      a,
      b,
    ]);
    // [p], a proof of disjunct [i] of [disjunction] (right-nested), as a
    // proof of [disjunction].
    Expr inject(Expr disjunction, int i, Expr p) {
      final (h, xs) = appSpine(tc.whnfCore(disjunction));
      if (h is! Const || '${h.name}' != 'Or' || xs.length != 2) return p;
      return i == 0
          ? mkApp(NativeProver._c('Or.inl'), [xs[0], xs[1], p])
          : mkApp(NativeProver._c('Or.inr'), [
              xs[0],
              xs[1],
              inject(xs[1], i - 1, p),
            ]);
    }

    // `t = v` from `t ≤ v` and [atLeast] (`v ≤ t`), as the disjunct of v.
    Expr equal(BigInt v, Expr atMost, Expr atLeast) => inject(
      goal,
      values.indexOf(v),
      mkApp(NativeProver._c('Nat.le_antisymm'), [
        t,
        numeral(v),
        atMost,
        atLeast,
      ]),
    );

    // A bound: by the closers below the depth that splits again, else
    // with the facts of `/` and `%` (`n % 2 ≤ 1`, from `n % 2 < 2`).
    Expr? bound(Expr comparison, List<FVar> context) =>
        _close(tc, comparison, context, 2) ??
        _fromHypotheses(tc, comparison, context, shallow: true);

    // The goal from [atLeast] (`v ≤ t`) under [context].
    Expr? from(BigInt v, Expr atLeast, List<FVar> context) {
      if (v == hi) {
        final atMost = bound(le(t, numeral(hi)), context);
        return atMost == null ? null : equal(v, atMost, atLeast);
      }
      final next = numeral(v + BigInt.one);
      final below = tc.mkLocal(KName.parse('h'), lt(t, next));
      final atMost = bound(le(t, numeral(v)), [...context, below]);
      if (atMost == null) return null;
      final above = tc.mkLocal(KName.parse('h'), ge(t, next));
      final later = from(v + BigInt.one, above, [...context, above]);
      if (later == null) return null;
      return mkApp(NativeProver._c('Or.elim'), [
        lt(t, next),
        ge(t, next),
        goal,
        mkApp(NativeProver._c('Nat.lt_or_ge'), [t, next]),
        tc.lamOver([below], equal(v, atMost, atLeast)),
        tc.lamOver([above], later),
      ]);
    }

    final atLeast = bound(le(numeral(lo), t), hyps);
    if (atLeast == null) return null;
    final proof = from(lo, atLeast, hyps);
    if (proof == null) return null;
    try {
      tc.infer(proof);
    } on KernelError {
      return null;
    }
    return proof;
  }

  /// A proof of [goal] from [hyps] with each of their `a ≠ b` over ℕ split
  /// into `a < b ∨ a > b` (`Nat.lt_or_gt_of_ne`, the first
  /// [_maxDisequalitySplits]), every case closed by [NativeProver._close]
  /// below the depth that splits again; null when no `≠` is there, or a
  /// case does not close. Linear arithmetic reads no `≠`, Lean's `omega`
  /// splits it (since 0.32.0: `d < m` from `d ≤ m` and `d ≠ m`, `d ≥ 2`
  /// from `d ≠ 0` and `d ≠ 1`). A closer of [NativeProver._close], near
  /// the top, for a comparison over ℕ only: on any other goal the cases'
  /// closes, below the depth of the ℤ and ℝ closers, would only fail.
  Expr? _byDisequalities(TypeChecker tc, Expr goal, List<FVar> hyps) {
    if (_comparison(tc, goal) == null) return null;
    final splits = <(Expr, Expr, Expr)>[];
    for (final (proof, type) in _facts(tc, hyps)) {
      final (h, xs) = appSpine(tc.whnfCore(type));
      if (h is Const &&
          '${h.name}' == 'Ne' &&
          xs.length == 3 &&
          _isNat(xs[0])) {
        splits.add((xs[1], xs[2], proof));
        if (splits.length == _maxDisequalitySplits) break;
      }
    }
    if (splits.isEmpty) return null;
    final nat = NativeProver._c('Nat');
    Expr lt(Expr a, Expr b) => mkApp(NativeProver._c('LT.lt', [Level.zero]), [
      nat,
      NativeProver._c('instLTNat'),
      a,
      b,
    ]);
    Expr gt(Expr a, Expr b) => mkApp(NativeProver._c('GT.gt', [Level.zero]), [
      nat,
      NativeProver._c('instLTNat'),
      a,
      b,
    ]);
    // The goal under [context], the splits from [i] on still to make.
    Expr? split(int i, List<FVar> context) {
      if (i == splits.length) {
        // Below the depth of this closer: no split again.
        return _close(tc, goal, context, 2);
      }
      final (a, b, ne) = splits[i];
      final below = tc.mkLocal(KName.parse('h'), lt(a, b));
      final whenBelow = split(i + 1, [...context, below]);
      if (whenBelow == null) return null;
      final above = tc.mkLocal(KName.parse('h'), gt(a, b));
      final whenAbove = split(i + 1, [...context, above]);
      if (whenAbove == null) return null;
      return mkApp(NativeProver._c('Or.elim'), [
        lt(a, b),
        gt(a, b),
        goal,
        mkApp(NativeProver._c('Nat.lt_or_gt_of_ne'), [a, b, ne]),
        tc.lamOver([below], whenBelow),
        tc.lamOver([above], whenAbove),
      ]);
    }

    return split(0, hyps);
  }

  /// For each truncated subtraction `a - b` over ℕ in [goal] (outside
  /// binders, the first [_maxSubtractions]) whose `b ≤ a` follows from
  /// [les] ([NativeProver._leFrom], or alone), the equation `a - b + b = a`
  /// (`Nat.sub_add_cancel`), as `(left, right, proof)`. The linear closers
  /// read `a - b` as an atom; with this fact they see `n - 2 + 2 = n` from
  /// `n ≥ 2`, as Lean's `omega` does (since 0.32.0: a witness `n - 2`).
  /// For [NativeProver._fromHypotheses].
  List<(Expr, Expr, Expr)> _subtractionFacts(
    TypeChecker tc,
    Expr goal,
    List<(Expr, Expr, Expr)> les,
    List<int> sources,
  ) {
    // Each subtraction as written (`a - b`, its instances Lean's), `a`, `b`.
    final found = <(Expr, Expr, Expr)>[];
    void visit(Expr e) {
      if (e.hasLooseBVars || found.length == _maxSubtractions) return;
      final (h, xs) = appSpine(e);
      if (h is Const &&
          '${h.name}' == 'HSub.hSub' &&
          xs.length == 6 &&
          _isNat(xs[0]) &&
          !found.any((f) => f.$1 == e)) {
        found.add((e, xs[4], xs[5]));
      }
      xs.forEach(visit);
    }

    visit(goal);
    final out = <(Expr, Expr, Expr)>[];
    for (final (difference, a, b) in found) {
      // `b ≤ a`: valid alone, or from the hypotheses.
      final side =
          _linearValid(tc, false, b, a) ??
          (les.isEmpty ? null : _leFrom(tc, b, a, les, sources));
      if (side == null) continue;
      final proof = mkApp(NativeProver._c('Nat.sub_add_cancel'), [a, b, side]);
      out.add((NativeProver._add(difference, b), a, proof));
    }
    return out;
  }

  /// [e] over ℕ as a linear form in [atoms] (shared, growing; an atom
  /// matches an earlier one by identity, then bounded definitional
  /// equality): numerals, `+`, `*` by a numeral, `Nat.succ`; anything else
  /// (a product of atoms, an application) is an atom, and a power with a
  /// numeral base reads as the kernel's linear normal form reads it
  /// ([NativeProver._reify], [NativeProver._pow]: `2^(k + 1)` as `2 · 2^k`,
  /// `2^(k + 1 + 2)` as `4 · (2 · 2^k)`, a power left after a successor's
  /// one step an atom), so the
  /// coefficients found here pass the kernel's check. Null past
  /// [_maxRealMonomials]. For [_leByProgramme], on the goal and each fact.
  _RealPolynomial? _natLinearForm(TypeChecker tc, Expr e, List<Expr> atoms) {
    final beta = NativeProver._betaHead(tc, e);
    if (!identical(beta, e)) return _natLinearForm(tc, beta, atoms);
    final k = NativeProver._literalOf(e);
    if (k != null) return _RealArithmetic._realConstant(Rational(k));
    _RealPolynomial atom() {
      var i = atoms.indexOf(e);
      if (i < 0) {
        i = atoms.indexWhere((a) => NativeProver._defEqWithin(tc, a, e));
      }
      if (i < 0) {
        atoms.add(e);
        i = atoms.length - 1;
      }
      return {'$i': Rational.one};
    }

    final (h, xs) = appSpine(e);
    if (h is! Const) return atom();
    switch ('${h.name}') {
      case 'HAdd.hAdd' when xs.length == 6 && _isNat(xs[0]):
        final a = _natLinearForm(tc, xs[4], atoms);
        final b = _natLinearForm(tc, xs[5], atoms);
        return a == null || b == null
            ? null
            : _RealArithmetic._realSum(a, b, Rational.one);
      case 'HMul.hMul' when xs.length == 6 && _isNat(xs[0]):
        // Linear only with a numeral side.
        final (c, other) = switch ((
          NativeProver._literalOf(xs[4]),
          NativeProver._literalOf(xs[5]),
        )) {
          (final c?, _) => (c, xs[5]),
          (_, final c?) => (c, xs[4]),
          _ => (null, null),
        };
        if (c == null) return atom();
        final p = _natLinearForm(tc, other!, atoms);
        if (p == null) return null;
        return {
          for (final m in p.entries)
            if (!(m.value * Rational(c)).isZero) m.key: m.value * Rational(c),
        };
      case 'Nat.succ' when xs.length == 1:
        final p = _natLinearForm(tc, xs[0], atoms);
        return p == null
            ? null
            : _RealArithmetic._realSum(
                p,
                _RealArithmetic._realConstant(Rational.one),
                Rational.one,
              );
      // `b ^ e` with a numeral base, as the kernel's linear form reads it
      // ([NativeProver._pow]): a numeral exponent computes; `x + c` is
      // `b^c · b^x`, `b^x` an atom; a successor `b · b^x`.
      case 'HPow.hPow' when xs.length == 6 && _isNat(xs[0]):
        final base = NativeProver._literalOf(xs[4]);
        if (base == null) return atom();
        final exponent = NativeProver._literalOf(xs[5]);
        if (exponent != null) {
          return exponent > BigInt.from(NativeProver._maxExpandedExponent)
              ? atom()
              : _RealArithmetic._realConstant(
                  Rational(base.pow(exponent.toInt())),
                );
        }
        // `c · b^x`, `b^x` read again after `x + c` (as the kernel's form
        // does), an atom after a successor (the kernel's one step).
        _RealPolynomial? again(BigInt c, Expr x) {
          final p = _natLinearForm(tc, mkApp(h, [...xs.take(5), x]), atoms);
          return p == null
              ? null
              : {for (final m in p.entries) m.key: m.value * Rational(c)};
        }

        _RealPolynomial scaled(BigInt c, Expr x) {
          final power = mkApp(h, [...xs.take(5), x]);
          var i = atoms.indexOf(power);
          if (i < 0) {
            i = atoms.indexWhere(
              (a) => NativeProver._defEqWithin(tc, a, power),
            );
          }
          if (i < 0) {
            atoms.add(power);
            i = atoms.length - 1;
          }
          return {'$i': Rational(c)};
        }

        final (add, ys) = appSpine(xs[5]);
        if (add is Const &&
            '${add.name}' == 'HAdd.hAdd' &&
            ys.length == 6 &&
            NativeProver._literalOf(ys[4]) == null) {
          final c = NativeProver._literalOf(ys[5]);
          if (c != null &&
              c > BigInt.one &&
              c <= BigInt.from(NativeProver._maxExpandedExponent)) {
            return again(base.pow(c.toInt()), ys[4]);
          }
        }
        final (succ, zs) = appSpine(tc.whnf(xs[5]));
        if (succ is Const && '${succ.name}' == 'Nat.succ' && zs.length == 1) {
          return scaled(base, zs[0]);
        }
        return atom();
    }
    return atom();
  }

  /// `L ≤ R` ([l], [r]) from a combination of any of [les] (`(lo, hi,
  /// proof of lo ≤ hi)`, the newest [_maxProgrammeFacts] of them), its
  /// natural coefficients found by the simplex (see the section comment),
  /// or null when there are none, or only fractional ones. For
  /// [NativeProver._leFrom], when one or two facts do not suffice.
  Expr? _leByProgramme(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(Expr, Expr, Expr)> les,
  ) {
    if (les.length < 3) return null; // one or two: [_leFrom] tried them
    final facts = les.length > _maxProgrammeFacts
        ? les.sublist(les.length - _maxProgrammeFacts)
        : les;
    final atoms = <Expr>[];
    _RealPolynomial? difference(Expr a, Expr b) {
      final pa = _natLinearForm(tc, a, atoms);
      final pb = _natLinearForm(tc, b, atoms);
      return pa == null || pb == null
          ? null
          : _RealArithmetic._realSum(pa, pb, -Rational.one);
    }

    final goal = difference(r, l);
    if (goal == null) return null;
    final rows = <_RealPolynomial>[];
    for (final (lo, hi, _) in facts) {
      final d = difference(lo, hi);
      if (d == null) return null;
      rows.add(d);
    }
    final monomials = {...goal.keys, for (final d in rows) ...d.keys}.toList();
    final k = rows.length, m = monomials.length;
    // ∑ cᵢ dᵢ[μ] − s_μ = −goal[μ], for each monomial μ: cᵢ, s_μ ≥ 0.
    final system = [
      for (var j = 0; j < m; j++)
        [
          for (final d in rows) d[monomials[j]] ?? Rational.zero,
          for (var s = 0; s < m; s++) s == j ? -Rational.one : Rational.zero,
          -(goal[monomials[j]] ?? Rational.zero),
        ],
    ];
    final solution = nonnegativeSolution(system);
    if (solution == null) return null;
    // A fractional vertex: every coefficient times their common
    // denominator `D` combines to `D·L ≤ D·R` (the form is `D` times a
    // nonnegative one), and `D` cancels (`Nat.le_of_mul_le_mul_left`).
    var scale = BigInt.one;
    for (var i = 0; i < k; i++) {
      final d = solution[i].denominator;
      scale = scale * d ~/ scale.gcd(d);
    }
    if (scale > BigInt.from(_maxProgrammeScale)) return null;
    final pick = <(int, (Expr, Expr, Expr))>[];
    for (var i = 0; i < k; i++) {
      final c = solution[i] * Rational(scale);
      if (c.isZero) continue;
      pick.add((c.numerator.toInt(), facts[i]));
    }
    if (pick.isEmpty) return null;
    if (scale == BigInt.one) return _leCombination(tc, l, r, pick);
    final d = NativeProver._numeral(scale.toInt());
    final scaled = _leCombination(
      tc,
      NativeProver._mul(d, l),
      NativeProver._mul(d, r),
      pick,
    );
    if (scaled == null) return null;
    final positive = _decide(
      tc,
      mkApp(NativeProver._c('LT.lt', [Level.zero]), [
        NativeProver._c('Nat'),
        NativeProver._c('instLTNat'),
        NativeProver._numeral(0),
        d,
      ]),
    );
    if (positive == null) return null;
    return mkApp(NativeProver._c('Nat.le_of_mul_le_mul_left'), [
      l,
      r,
      d,
      scaled,
      positive,
    ]);
  }
}
