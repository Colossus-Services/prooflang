// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'native_prover.dart';

// ===================================================================
// ℤ closers of [NativeProver._close] (since 0.30.0), for number theory
// over the integers, beside the linear (`_intLinear`) and ring
// (`_intRing`) ones of native_prover.dart:
//
// - `_intLinearCombination`: an equation as a combination of equations
//   (below);
// - `_intRingBySubstitution`: variables replaced by their equations, then
//   a ring identity (Lean's `subst_vars; ring`);
// - `_intDivisionFacts`: the facts of `a / b` and `a % b`, which the
//   linear closers read as atoms (Lean's `omega` knows them);
// - `_intBoundedCases`: `t = c₀ ∨ … ∨ t = cₙ` case by case from bounds;
// - `_intNotEqual`: `a ≠ b` from a strict order.
//
// **Equations as linear combinations of equations.** `linarith` over ℤ
// with products as atoms: from `a - b = n * k` and
// `c - d = n * m`, `a + c - (b + d) = n * (k + m)`. The linear closer
// (`_intLinear`, Init's cutsat engine) reads `n * k` and `n * (k + m)` as
// two unrelated atoms, so it cannot; ring normalisation alone cannot use
// the hypotheses. Here the goal `L = R` is a combination `∑ cᵢ (lᵢ - rᵢ)`
// of the equations `lᵢ = rᵢ`, as polynomials in the atoms (the
// coefficients found by exact Gaussian elimination, integers only). With
//
//     F(x₁, …, xₖ) = R + ∑ cᵢ · (xᵢ - rᵢ)
//
// the proof is three steps, each checked by the kernel:
//
//     L = F(l₁, …, lₖ)          a ring identity (`_intRing`)
//       = F(r₁, …, rₖ)          each hypothesis by `congrArg`
//       = R                     a ring identity
//
// Mathlib's `linear_combination` does the same, with the coefficients
// given; here they are found.

/// The most hypotheses' equations a combination draws on (the identities
/// of `/` and `%` come on top): Gaussian elimination is cubic in them, and
/// the facts in scope are usually few.
const _maxCombinedEquations = 8;

/// The most `a / b`, `a % b` pairs [_IntegerArithmetic._intDivisionFacts]
/// gives facts for: each adds up to three facts to the linear problem.
const _maxDivisionPairs = 4;

/// The most values [_IntegerArithmetic._intBoundedCases] splits a term
/// into (one case each).
const _maxBoundedCases = 12;

extension _IntegerArithmetic on NativeProver {
  /// The integer [c] as the native elaborator writes a numeral, `@OfNat.ofNat
  /// ℤ n (instOfNat n)`, negated when [c] is negative. For the terms
  /// [_intLinearCombination] and [_intBoundedCases] build.
  static Expr _intNumeral(BigInt c) {
    final integer = NativeProver._c('Int');
    final n = NatLit(c.abs());
    final literal = mkApp(NativeProver._c('OfNat.ofNat', [Level.zero]), [
      integer,
      n,
      App(NativeProver._c('instOfNat'), n),
    ]);
    return c.isNegative
        ? mkApp(NativeProver._c('Neg.neg', [Level.zero]), [
            integer,
            NativeProver._c('Int.instNegInt'),
            literal,
          ])
        : literal;
  }

  /// `a ≤ b` and `a < b` over ℤ, with Init's instances.
  static Expr _intLe(Expr a, Expr b) => mkApp(
    NativeProver._c('LE.le', [Level.zero]),
    [NativeProver._c('Int'), NativeProver._c('Int.instLEInt'), a, b],
  );

  static Expr _intLt(Expr a, Expr b) => mkApp(
    NativeProver._c('LT.lt', [Level.zero]),
    [NativeProver._c('Int'), NativeProver._c('Int.instLTInt'), a, b],
  );

  /// A proof of a disjunction `t = c₀ ∨ t = c₁ ∨ …` over ℤ (one term `t`,
  /// numerals `cᵢ` covering a range `lo … hi` with no gaps, in any order)
  /// from bounds `lo ≤ t` and `t ≤ hi` that [NativeProver._intLinear]
  /// proves, or null: `n % 2 = 0 ∨ n % 2 = 1` from the facts of `%`
  /// (Lean's `omega`). Case by case, from `v = lo` up: `t < v + 1 ∨ v + 1
  /// ≤ t` (`Int.lt_or_le`); in the first case `t = v` (with `v ≤ t`), in
  /// the second the next value. A closer of [NativeProver._close], near
  /// the top.
  Expr? _intBoundedCases(TypeChecker tc, Expr goal, List<FVar> hyps) {
    // The disjuncts, `∨` nested to the right.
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
    if (disjuncts.length < 2 || disjuncts.length > _maxBoundedCases) {
      return null;
    }
    Expr? term;
    final values = <BigInt>[];
    for (final d in disjuncts) {
      final e = _intEquation(tc, d);
      final v = e == null ? null : NativeProver._intValue(e.$2);
      if (e == null || v == null) return null;
      if (term != null && !NativeProver._defEqWithin(tc, term, e.$1)) {
        return null;
      }
      term ??= e.$1;
      values.add(v);
    }
    final t = term!;
    final lo = values.reduce((a, b) => a < b ? a : b);
    final hi = values.reduce((a, b) => a > b ? a : b);
    if (hi - lo + BigInt.one != BigInt.from(values.toSet().length)) {
      return null;
    }
    // [p], a proof of disjunct [i] of [disjunction] (right-nested), as a
    // proof of [disjunction]: `Or.inr` i times, then `Or.inl` (none for
    // the last disjunct).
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
      mkApp(NativeProver._c('Int.le_antisymm'), [
        t,
        _intNumeral(v),
        atMost,
        atLeast,
      ]),
    );

    // The facts of `/` and `%` in the disjunction (`0 ≤ n % 2 < 2`), once
    // for every bound below: they are closed proofs, valid in each case's
    // larger context too.
    final division = _intDivisionFacts(tc, [goal]);
    Expr? linear(Expr comparison, List<FVar> context) =>
        _intLinear(tc, comparison, context, divisionFacts: division);

    // The goal from [atLeast] (`v ≤ t`) under [context].
    Expr? from(BigInt v, Expr atLeast, List<FVar> context) {
      if (v == hi) {
        final atMost = linear(_intLe(t, _intNumeral(hi)), context);
        return atMost == null ? null : equal(v, atMost, atLeast);
      }
      final next = _intNumeral(v + BigInt.one);
      final below = tc.mkLocal(KName.parse('h'), _intLt(t, next));
      final atMost = linear(_intLe(t, _intNumeral(v)), [...context, below]);
      if (atMost == null) return null;
      final above = tc.mkLocal(KName.parse('h'), _intLe(next, t));
      final later = from(v + BigInt.one, above, [...context, above]);
      if (later == null) return null;
      return mkApp(NativeProver._c('Or.elim'), [
        _intLt(t, next),
        _intLe(next, t),
        goal,
        mkApp(NativeProver._c('Int.lt_or_le'), [t, next]),
        tc.lamOver([below], equal(v, atMost, atLeast)),
        tc.lamOver([above], later),
      ]);
    }

    final atLeast = linear(_intLe(_intNumeral(lo), t), hyps);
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

  /// Facts of Euclidean division for each `a / b` or `a % b` over ℤ in
  /// [terms] (the goal and the hypotheses' types; outside binders): `b *
  /// (a / b) + a % b = a` (`Int.mul_ediv_add_emod`), and for a positive
  /// numeral `b` also `0 ≤ a % b` and `a % b < b` (`Int.emod_nonneg`,
  /// `Int.emod_lt_of_pos`, their premises by `decide`). As (proof, type),
  /// like [NativeProver._facts]: for [NativeProver._intLinear] and
  /// [_intLinearCombination], which read `a / b` and `a % b` as atoms and
  /// so see `n = 2 * (n / 2)` from `n % 2 = 0` (Lean's `omega`).
  List<(Expr, Expr)> _intDivisionFacts(TypeChecker tc, List<Expr> terms) {
    final pairs = <(Expr, Expr)>[];
    void visit(Expr e) {
      if (e.hasLooseBVars) return;
      final (h, xs) = appSpine(e);
      if (h is Const &&
          ('${h.name}' == 'HDiv.hDiv' || '${h.name}' == 'HMod.hMod') &&
          xs.length == 6 &&
          _isInt(xs[0]) &&
          _isInt(xs[1]) &&
          !pairs.any((p) => p.$1 == xs[4] && p.$2 == xs[5])) {
        pairs.add((xs[4], xs[5]));
      }
      for (final x in xs) {
        visit(x);
      }
    }

    for (final t in terms) {
      visit(t);
    }
    final out = <(Expr, Expr)>[];
    for (final (a, b) in pairs.take(_maxDivisionPairs)) {
      final identity = mkApp(NativeProver._c('Int.mul_ediv_add_emod'), [a, b]);
      out.add((identity, tc.infer(identity)));
      final d = NativeProver._intValue(b);
      if (d == null || d <= BigInt.zero) continue;
      // `lemma a {b} (premise)`: the premise (`b ≠ 0`, `0 < b`) read off
      // the lemma's own type, so it is stated as Init states it.
      for (final lemma in const ['Int.emod_nonneg', 'Int.emod_lt_of_pos']) {
        final partial = mkApp(NativeProver._c(lemma), [a, b]);
        final type = tc.whnf(tc.infer(partial));
        if (type is! Pi) continue;
        final premise = _decide(tc, type.type);
        if (premise == null) continue;
        final fact = App(partial, premise);
        out.add((fact, tc.infer(fact)));
      }
    }
    return out;
  }

  /// A proof of the equation [goal] over ℤ by replacing variables with
  /// their equations among [hyps] (`x = P` or `P = x`, `x` a local that
  /// `P` does not mention), each at most once, then a ring identity: `c =
  /// a * (k * m)` from `c = b * m` and `b = a * k` (Lean's `subst_vars;
  /// ring`). Null when no variable is replaced, or the result is no
  /// identity. As [NativeProver._ringBySubstitution] over ℕ, which
  /// replaces one; a closer of [NativeProver._close], near the top.
  Expr? _intRingBySubstitution(TypeChecker tc, Expr goal, List<FVar> hyps) {
    if (_intEquation(tc, goal) == null) return null;
    final equations = [
      for (final (proof, type) in _facts(tc, hyps))
        if (_intEquation(tc, type) case (final l, final r)) (proof, l, r),
    ];
    // Each rewrite: the goal before it, the motive's body (the goal with
    // `x` abstracted), `x`, `P`, and the proof of `x = P`.
    final rewrites = <(Expr, Expr, Expr, Expr, Expr)>[];
    final replaced = <FVar>{};
    var current = goal;
    var progress = true;
    while (progress && rewrites.length < equations.length) {
      progress = false;
      for (final (proof, l, r) in equations) {
        for (final (x, p, xEqP) in [
          (l, r, proof),
          (
            r,
            l,
            mkApp(NativeProver._c('Eq.symm', NativeProver._one), [
              NativeProver._c('Int'),
              l,
              r,
              proof,
            ]),
          ),
        ]) {
          if (x is! FVar || replaced.contains(x)) continue;
          if (NativeProver._mentions(p, x)) continue;
          if (!NativeProver._mentions(current, x)) continue;
          final body = abstractFVars(current, [x]);
          rewrites.add((current, body, x, p, xEqP));
          replaced.add(x);
          current = instantiate1(body, p);
          progress = true;
          break;
        }
        if (progress) break;
      }
    }
    if (rewrites.isEmpty) return null;
    var proof = _intRing(tc, current);
    if (proof == null) return null;
    // Back to the goal: `Eq.mpr (congrArg (λ z, goal[z]) (x = P)) proof`
    // for each rewrite, the last first.
    var after = current;
    for (final (before, body, x, p, xEqP) in rewrites.reversed) {
      final motive = Lam(KName.parse('z'), NativeProver._c('Int'), body);
      final rewrite = mkApp(
        NativeProver._c('congrArg', [
          NativeProver._one.single,
          NativeProver._one.single,
        ]),
        [NativeProver._c('Int'), Sort(Level.zero), x, p, motive, xEqP],
      );
      proof = mkApp(NativeProver._c('Eq.mpr', [Level.zero]), [
        before,
        after,
        rewrite,
        proof!,
      ]);
      after = before;
    }
    // Checked here: `x` in a dependent position makes a motive ill-typed,
    // and then the next closer should get its turn.
    try {
      tc.infer(proof!);
    } on KernelError {
      return null;
    }
    return proof;
  }

  /// A proof of the equation [goal] over ℤ with its first power `x ^ (e +
  /// 1)` rewritten to `x ^ e * x` by Init's `Int.pow_succ`, then by
  /// [NativeProver._intRing] (which rewrites the next one), or null when
  /// there is none. Not a definitional equality: `Int.pow` goes through
  /// `Nat.pow` on the absolute value, not by recursion on the exponent.
  /// For [NativeProver._intRing], when the direct identity fails: `a ^ (j +
  /// 1) = a ^ j * a`, an induction's `succ` case.
  Expr? _intRingByPowSucc(TypeChecker tc, Expr goal) => _ringByPowSucc(
    tc,
    goal,
    carrier: NativeProver._c('Int'),
    isCarrier: _isInt,
    lemma: 'Int.pow_succ',
    close: (rewritten) => _intRing(tc, rewritten),
  );

  /// The equation [goal] at [carrier] ([isCarrier] its test) with its
  /// first power `x ^ (e + 1)` rewritten to `x ^ e * x` by [lemma] (`(x :
  /// carrier) (e : ℕ) : x ^ e.succ = x ^ e * x`, or with `e + 1`), then
  /// [close]d (which rewrites the next one), or null when there is none.
  /// Since 0.31.0 at ℤ ([_intRingByPowSucc], Init's `Int.pow_succ`), since
  /// 0.32.0 also at ℝ (`_realRing`, Mathlib's `pow_succ` by its ℝ helper):
  /// neither carrier computes its powers by recursion on the exponent.
  Expr? _ringByPowSucc(
    TypeChecker tc,
    Expr goal, {
    required Expr carrier,
    required bool Function(Expr) isCarrier,
    required String lemma,
    required Expr? Function(Expr) close,
  }) {
    final (eqHead, eqArgs) = appSpine(tc.whnfCore(goal));
    if (eqHead is! Const ||
        '${eqHead.name}' != 'Eq' ||
        eqArgs.length != 3 ||
        !isCarrier(eqArgs[0])) {
      return null;
    }
    if (env[KName.parse(lemma)] == null) return null;
    // The first `x ^ (e + 1)` at the carrier, outside binders, `e` no
    // numeral: the power, `x` and `e`.
    (Expr, Expr, Expr)? found;
    void visit(Expr t) {
      if (found != null || t.hasLooseBVars) return;
      final (h, xs) = appSpine(t);
      if (h is Const &&
          '${h.name}' == 'HPow.hPow' &&
          xs.length == 6 &&
          isCarrier(xs[0]) &&
          _isNat(xs[1])) {
        final (add, ys) = appSpine(xs[5]);
        if (add is Const &&
            '${add.name}' == 'HAdd.hAdd' &&
            ys.length == 6 &&
            NativeProver._literalOf(ys[5]) == BigInt.one &&
            NativeProver._literalOf(ys[4]) == null) {
          found = (t, xs[4], ys[4]);
          return;
        }
      }
      // The arguments only: the head is a constant or a local (a binder's
      // body has loose variables, and is skipped above).
      for (final x in xs) {
        visit(x);
      }
    }

    visit(goal);
    if (found == null) return null;
    final (power, x, e) = found!;
    // `x ^ e.succ = x ^ e * x` (Init states `e.succ`): the kernel takes it
    // at the goal's `x ^ (e + 1)`, the same power by unfolding `+`. Its
    // right side as the lemma states it.
    final eq = mkApp(NativeProver._c(lemma), [x, e]);
    final (_, sides) = appSpine(tc.whnfCore(tc.infer(eq)));
    if (sides.length != 3 || !NativeProver._defEqWithin(tc, sides[1], power)) {
      return null;
    }
    final body = abstractOccurrences(goal, power);
    final rewritten = instantiate1(body, sides[2]);
    final proof = close(rewritten);
    if (proof == null) return null;
    final rewrite = mkApp(
      NativeProver._c('congrArg', [
        NativeProver._one.single,
        NativeProver._one.single,
      ]),
      [
        carrier,
        Sort(Level.zero),
        power,
        sides[2],
        Lam(KName.parse('z'), carrier, body),
        eq,
      ],
    );
    return mkApp(NativeProver._c('Eq.mpr', [Level.zero]), [
      goal,
      rewritten,
      rewrite,
      proof,
    ]);
  }

  /// A proof of `a ≠ b` over ℤ from `a < b` or `b < a` by
  /// [NativeProver._intLinear] (`Int.ne_of_lt`, `Int.ne_of_gt`), or null:
  /// `b ≠ 0` from `b > 0`, Lean's `omega` on a premise. A closer of
  /// [NativeProver._close].
  Expr? _intNotEqual(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final (h, xs) = appSpine(tc.whnfCore(goal));
    if (h is! Const || '${h.name}' != 'Ne' || xs.length != 3) return null;
    if (!_isInt(xs[0])) return null;
    final (a, b) = (xs[1], xs[2]);
    Expr less(Expr x, Expr y) => mkApp(NativeProver._c('LT.lt', [Level.zero]), [
      xs[0],
      NativeProver._c('Int.instLTInt'),
      x,
      y,
    ]);
    // The facts of `/` and `%` once, for both directions.
    final division = _intDivisionFacts(tc, [goal]);
    final lt = _intLinear(tc, less(a, b), hyps, divisionFacts: division);
    if (lt != null) {
      return mkApp(NativeProver._c('Int.ne_of_lt'), [a, b, lt]);
    }
    final gt = _intLinear(tc, less(b, a), hyps, divisionFacts: division);
    if (gt != null) {
      return mkApp(NativeProver._c('Int.ne_of_gt'), [a, b, gt]);
    }
    return null;
  }

  /// `(l, r)` when [e] is `l = r` over ℤ, else null. For
  /// [_intLinearCombination] and [_intRingBySubstitution] (on the goal and
  /// the hypotheses), and [_intBoundedCases] (on each disjunct).
  (Expr, Expr)? _intEquation(TypeChecker tc, Expr e) {
    final (h, xs) = appSpine(tc.whnfCore(e));
    if (h is! Const || '${h.name}' != 'Eq' || xs.length != 3) return null;
    return _isInt(xs[0]) ? (xs[1], xs[2]) : null;
  }

  /// [e] over ℤ as a polynomial in [atoms] (shared, growing; an atom
  /// matches an earlier one by identity, then by bounded definitional
  /// equality): numerals, `+`, `-`, `*`, negation and powers by a literal,
  /// as [NativeProver._ringReify] reads them. Null past
  /// [_maxRealMonomials]. Only the coefficient search uses it: the proof's
  /// ring steps reify the terms again.
  _RealPolynomial? _intPolynomial(TypeChecker tc, Expr e, List<Expr> atoms) {
    final beta = NativeProver._betaHead(tc, e);
    if (!identical(beta, e)) return _intPolynomial(tc, beta, atoms);
    final k = NativeProver._intValue(e);
    if (k != null) {
      return _RealArithmetic._realConstant(Rational(k, BigInt.one));
    }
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
    _RealPolynomial? both(
      _RealPolynomial? Function(_RealPolynomial, _RealPolynomial) op,
    ) {
      final a = _intPolynomial(tc, xs[4], atoms);
      final b = _intPolynomial(tc, xs[5], atoms);
      return a == null || b == null ? null : op(a, b);
    }

    final homogeneous = xs.length == 6 && _isInt(xs[0]);
    switch ('${h.name}') {
      case 'HAdd.hAdd' when homogeneous:
        return both((a, b) => _RealArithmetic._realSum(a, b, Rational.one));
      case 'HSub.hSub' when homogeneous:
        return both((a, b) => _RealArithmetic._realSum(a, b, -Rational.one));
      case 'HMul.hMul' when homogeneous:
        return both(_RealArithmetic._realProduct);
      case 'Neg.neg' when xs.length == 3 && _isInt(xs[0]):
        final p = _intPolynomial(tc, xs[2], atoms);
        return p == null ? null : {for (final m in p.entries) m.key: -m.value};
      case 'HPow.hPow' when xs.length == 6 && _isInt(xs[0]) && _isNat(xs[1]):
        final n = NativeProver._literalOf(xs[5]);
        if (n == null || n > BigInt.from(_maxRealExponent)) return atom();
        final base = _intPolynomial(tc, xs[4], atoms);
        if (base == null) return null;
        _RealPolynomial? power = _RealArithmetic._realConstant(Rational.one);
        for (var i = 0; i < n.toInt() && power != null; i++) {
          power = _RealArithmetic._realProduct(power, base);
        }
        return power;
    }
    return atom();
  }

  /// A proof of the equation [goal] over ℤ as an integer combination of
  /// the equations among [hyps] (see the section comment), or null. A
  /// closer of [NativeProver._close], near the top (it runs a ring
  /// evaluation per step).
  Expr? _intLinearCombination(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final sides = _intEquation(tc, goal);
    if (sides == null) return null;
    final (left, right) = sides;
    final atoms = <Expr>[];
    _RealPolynomial? difference(Expr l, Expr r) {
      final pl = _intPolynomial(tc, l, atoms);
      final pr = _intPolynomial(tc, r, atoms);
      return pl == null || pr == null
          ? null
          : _RealArithmetic._realSum(pl, pr, -Rational.one);
    }

    final target = difference(left, right);
    if (target == null || target.isEmpty) return null;
    final equations = <(Expr proof, Expr l, Expr r)>[];
    final rows = <_RealPolynomial>[];
    final hypotheses = _facts(tc, hyps);
    // The hypotheses' equations newest first (the ones just obtained are
    // the likeliest to take part), up to the cap; then the identities of
    // `/` and `%` (at most [_maxDivisionPairs]), which the cap leaves be.
    var fromHypotheses = 0;
    for (final (proof, type, capped) in [
      for (final (p, t) in hypotheses.reversed) (p, t, true),
      for (final (p, t) in _intDivisionFacts(tc, [
        goal,
        for (final (_, t) in hypotheses) t,
      ]))
        (p, t, false),
    ]) {
      if (capped && fromHypotheses == _maxCombinedEquations) continue;
      final e = _intEquation(tc, type);
      if (e == null) continue;
      final p = difference(e.$1, e.$2);
      if (p == null || p.isEmpty) continue;
      equations.add((proof, e.$1, e.$2));
      rows.add(p);
      if (capped) fromHypotheses++;
    }
    if (equations.isEmpty) return null;
    final coefficients = _combination(rows, target);
    if (coefficients == null) return null;
    // The equations that take part, with their coefficients.
    final used = [
      for (var i = 0; i < equations.length; i++)
        if (coefficients[i] != BigInt.zero) (equations[i], coefficients[i]),
    ];
    if (used.isEmpty) return null;
    final integer = NativeProver._c('Int');
    Expr op(String cls, String inst, Expr a, Expr b) => mkApp(
      NativeProver._c('$cls.h${cls.substring(1)}', [
        Level.zero,
        Level.zero,
        Level.zero,
      ]),
      [
        integer,
        integer,
        integer,
        mkApp(NativeProver._c('inst$cls', [Level.zero]), [
          integer,
          NativeProver._c(inst),
        ]),
        a,
        b,
      ],
    );
    // F(x₁, …, xₖ) = R + ∑ cᵢ · (xᵢ - rᵢ).
    Expr combined(List<Expr> xs) {
      var sum = right;
      for (var i = 0; i < used.length; i++) {
        final ((_, _, r), c) = used[i];
        final term = op(
          'HMul',
          'Int.instMul',
          _intNumeral(c),
          op('HSub', 'Int.instSub', xs[i], r),
        );
        sum = op('HAdd', 'Int.instAdd', sum, term);
      }
      return sum;
    }

    Expr eq(Expr a, Expr b) =>
        mkApp(NativeProver._c('Eq', NativeProver._one), [integer, a, b]);
    Expr trans(Expr a, Expr b, Expr c, Expr ab, Expr bc) => mkApp(
      NativeProver._c('Eq.trans', NativeProver._one),
      [integer, a, b, c, ab, bc],
    );
    final ls = [for (final ((_, l, _), _) in used) l];
    final rs = [for (final ((_, _, r), _) in used) r];
    final start = combined(ls), end = combined(rs);
    final opening = _intRing(tc, eq(left, start));
    if (opening == null) return null;
    final closing = _intRing(tc, eq(end, right));
    if (closing == null) return null;
    // F(r₁, …, rᵢ₋₁, lᵢ, …) = F(r₁, …, rᵢ, lᵢ₊₁, …), by `congrArg` on
    // `λ x, F(r₁, …, rᵢ₋₁, x, lᵢ₊₁, …)` and the i-th hypothesis.
    var current = start;
    Expr? middle;
    for (var i = 0; i < used.length; i++) {
      final ((proof, l, r), _) = used[i];
      final at = [...rs.take(i), BVar(0), ...ls.skip(i + 1)];
      final motive = Lam(KName.parse('x'), integer, combined(at));
      final next = combined([...rs.take(i + 1), ...ls.skip(i + 1)]);
      final step = mkApp(
        NativeProver._c('congrArg', [
          NativeProver._one.single,
          NativeProver._one.single,
        ]),
        [integer, integer, l, r, motive, proof],
      );
      middle = middle == null
          ? step
          : trans(start, current, next, middle, step);
      current = next;
    }
    final proof = trans(
      left,
      start,
      right,
      opening,
      trans(start, end, right, middle!, closing),
    );
    // Checked here, so that a proof the kernel would reject (a hypothesis
    // whose sides do not unfold as read) gives way to the next closer.
    try {
      tc.infer(proof);
    } on KernelError {
      return null;
    }
    return proof;
  }

  /// Integer coefficients `cᵢ` with `∑ cᵢ · rows[i] = target` (polynomials,
  /// compared monomial by monomial), or null when there are none, or only
  /// fractional ones (a free coefficient is taken as 0). Exact Gaussian
  /// elimination over ℚ. For [_intLinearCombination].
  static List<BigInt>? _combination(
    List<_RealPolynomial> rows,
    _RealPolynomial target,
  ) {
    final monomials = {
      for (final r in rows) ...r.keys,
      ...target.keys,
    }.toList();
    final n = rows.length;
    // One equation per monomial: the coefficients of the unknowns, then the
    // target's.
    final matrix = [
      for (final m in monomials)
        [
          for (final r in rows) r[m] ?? Rational.zero,
          target[m] ?? Rational.zero,
        ],
    ];
    final pivots = <int>[];
    var row = 0;
    for (var col = 0; col < n && row < matrix.length; col++) {
      final p = [for (var i = row; i < matrix.length; i++) i]
          .firstWhere((i) => !matrix[i][col].isZero, orElse: () => -1);
      if (p < 0) continue;
      final swap = matrix[p];
      matrix[p] = matrix[row];
      matrix[row] = swap;
      final pivot = matrix[row][col];
      matrix[row] = [for (final x in matrix[row]) x / pivot];
      for (var i = 0; i < matrix.length; i++) {
        if (i == row || matrix[i][col].isZero) continue;
        final f = matrix[i][col];
        matrix[i] = [
          for (var j = 0; j <= n; j++) matrix[i][j] - f * matrix[row][j],
        ];
      }
      pivots.add(col);
      row++;
    }
    // Inconsistent: a zero row with a nonzero target.
    for (var i = row; i < matrix.length; i++) {
      if (!matrix[i][n].isZero) return null;
    }
    final solution = List.filled(n, BigInt.zero);
    for (var i = 0; i < pivots.length; i++) {
      final value = matrix[i][n];
      if (value.denominator != BigInt.one) return null;
      solution[pivots[i]] = value.numerator;
    }
    return solution;
  }
}
