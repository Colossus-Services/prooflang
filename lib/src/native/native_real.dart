// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'native_prover.dart';

// ===================================================================
// ℝ: ring normalisation (`ring`) and linear arithmetic (`linarith`,
// `nlinarith`), since 0.22.0. Both build proofs from the helper lemmas of
// `NativeReal.lean` (Mathlib lemmas Lean instantiated at ℝ, carried with
// their proofs by the Mathlib snapshot), so the kernel checks every step;
// without that snapshot the closers do nothing.
//
// **Ring identities** go through `grind`'s commutative-ring normaliser
// (`Lean.Grind.CommRing`, in `Init`), as the ℤ closer does, over ℝ by
// Mathlib's `CommRing.toGrindCommRing`: both sides are reified into its
// `Expr`s, the kernel evaluates their normal forms (`toPoly`) to the same
// polynomial, and unfolds their denotations to the goal's sides
// (`ring_eq`).
//
// **Linear arithmetic** proves a comparison by contradiction, the way
// Mathlib's `linarith` does. The goal's negation joins the hypotheses,
// each made a fact `0 ≤ p` or `0 < p` (`p` the difference of its sides). A
// Farkas certificate — natural coefficients `nᵢ` and a constant `n₀ ≥ 0`
// with `∑ nᵢ pᵢ + n₀ = 0` as polynomials, some strict fact or `n₀`
// positive — is found by an exact simplex (`native_simplex.dart`), so the
// facts' scaled sum is positive (`pos_scale`, `nonneg_scale`, `add_pos`,
// …) while the ring normaliser proves it zero: `false_of_pos_eq_zero`.
// Nonlinear terms (`a * b`, `x ^ 2`) are atoms of the linear problem
// (monomials); when the linear facts do not suffice, the pairwise products
// of the facts and the squares of the atoms' sums and differences join
// them, as `nlinarith`'s preprocessing does (`2ab ≤ a² + b²` from
// `0 ≤ (a - b)²`).

/// The namespace of the ℝ helper lemmas (`NativeReal.lean`).
const _realHelpers = 'ProofLang.Native.Real';

/// The largest literal exponent the ℝ reifier expands (`x ^ k` past it is
/// an atom): a power's monomials grow with it, and so does the simplex.
const _maxRealExponent = 12;

/// The most monomials a polynomial of the ℝ closers may have (null past
/// it): a bound on the work of a product, not a soundness condition.
const _maxRealMonomials = 400;

/// The most facts whose pairwise products the nonlinear round adds: their
/// number grows with the square of it.
const _maxProductFacts = 6;

/// The most atoms whose pairwise sums and differences the nonlinear round
/// squares (`(a - b)^2`, `(a + b)^2`); past it, only the atoms themselves.
const _maxPairedAtoms = 6;

/// A term over ℝ as the ring normaliser reads it: numerals, casts of
/// natural numerals, `+`, `-`, `*`, negation, powers by a literal, and
/// atoms (anything else, by index into a shared list). The reifier's one
/// reading of a term gives both the Dart polynomial (for the certificate
/// search) and the kernel `Expr` (for the proof), so the two cannot
/// disagree on what is an atom.
sealed class _RealTerm {
  const _RealTerm();
}

/// The numeral `n` (`OfNat.ofNat ℝ n _`): `Expr.num n`.
final class _RealNumeral extends _RealTerm {
  final BigInt value;

  const _RealNumeral(this.value);
}

/// `(n : ℝ)` for a natural numeral `n` (`Nat.cast n`): `Expr.natCast n`.
/// The certificates' coefficients are written so.
final class _RealNatCast extends _RealTerm {
  final BigInt value;

  const _RealNatCast(this.value);
}

/// The atom of index [index]: `Expr.var index`.
final class _RealAtom extends _RealTerm {
  final int index;

  const _RealAtom(this.index);
}

/// `left op right`, [op] one of `add`, `sub`, `mul` (the `Expr`
/// constructors' names).
final class _RealBinary extends _RealTerm {
  final String op;
  final _RealTerm left, right;

  const _RealBinary(this.op, this.left, this.right);
}

/// `-operand`.
final class _RealNegation extends _RealTerm {
  final _RealTerm operand;

  const _RealNegation(this.operand);
}

/// `base ^ exponent`, [exponent] a literal.
final class _RealPower extends _RealTerm {
  final _RealTerm base;
  final int exponent;

  const _RealPower(this.base, this.exponent);
}

/// A polynomial over ℚ in the atoms: each monomial (its atoms' indices,
/// sorted, with repetition, joined by `,`; `''` for the constant) to its
/// nonzero coefficient.
typedef _RealPolynomial = Map<String, Rational>;

/// A fact of the linear problem: [proof] proves `0 ≤ term`, or `0 < term`
/// when [strict].
/// [equation]: one of the two halves of an equation (`a = b` gives `0 ≤ b -
/// a` and `0 ≤ a - b`), which the nonlinear round leaves out when the
/// facts are past [_maxProductFacts] (since 0.27.0), so that they do not
/// crowd out the inequalities.
typedef _RealFact = ({Expr proof, Expr term, bool strict, bool equation});

extension _RealArithmetic on NativeProver {
  static final _realName = KName.parse('Real');

  /// Whether [e] is the type `Real` (names are interned). Guards the ℝ
  /// closers.
  bool _isReal(Expr e) => e is Const && identical(e.name, _realName);

  /// The helper lemma [name] of `NativeReal.lean`: the constant every proof
  /// below is built from (none has universe parameters).
  static Expr _helper(String name) =>
      Const(KName.parse('$_realHelpers.$name'), const []);

  /// Whether the environment has the ℝ helpers (the Mathlib snapshot).
  bool get _realHelpersAvailable =>
      env[KName.parse('$_realHelpers.false_of_pos_eq_zero')] != null;

  // -----------------------------------------------------------------
  // Reading terms

  /// Whether [e] is `max(a, b)` or `min(a, b)` at ℝ, an atom [_atomFacts]
  /// has facts for: [_realTerm] keeps it as the representative of the
  /// atoms definitionally equal to it.
  bool _factBearing(Expr e) {
    final (h, xs) = appSpine(e);
    return h is Const &&
        xs.length == 4 &&
        const {'Max.max', 'Min.min'}.contains('${h.name}') &&
        _isReal(xs[0]);
  }

  /// Equations of the sums over `range n` at ℝ among [atoms] (since
  /// 0.46.0), what a sum's induction needs: `∑ k ∈ range 0, f k = 0`
  /// (`Finset.sum_range_zero`) and `∑ k ∈ range (m + 1), f k = ∑ k ∈ range
  /// m, f k + f m` (`Finset.sum_range_succ`). For [_atomFacts] (as facts of
  /// `linarith`) and [_realRingByEquations] (as values to substitute).
  List<Expr> _sumFacts(List<Expr> atoms) {
    if (!_realHelpersAvailable) return const [];
    final out = <Expr>[];
    for (final atom in [...atoms]) {
      // `@Finset.sum ι ℝ inst s f`: the index type first, as Mathlib's
      // `variable {ι … β}` orders them.
      final (sum, xs) = appSpine(atom);
      if (sum is! Const || '${sum.name}' != 'Finset.sum') continue;
      if (xs.length != 5 || !_isReal(xs[1])) continue;
      final (s, f) = (xs[3], xs[4]);
      final (range, rs) = appSpine(s);
      if (range is! Const || '${range.name}' != 'Finset.range') continue;
      if (rs.length != 1) continue;
      final n = rs.single;
      // `0` as a numeral, or as `Nat.zero` (an induction's base case).
      if (NativeProver._literalOf(n) == BigInt.zero ||
          (n is Const && '${n.name}' == 'Nat.zero')) {
        out.add(App(_helper('Finset.sum_range_zero'), f));
        continue;
      }
      // `m + 1`, or `Nat.succ m`.
      final m = _predecessor(n);
      if (m != null) {
        out.add(mkApp(_helper('Finset.sum_range_succ'), [f, m]));
      }
    }
    return out;
  }

  /// Whether [e] mentions the constant named [name] anywhere (since
  /// 0.46.0). For [_realRingByEquations]'s early exit, without reading the
  /// goal's atoms.
  static bool _mentionsConstant(Expr e, String name) => switch (e) {
    Const(name: final n) => '$n' == name,
    App(:final fn, :final arg) =>
      _mentionsConstant(fn, name) || _mentionsConstant(arg, name),
    Lam(:final type, :final body) || Pi(:final type, :final body) =>
      _mentionsConstant(type, name) || _mentionsConstant(body, name),
    Let(:final type, :final value, :final body) =>
      _mentionsConstant(type, name) ||
          _mentionsConstant(value, name) ||
          _mentionsConstant(body, name),
    Proj(:final of) => _mentionsConstant(of, name),
    _ => false,
  };

  /// `m` for [n] `m + 1` (`HAdd.hAdd ℕ ℕ ℕ _ m 1`) or `Nat.succ m`, else
  /// null. For [_sumFacts].
  static Expr? _predecessor(Expr n) {
    final (h, xs) = appSpine(n);
    if (h is! Const) return null;
    if ('${h.name}' == 'Nat.succ' && xs.length == 1) return xs.single;
    if ('${h.name}' == 'HAdd.hAdd' &&
        xs.length == 6 &&
        NativeProver._literalOf(xs[5]) == BigInt.one) {
      return xs[4];
    }
    return null;
  }

  /// Whether [e]'s head is one [_atomFacts] gives facts for (`|t|`, `√t`,
  /// `max`, `min`, `sSup`, `sInf`, a power, a quotient, a cast): such an
  /// atom is never replaced by [_realTerm].
  bool _hasAtomFacts(Expr e) {
    final (h, _) = appSpine(e);
    return h is Const &&
        const {
          'abs',
          'Real.sqrt',
          'Max.max',
          'Min.min',
          'SupSet.sSup',
          'InfSet.sInf',
          'HPow.hPow',
          'HDiv.hDiv',
          'Nat.cast',
          'NatCast.natCast',
        }.contains('${h.name}');
  }

  /// [e] as a [_RealTerm] over [atoms] (shared, growing; an atom matches
  /// an earlier one by bounded definitional equality). For [_realRingEq]
  /// and [_certify], which share one atom list per problem so both sides
  /// (or all facts) agree on the indices.
  _RealTerm _realTerm(TypeChecker tc, Expr e, List<Expr> atoms) {
    final beta = NativeProver._betaHead(tc, e);
    if (!identical(beta, e)) return _realTerm(tc, beta, atoms);
    _RealTerm atom() {
      // The same term first; then one definitionally equal, the kernel
      // test skipped for pairs that cannot be ([_mayBeDefEq]): it is
      // costly, and most pairs of atoms are of that kind.
      var i = atoms.indexOf(e);
      if (i < 0) {
        i = atoms.indexWhere(
          (a) => _mayBeDefEq(tc, a, e) && NativeProver._defEqWithin(tc, a, e),
        );
        // The atom kept as `max(a, b)` (or `min`) when it is one and the
        // earlier is not (since 0.45.0): [_atomFacts] reads the facts off
        // the atom's head, and `maxAbs(u, m + 1)`, met first, unfolds to
        // `max(maxAbs(u, m), |u(m)|)` but has none. The index stands for
        // either, definitionally equal.
        // (Never an atom with facts of its own: `|t|` read first keeps its
        // `0 ≤ |t|`, though `max(t, -t)` is the same.)
        if (i >= 0 && _factBearing(e) && !_hasAtomFacts(atoms[i])) {
          atoms[i] = e;
        }
      }
      if (i < 0) {
        atoms.add(e);
        i = atoms.length - 1;
      }
      return _RealAtom(i);
    }

    final (h, xs) = appSpine(e);
    if (h is! Const) return atom();
    bool homogeneous() =>
        xs.length == 6 && _isReal(xs[0]) && _isReal(xs[1]) && _isReal(xs[2]);
    _RealTerm both(String op) => _RealBinary(
      op,
      _realTerm(tc, xs[4], atoms),
      _realTerm(tc, xs[5], atoms),
    );
    switch ('${h.name}') {
      case 'OfNat.ofNat' when xs.length == 3 && _isReal(xs[0]):
        if (xs[1] case NatLit(:final value)) return _RealNumeral(value);
      case 'Nat.cast' || 'NatCast.natCast'
          when xs.length == 3 && _isReal(xs[0]):
        final n = NativeProver._literalOf(xs[2]);
        if (n != null) return _RealNatCast(n);
      case 'HAdd.hAdd' when homogeneous():
        return both('add');
      case 'HSub.hSub' when homogeneous():
        return both('sub');
      case 'HMul.hMul' when homogeneous():
        return both('mul');
      case 'Neg.neg' when xs.length == 3 && _isReal(xs[0]):
        return _RealNegation(_realTerm(tc, xs[2], atoms));
      case 'HPow.hPow'
          when xs.length == 6 &&
              _isReal(xs[0]) &&
              _isNat(xs[1]) &&
              _isReal(xs[2]):
        final k = NativeProver._literalOf(xs[5]);
        if (k != null && k <= BigInt.from(_maxRealExponent)) {
          return _RealPower(_realTerm(tc, xs[4], atoms), k.toInt());
        }
    }
    return atom();
  }

  /// Atom heads that do not unfold into one another, except `abs` into
  /// `max` (`|t|` is `t ⊔ -t`), which [_mayBeDefEq] lets through.
  static const _rigidAtomHeads = {
    'abs',
    'Min.min',
    'Max.max',
    'HDiv.hDiv',
    'Inv.inv',
    'HPow.hPow',
    // A finite sum (since 0.46.0, whose facts bring sums in bulk): it
    // unfolds into the multisets' fold, none of the heads above.
    'Finset.sum',
  };

  /// Whether atoms [a] and [b] can be definitionally equal, cheaply and
  /// conservatively: false only for two applications of distinct locals
  /// that are not `let`s (`f(x)` and `g(x)`), or of distinct heads of
  /// [_rigidAtomHeads] (`|t|` and `min(u, v)`), other than `abs` beside
  /// `max`. Anything else (the casts `Nat.cast` and `NatCast.natCast`, a
  /// definition and its body, a projection) goes to the kernel. The test
  /// [_realTerm] runs before comparing two atoms in the kernel (since
  /// 0.27.0): most pairs are of the first kinds, and the kernel test made
  /// a refutation take seconds.
  ///
  /// With the same head on both sides (since 0.35.0), a local that is no
  /// `let` or one of [_structuralHeads], the arguments are compared so, to
  /// [depth] 3: `|((f x − f a)/(x − a) − d₁) · g x|` and `|d₁ · (g x − g
  /// a)|` differ below `·`. Each kernel test is charged to the caller's
  /// fuel, so a context of a dozen such atoms (the product rule's) spent it
  /// on pairs that cannot match, and then two that do (`|t|` of a
  /// hypothesis and of a helper's statement, through other instance terms)
  /// failed for want of fuel. Still conservative: false only where those
  /// rules say so.
  bool _mayBeDefEq(TypeChecker tc, Expr a, Expr b, [int depth = 0]) {
    final (ha, xa) = appSpine(a);
    final (hb, xb) = appSpine(b);
    // A `let` (or a local the checker does not know) may unfold.
    bool mayUnfold(FVar v) {
      try {
        return tc.localOf(v).value != null;
      } on Object {
        return true;
      }
    }

    // An application of one of [_structuralHeads] at ℝ (its first argument
    // the type): the rules below that say "cannot be" hold for ℝ's
    // instances only. At ℕ, `n + 0` reduces to `n`.
    bool structuralAtReal(String head, List<Expr> xs) =>
        _structuralHeads.contains(head) && xs.isNotEmpty && _isReal(xs[0]);

    switch ((ha, hb)) {
      case (final FVar fa, final FVar fb) when fa.id != fb.id:
        return mayUnfold(fa) || mayUnfold(fb);
      case (Const(name: final x), Const(name: final y)) when x != y:
        final (nx, ny) = ('$x', '$y');
        final rigid =
            _rigidAtomHeads.contains(nx) && _rigidAtomHeads.contains(ny);
        // Below an atom (depth > 0), ℝ's ring operations do not unfold into
        // one another or into a rigid head either, except where ℝ's
        // instances define one by another: `a − b` is `a + −b`, `a / b` is
        // `a · b⁻¹`, and `a ^ n` unfolds into products.
        final structural =
            depth > 0 && structuralAtReal(nx, xa) && structuralAtReal(ny, xb);
        if (!rigid && !structural) return true;
        if ({nx, ny}.containsAll(const ['abs', 'Max.max'])) return true;
        return structural &&
            _unfoldingPairs.any((pair) => {nx, ny}.containsAll(pair));
      // An opaque local's application (`g x`) against one of a structural
      // head at ℝ (`|t|`, `p - q`): neither reduces to the other.
      case (final FVar f, Const(name: final c)) when structuralAtReal('$c', xb):
        return mayUnfold(f);
      case (Const(name: final c), final FVar f) when structuralAtReal('$c', xa):
        return mayUnfold(f);
      default:
        break;
    }
    final sameHead = switch ((ha, hb)) {
      (final FVar fa, final FVar fb) => fa.id == fb.id && !mayUnfold(fa),
      (Const(name: final x), Const(name: final y)) =>
        x == y && _structuralHeads.contains('$x'),
      _ => false,
    };
    if (depth < 3 && sameHead && xa.length == xb.length) {
      for (var i = 0; i < xa.length; i++) {
        if (!_mayBeDefEq(tc, xa[i], xb[i], depth + 1)) return false;
      }
    }
    return true;
  }

  /// The heads whose applications [_mayBeDefEq] compares argument by
  /// argument: the rigid atom heads, and ℝ's ring operations, which on
  /// arguments of opaque applications (`f x`, `g a`) do not reduce.
  static const _structuralHeads = {
    ..._rigidAtomHeads,
    'HAdd.hAdd',
    'HSub.hSub',
    'HMul.hMul',
    'Neg.neg',
  };

  /// Pairs of [_structuralHeads] that ℝ's instances define one by the
  /// other, so [_mayBeDefEq] leaves them to the kernel: `Sub` is `a + −b`,
  /// `Div` is `a · b⁻¹`, and `Monoid.npow` unfolds into products.
  static const _unfoldingPairs = [
    ['HAdd.hAdd', 'HSub.hSub'],
    ['HSub.hSub', 'Neg.neg'],
    ['HDiv.hDiv', 'HMul.hMul'],
    ['HDiv.hDiv', 'Inv.inv'],
    ['HPow.hPow', 'HMul.hMul'],
  ];

  /// [t]'s polynomial, or null past [_maxRealMonomials]. Compared by
  /// [_realRingEq] before the kernel evaluates anything, and the rows of
  /// [_certify]'s simplex.
  static _RealPolynomial? _realPolynomial(_RealTerm t) {
    switch (t) {
      case _RealNumeral(:final value) || _RealNatCast(:final value):
        return _realConstant(Rational(value));
      case _RealAtom(:final index):
        return {'$index': Rational.one};
      case _RealNegation(:final operand):
        final p = _realPolynomial(operand);
        return p == null ? null : {for (final e in p.entries) e.key: -e.value};
      case _RealBinary(:final op, :final left, :final right):
        final a = _realPolynomial(left), b = _realPolynomial(right);
        if (a == null || b == null) return null;
        return switch (op) {
          'add' => _realSum(a, b, Rational.one),
          'sub' => _realSum(a, b, -Rational.one),
          _ => _realProduct(a, b),
        };
      case _RealPower(:final base, :final exponent):
        final b = _realPolynomial(base);
        if (b == null) return null;
        _RealPolynomial? result = _realConstant(Rational.one);
        for (var i = 0; i < exponent && result != null; i++) {
          result = _realProduct(result, b);
        }
        return result;
    }
  }

  /// The constant polynomial [c] (empty for 0, so no zero coefficient is
  /// ever stored). For [_realPolynomial]'s numerals and powers.
  static _RealPolynomial _realConstant(Rational c) => c.isZero ? {} : {'': c};

  /// `a + k·b`, coefficients that cancel removed. For [_realPolynomial]'s
  /// sums (`k = 1`) and differences (`k = -1`).
  static _RealPolynomial _realSum(
    _RealPolynomial a,
    _RealPolynomial b,
    Rational k,
  ) {
    final sum = Map.of(a);
    for (final MapEntry(:key, :value) in b.entries) {
      final c = (sum[key] ?? Rational.zero) + k * value;
      if (c.isZero) {
        sum.remove(key);
      } else {
        sum[key] = c;
      }
    }
    return sum;
  }

  /// `a · b`, or null past [_maxRealMonomials]. For [_realPolynomial]'s
  /// products and powers.
  static _RealPolynomial? _realProduct(_RealPolynomial a, _RealPolynomial b) {
    final product = <String, Rational>{};
    for (final x in a.entries) {
      for (final y in b.entries) {
        final key = _monomialProduct(x.key, y.key);
        final c = (product[key] ?? Rational.zero) + x.value * y.value;
        if (c.isZero) {
          product.remove(key);
        } else {
          product[key] = c;
        }
      }
    }
    return product.length > _maxRealMonomials ? null : product;
  }

  /// The monomial `a · b` (both as [_RealPolynomial] keys): the atoms'
  /// indices merged and sorted, so equal monomials get equal keys. For
  /// [_realProduct].
  static String _monomialProduct(String a, String b) {
    if (a.isEmpty) return b;
    if (b.isEmpty) return a;
    final atoms = [
      for (final i in a.split(',')) int.parse(i),
      for (final i in b.split(',')) int.parse(i),
    ]..sort();
    return atoms.join(',');
  }

  /// [t] as a kernel `Lean.Grind.CommRing.Expr`: the reified side
  /// [_realRingEq] hands to `ring_eq`.
  static Expr _grindExpr(_RealTerm t) {
    const ns = 'Lean.Grind.CommRing.Expr';
    return switch (t) {
      _RealNumeral(:final value) => App(
        NativeProver._c('$ns.num'),
        NativeProver._intLiteral(value),
      ),
      _RealNatCast(:final value) => App(
        NativeProver._c('$ns.natCast'),
        NatLit(value),
      ),
      _RealAtom(:final index) => App(
        NativeProver._c('$ns.var'),
        NatLit(BigInt.from(index)),
      ),
      _RealNegation(:final operand) => App(
        NativeProver._c('$ns.neg'),
        _grindExpr(operand),
      ),
      _RealBinary(:final op, :final left, :final right) => mkApp(
        NativeProver._c('$ns.$op'),
        [_grindExpr(left), _grindExpr(right)],
      ),
      _RealPower(:final base, :final exponent) => mkApp(
        NativeProver._c('$ns.pow'),
        [_grindExpr(base), NatLit(BigInt.from(exponent))],
      ),
    };
  }

  /// `(0 : ℝ)`, as Lean elaborates it (`Zero.toOfNat0` through
  /// `Real.instZero`): the filler of an atom-free context.
  static Expr get _realZero =>
      mkApp(NativeProver._c('OfNat.ofNat', [Level.zero]), [
        NativeProver._c('Real'),
        NatLit(BigInt.zero),
        mkApp(NativeProver._c('Zero.toOfNat0', [Level.zero]), [
          NativeProver._c('Real'),
          NativeProver._c('Real.instZero'),
        ]),
      ]);

  // -----------------------------------------------------------------
  // Ring identities

  /// A proof of an equation over ℝ by ring normalisation, or null. A
  /// closer of [NativeProver._close], after the ℤ one.
  Expr? _realRing(TypeChecker tc, Expr goal) {
    if (!_realHelpersAvailable) return null;
    final (h, xs) = appSpine(tc.whnfCore(goal));
    if (h is! Const || '${h.name}' != 'Eq' || xs.length != 3) return null;
    if (!_isReal(xs[0])) return null;
    return _realRingEq(tc, xs[1], xs[2]) ??
        _realRingUnder(tc, xs[1], xs[2]) ??
        _realRingWithInverses(tc, xs[1], xs[2]) ??
        // `(1 + x)^(k + 1)` as `(1 + x)^k * (1 + x)` (since 0.32.0): an
        // induction's `succ` case, no definitional equality at ℝ.
        _ringByPowSucc(
          tc,
          goal,
          carrier: NativeProver._c('Real'),
          isCarrier: _isReal,
          lemma: '$_realHelpers.pow_succ',
          close: (rewritten) => _realRing(tc, rewritten),
        );
  }

  /// A proof of `a = b` over ℝ by ring normalisation once each quotient
  /// `p / d` among their ring operations reads `p * d⁻¹`, `d⁻¹` an atom
  /// (as Mathlib's `ring` reads it, since 0.29.0): `(u - v) / d = u / d - v
  /// / d`. Null when neither side has such a quotient, or the rewritten
  /// sides differ. The rewrite is proved ([_realInverses]), not
  /// definitional at ℝ. A numeral denominator too (`2⁻¹` an atom): only
  /// after the plain identity failed, where `ε / 2` stays an atom (the
  /// facts [_atomFacts] knows of it). For [_realRing], after the plain
  /// identity and congruence.
  Expr? _realRingWithInverses(TypeChecker tc, Expr a, Expr b) {
    final ra = _realInverses(tc, a), rb = _realInverses(tc, b);
    if (ra == null && rb == null) return null;
    final (a2, pa) = ra ?? (a, _reflReal(a));
    final (b2, pb) = rb ?? (b, _reflReal(b));
    final identity = _realRingEq(tc, a2, b2);
    if (identity == null) return null;
    return mkApp(_helper('eq_of_rewritten'), [a, a2, b, b2, pa, pb, identity]);
  }

  /// A proof of the ℝ equation [goal] by ring normalisation (quotients
  /// read as products, [_realRingWithInverses]) after rewriting each local
  /// function `F` the hypotheses define, `h : ∀ y, F y = P`, by `P` (since
  /// 0.29.0): what Lean's `simp only [h] <;> ring` does. `F` is abstracted
  /// in the goal and replaced by `λ y, P` through `funext h`, so every
  /// application of it is rewritten. Null when no hypothesis defines a
  /// function of the goal, or the rewritten goal is no ring identity. A
  /// closer of [NativeProver._close], near the top only.
  Expr? _realRingByDefinitions(TypeChecker tc, Expr goal, List<FVar> hyps) {
    if (!_realHelpersAvailable) return null;
    var current = goal;
    // The rewrites done, outermost first: `(current, rewritten, proof)`
    // with `proof : current = rewritten` (an equation of propositions).
    final rewrites = <(Expr, Expr, Expr)>[];
    // Passes until none rewrites, each hypothesis used once: a definition
    // may bring in a function another defines (`k y = f y + 1`, then
    // `f y = 2 * y`), whatever their order in the context.
    final pending = [...hyps];
    for (var changed = true; changed;) {
      changed = false;
      for (final h in [...pending]) {
        final r = _rewriteByDefinition(tc, current, h);
        if (r == null) continue;
        pending.remove(h);
        rewrites.add((current, r.$1, r.$2));
        current = r.$1;
        changed = true;
      }
    }
    if (rewrites.isEmpty) return null;
    final identity = _realRing(tc, current);
    if (identity == null) return null;
    // `Eq.mpr step proof`, innermost rewrite first.
    var proof = identity;
    for (final (before, after, step) in rewrites.reversed) {
      proof = mkApp(NativeProver._c('Eq.mpr', [Level.zero]), [
        before,
        after,
        step,
        proof,
      ]);
    }
    try {
      tc.infer(proof);
    } on KernelError {
      return null;
    }
    return proof;
  }

  /// [current] with the function the hypothesis [h] defines (`∀ y, F y =
  /// P`, [_definedFunction]) replaced by `λ y, P`, and a proof of `current
  /// = that` (`congrArg (λ F, current) (funext h)`, an equation of
  /// propositions); null when [h] defines no function [current] mentions.
  /// One rewrite of [_realRingByDefinitions].
  (Expr, Expr)? _rewriteByDefinition(TypeChecker tc, Expr current, FVar h) {
    final defined = _definedFunction(tc, tc.localOf(h).type);
    if (defined == null) return null;
    final (f, domain, value) = defined;
    if (!NativeProver._mentions(current, f)) return null;
    final functionType = tc.infer(f, inferOnly: true);
    final domainLevel = _sortLevel(tc, domain);
    final functionLevel = _sortLevel(tc, functionType);
    if (domainLevel == null || functionLevel == null) return null;
    final g = Lam(KName.parse('y'), domain, value, BinderInfo.defaultInfo);
    // `funext h : F = λ y, P` (`h` is `∀ y, F y = (λ y, P) y` up to β).
    final equal = mkApp(
      NativeProver._c('funext', [domainLevel, NativeProver._one.single]),
      [
        domain,
        Lam(
          KName.parse('y'),
          domain,
          NativeProver._c('Real'),
          BinderInfo.defaultInfo,
        ),
        f,
        g,
        h,
      ],
    );
    final body = abstractFVars(current, [f]);
    final motive = Lam(
      KName.parse('F'),
      functionType,
      body,
      BinderInfo.defaultInfo,
    );
    final rewritten = _betaRedexes(instantiate1(body, g));
    // `congrArg motive (funext h) : current = rewritten` (by β); its `β`
    // is `Prop`, a `Sort 1`.
    final step = mkApp(
      NativeProver._c('congrArg', [functionLevel, NativeProver._one.single]),
      [functionType, Sort(Level.zero), f, g, motive, equal],
    );
    return (rewritten, step);
  }

  /// A proof of the ℝ equation [goal] with a quotient side, `n / d = r` or
  /// `r = n / d`, from a hypothesis `d ≠ 0` and a proof of `n = r * d`
  /// (`r * d = n`) by [NativeProver._close] one level down (since 0.29.0):
  /// what Lean's `field_simp` then `linarith` do. Null when the goal has no
  /// such side, no hypothesis gives `d ≠ 0`, or the cleared goal is not
  /// proved. A closer of [NativeProver._close], near the top only.
  Expr? _realClearedQuotient(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps,
    int depth,
  ) {
    if (!_realHelpersAvailable) return null;
    final (eq, sides) = appSpine(tc.whnfCore(goal));
    if (eq is! Const || '${eq.name}' != 'Eq' || sides.length != 3) return null;
    if (!_isReal(sides[0])) return null;
    for (final (helper, side, other) in [
      ('div_eq_of_eq_mul\'', sides[1], sides[2]),
      ('eq_div_of_mul_eq\'', sides[2], sides[1]),
    ]) {
      final (div, xs) = appSpine(side);
      if (div is! Const ||
          '${div.name}' != 'HDiv.hDiv' ||
          xs.length != 6 ||
          !(_isReal(xs[0]) && _isReal(xs[1]) && _isReal(xs[2]))) {
        continue;
      }
      final partial = mkApp(_helper(helper), [xs[4], xs[5], other]);
      final hdPi = tc.whnf(tc.infer(partial, inferOnly: true));
      if (hdPi is! Pi) continue;
      Expr? hd;
      for (final (proof, type) in _facts(tc, hyps)) {
        if (NativeProver._defEqWithin(tc, type, hdPi.type)) {
          hd = proof;
          break;
        }
      }
      if (hd == null) continue;
      final withHd = App(partial, hd);
      final clearedPi = tc.whnf(tc.infer(withHd, inferOnly: true));
      if (clearedPi is! Pi) continue;
      final cleared = _close(tc, clearedPi.type, hyps, depth + 1);
      if (cleared != null) return App(withHd, cleared);
    }
    return null;
  }

  /// A proof of the ℝ equation [goal] `L = R` with quotients anywhere in it,
  /// each denominator nonzero (since 0.39.0): what Lean's `field_simp`
  /// then `ring` do. Each `p / d` is read as `p · d⁻¹` ([_realInverses]),
  /// `w = d⁻¹` an atom; with `D` the product of the denominators (each to
  /// the highest power its inverse has), the identity
  ///
  ///     D · L = D · R + Σ cⱼ · (dⱼ · wⱼ − 1)
  ///
  /// is a ring identity for cofactors `cⱼ` found by cancelling each `tⱼ ·
  /// wⱼ` (`tⱼ` standing for `dⱼ`) in `D · (L − R)`: what is left must vanish
  /// once each `tⱼ` is `dⱼ` again. Then `L = R` from `D ≠ 0` and each `dⱼ ·
  /// wⱼ − 1 = 0` (`field_cancel`, `field_mul_inv_sub`). A denominator is
  /// nonzero by a hypothesis `d ≠ 0`, or `0 < d` (`d < 0`) by linear
  /// arithmetic. Null when the goal has no quotient, a denominator is not
  /// known nonzero, or `L = R` is no field identity. A closer of
  /// [NativeProver._close], near the top only.
  Expr? _realFieldEq(TypeChecker tc, Expr goal, List<FVar> hyps) {
    if (!_realHelpersAvailable) return null;
    final (eq, sides) = appSpine(tc.whnfCore(goal));
    if (eq is! Const || '${eq.name}' != 'Eq' || sides.length != 3) return null;
    if (!_isReal(sides[0])) return null;
    final (l, r) = (sides[1], sides[2]);
    final lInverse = _realInverses(tc, l), rInverse = _realInverses(tc, r);
    if (lInverse == null && rInverse == null) return null;
    final (l2, pl) = lInverse ?? (l, _reflReal(l));
    final (r2, pr) = rInverse ?? (r, _reflReal(r));
    final atoms = <Expr>[];
    final pL = _realPolynomial(_realTerm(tc, l2, atoms));
    final pR = _realPolynomial(_realTerm(tc, r2, atoms));
    if (pL == null || pR == null) return null;
    final difference = _realSum(pL, pR, -Rational.one);
    // The inverse atoms `d⁻¹`, by index, and their denominators `d`.
    final denominators = <int, Expr>{};
    for (var i = 0; i < atoms.length; i++) {
      final (h, xs) = appSpine(atoms[i]);
      if (h is Const &&
          '${h.name}' == 'Inv.inv' &&
          xs.length == 3 &&
          _isReal(xs[0])) {
        denominators[i] = xs[2];
      }
    }
    if (denominators.isEmpty) return null;
    // The polynomial check first, in Dart: most equations that reach here
    // are no field identity, and the denominators' proofs run `linarith`.
    final cleared = _clearedDenominators(difference, denominators.keys);
    if (cleared == null) return null;
    final (powers, cofactors, remainder) = cleared;
    // The remainder, each `tⱼ` its `dⱼ` again, must vanish.
    final dPolynomials = <int, _RealPolynomial>{};
    for (final MapEntry(key: i, value: d) in denominators.entries) {
      final p = _realPolynomial(_realTerm(tc, d, atoms));
      if (p == null) return null;
      dPolynomials[i] = p;
    }
    final substituted = _substituteDenominators(remainder, dPolynomials);
    if (substituted == null || substituted.isNotEmpty) return null;
    // Only the denominators `D` keeps must be nonzero (an inverse that
    // cancelled out of `L − R` needs nothing). The facts once, for all.
    final known = _facts(tc, hyps);
    final facts = [
      for (final (proof, type) in known) ..._realFactsOf(tc, proof, type),
    ];
    final nonzeroCache = <Expr, Expr?>{};
    final nonzero = <int, Expr>{};
    for (final MapEntry(key: i, value: k) in powers.entries) {
      if (k == 0) continue;
      final proof = _realNonzero(
        tc,
        denominators[i]!,
        hyps,
        known,
        facts,
        nonzeroCache,
      );
      if (proof == null) return null;
      nonzero[i] = proof;
    }

    // The proof. `D ≠ 0`, `D` built as the helpers state it.
    final one = _sideOf(tc, _helper('field_one'), 1);
    var dExpr = one;
    var dProof = _helper('field_one_ne_zero');
    for (final MapEntry(key: i, value: k) in powers.entries) {
      for (var n = 0; n < k; n++) {
        dProof = mkApp(_helper('field_mul_ne_zero'), [
          denominators[i]!,
          dExpr,
          nonzero[i]!,
          dProof,
        ]);
        dExpr = _sideOf(tc, dProof, 1);
      }
    }
    // `s = Σ cⱼ · eⱼ = 0`, right-nested from `0`, each `eⱼ = dⱼ · wⱼ − 1`.
    //
    // The monomial [key] (a cofactor's) as an ℝ product: each index an
    // atom, or a stand-in `tⱼ` (at [_denominatorIndex] and past) its
    // denominator `dⱼ` again; the empty monomial `1`.
    Expr monomial(String key) {
      if (key.isEmpty) return one;
      Expr? product;
      for (final s in key.split(',')) {
        final idx = int.parse(s);
        final factor = idx >= _denominatorIndex
            ? denominators[idx - _denominatorIndex]!
            : atoms[idx];
        product = product == null
            ? factor
            : _realArith('HMul.hMul', 'Real.instMul', product, factor);
      }
      return product!;
    }

    var sProof = _helper('field_zero');
    var sExpr = _sideOf(tc, sProof, 1);
    for (final MapEntry(key: i, value: cofactor) in cofactors.entries) {
      final he = mkApp(_helper('field_mul_inv_sub'), [
        denominators[i]!,
        nonzero[i]!,
      ]);
      final e = _sideOf(tc, he, 1);
      for (final MapEntry(:key, :value) in cofactor.entries) {
        if (value.denominator != BigInt.one) return null;
        final negative = value.numerator.isNegative;
        sProof = mkApp(
          _helper(negative ? 'field_term_zero_neg' : 'field_term_zero'),
          [NatLit(value.numerator.abs()), monomial(key), e, sExpr, he, sProof],
        );
        sExpr = _sideOf(tc, sProof, 1);
      }
    }
    // `D · L₂ = D · R₂ + s`, a ring identity.
    final identity = _realRingEq(
      tc,
      _realArith('HMul.hMul', 'Real.instMul', dExpr, l2),
      _realArith(
        'HAdd.hAdd',
        'Real.instAdd',
        _realArith('HMul.hMul', 'Real.instMul', dExpr, r2),
        sExpr,
      ),
    );
    if (identity == null) return null;
    final middle = mkApp(_helper('field_cancel'), [
      dExpr,
      l2,
      r2,
      sExpr,
      dProof,
      identity,
      sProof,
    ]);
    final real = NativeProver._c('Real');
    Expr trans(Expr a, Expr b, Expr c, Expr ab, Expr bc) => mkApp(
      NativeProver._c('Eq.trans', NativeProver._one),
      [real, a, b, c, ab, bc],
    );
    final back = mkApp(NativeProver._c('Eq.symm', NativeProver._one), [
      real,
      r,
      r2,
      pr,
    ]);
    return trans(l, l2, r, pl, trans(l2, r2, r, middle, back));
  }

  /// A proof of the ℝ comparison [goal] `a < b` (`a ≤ b`; `>`, `≥` read
  /// flipped) with quotients anywhere in it, each denominator of known
  /// sign (since 0.43.0): what Lean's `rw [div_lt_iff₀ …]` (`…_of_neg`)
  /// then `linarith` do. As for [_realFieldEq], each `p / d` is `p · d⁻¹`;
  /// with `D` the denominators' product (each to the highest power its
  /// inverse has), `D · a − D · b = Q + Σ cⱼ · (dⱼ · wⱼ − 1)` for a
  /// quotient-free `Q`. Then `a < b` from `Q < 0` when `D > 0`, from `Q >
  /// 0` when `D < 0` (`cleared_lt_pos`, `cleared_lt_neg`), the sign of `Q`
  /// by `linarith` over [hyps], products included. A denominator's sign is
  /// a hypothesis's, linear arithmetic's, or a product's of such
  /// ([_realSign]). Null when the goal has no quotient, a sign is unknown,
  /// or `Q`'s is not proved. A closer of [NativeProver._close], near the
  /// top only.
  ///
  /// Runs outside [_realLinarith], so its own `linarith` calls (the signs,
  /// `Q`'s) get [hyps] as [_linarithHyps], for the atoms' facts, and fresh
  /// caches: as [_realNonzeroUncached], restored after.
  Expr? _realClearedComparison(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final outerHyps = _linarithHyps;
    final outerCache = _supremumFactsCache;
    final outerBases = _nonnegativeBaseCache;
    _linarithHyps = hyps;
    _supremumFactsCache = {};
    _nonnegativeBaseCache = {};
    try {
      return _realClearedComparisonWithin(tc, goal, hyps);
    } finally {
      _linarithHyps = outerHyps;
      _supremumFactsCache = outerCache;
      _nonnegativeBaseCache = outerBases;
    }
  }

  /// [_realClearedComparison]'s work, the `linarith` state already set.
  Expr? _realClearedComparisonWithin(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps,
  ) {
    if (!_realHelpersAvailable) return null;
    final comparison = _realGoal(tc, goal);
    if (comparison == null || comparison.$1 == 'eq') return null;
    final (rel, a, b) = comparison;
    final aInverse = _realInverses(tc, a), bInverse = _realInverses(tc, b);
    if (aInverse == null && bInverse == null) return null;
    final (a2, pa) = aInverse ?? (a, _reflReal(a));
    final (b2, pb) = bInverse ?? (b, _reflReal(b));
    final atoms = <Expr>[];
    final pA = _realPolynomial(_realTerm(tc, a2, atoms));
    final pB = _realPolynomial(_realTerm(tc, b2, atoms));
    if (pA == null || pB == null) return null;
    final difference = _realSum(pA, pB, -Rational.one);
    final denominators = <int, Expr>{};
    for (var i = 0; i < atoms.length; i++) {
      final (h, xs) = appSpine(atoms[i]);
      if (h is Const &&
          '${h.name}' == 'Inv.inv' &&
          xs.length == 3 &&
          _isReal(xs[0])) {
        denominators[i] = xs[2];
      }
    }
    if (denominators.isEmpty) return null;
    final cleared = _clearedDenominators(difference, denominators.keys);
    if (cleared == null) return null;
    final (powers, cofactors, remainder) = cleared;
    final dPolynomials = <int, _RealPolynomial>{};
    for (final MapEntry(key: i, value: d) in denominators.entries) {
      final p = _realPolynomial(_realTerm(tc, d, atoms));
      if (p == null) return null;
      dPolynomials[i] = p;
    }
    final q = _substituteDenominators(remainder, dPolynomials);
    if (q == null) return null;
    // Each kept denominator's sign; `D` built from them, as the helpers
    // state it, with its sign.
    final known = _facts(tc, hyps);
    final facts = [
      for (final (proof, type) in known) ..._realFactsOf(tc, proof, type),
    ];
    final signCache = <Expr, (bool, Expr)?>{};
    final one = _sideOf(tc, _helper('field_one'), 1);
    var dExpr = one;
    var dPositive = true;
    var dSign = _helper('sign_one');
    final nonzero = <int, Expr>{};
    for (final MapEntry(key: i, value: k) in powers.entries) {
      if (k == 0) continue;
      final d = denominators[i]!;
      final sign = _realSign(tc, d, facts, signCache);
      if (sign == null) return null;
      final (positive, proof) = sign;
      nonzero[i] = mkApp(
        _helper(positive ? 'field_ne_of_pos' : 'field_ne_of_neg'),
        [d, proof],
      );
      for (var n = 0; n < k; n++) {
        final helper = switch ((positive, dPositive)) {
          (true, true) => 'sign_mul_pos_pos',
          (true, false) => 'sign_mul_pos_neg',
          (false, true) => 'sign_mul_neg_pos',
          (false, false) => 'sign_mul_neg_neg',
        };
        dSign = mkApp(_helper(helper), [d, dExpr, proof, dSign]);
        dExpr = _realArith('HMul.hMul', 'Real.instMul', d, dExpr);
        dPositive = positive == dPositive;
      }
    }
    // `T = Σ cⱼ · eⱼ = 0`, each `eⱼ = dⱼ · wⱼ − 1`, as in [_realFieldEq].
    var tProof = _helper('field_zero');
    var tExpr = _sideOf(tc, tProof, 1);
    for (final MapEntry(key: i, value: cofactor) in cofactors.entries) {
      final he = mkApp(_helper('field_mul_inv_sub'), [
        denominators[i]!,
        nonzero[i]!,
      ]);
      final e = _sideOf(tc, he, 1);
      for (final MapEntry(:key, :value) in cofactor.entries) {
        if (value.denominator != BigInt.one) return null;
        tProof = mkApp(
          _helper(
            value.numerator.isNegative
                ? 'field_term_zero_neg'
                : 'field_term_zero',
          ),
          [
            NatLit(value.numerator.abs()),
            _clearedMonomial(key, atoms, denominators, one),
            e,
            tExpr,
            he,
            tProof,
          ],
        );
        tExpr = _sideOf(tc, tProof, 1);
      }
    }
    // `Q`, quotient-free, as an expression.
    var qExpr = _realZero;
    for (final MapEntry(:key, :value) in q.entries) {
      if (value.denominator != BigInt.one) return null;
      final n = value.numerator.abs();
      final m = _monomialExpr(key, atoms, one);
      final term = n == BigInt.one
          ? m
          : _realArith(
              'HMul.hMul',
              'Real.instMul',
              _sideOf(tc, App(_helper('real_nat'), NatLit(n)), 1),
              m,
            );
      qExpr = _realArith(
        value.numerator.isNegative ? 'HSub.hSub' : 'HAdd.hAdd',
        value.numerator.isNegative ? 'Real.instSub' : 'Real.instAdd',
        qExpr,
        term,
      );
    }
    // `D · a₂ − D · b₂ = Q + T`, a ring identity; `= Q` with `T = 0`.
    final da = _realArith('HMul.hMul', 'Real.instMul', dExpr, a2);
    final db = _realArith('HMul.hMul', 'Real.instMul', dExpr, b2);
    final identity = _realRingEq(
      tc,
      _realArith('HSub.hSub', 'Real.instSub', da, db),
      _realArith('HAdd.hAdd', 'Real.instAdd', qExpr, tExpr),
    );
    if (identity == null) return null;
    final equation = mkApp(_helper('cleared_eq'), [
      da,
      db,
      qExpr,
      tExpr,
      identity,
      tProof,
    ]);
    // `Q`'s sign by linear arithmetic over the hypotheses.
    final qSign = dPositive
        ? _realComparisonProof(tc, rel, qExpr, _realZero, facts)
        : _realComparisonProof(tc, rel, _realZero, qExpr, facts);
    if (qSign == null) return null;
    final cleared2 = mkApp(
      _helper('cleared_${rel}_${dPositive ? 'pos' : 'neg'}'),
      [dExpr, a2, b2, qExpr, dSign, equation, qSign],
    );
    return mkApp(_helper('cleared_transport_$rel'), [
      a,
      a2,
      b,
      b2,
      pa,
      pb,
      cleared2,
    ]);
  }

  /// The monomial [key] as an ℝ product, each index an atom or (at
  /// [_denominatorIndex] and past) a stand-in `tⱼ` its denominator `dⱼ`
  /// again; the empty monomial [one]. For [_realClearedComparison]'s
  /// cofactors (as `monomial` in [_realFieldEq]).
  static Expr _clearedMonomial(
    String key,
    List<Expr> atoms,
    Map<int, Expr> denominators,
    Expr one,
  ) {
    if (key.isEmpty) return one;
    Expr? product;
    for (final s in key.split(',')) {
      final idx = int.parse(s);
      final factor = idx >= _denominatorIndex
          ? denominators[idx - _denominatorIndex]!
          : atoms[idx];
      product = product == null
          ? factor
          : _realArith('HMul.hMul', 'Real.instMul', product, factor);
    }
    return product!;
  }

  /// The sign of [d] over ℝ, `(positive, proof)` (`0 < d` or `d < 0`), or
  /// null: by linear arithmetic over [facts], or as a product of factors
  /// of known signs. Each once per comparison ([cache]). For
  /// [_realClearedComparison], which sets the `linarith` state.
  (bool, Expr)? _realSign(
    TypeChecker tc,
    Expr d,
    List<_RealFact> facts,
    Map<Expr, (bool, Expr)?> cache,
  ) {
    if (cache.containsKey(d)) return cache[d];
    (bool, Expr)? compute() {
      final (h, xs) = appSpine(d);
      if (h is Const &&
          '${h.name}' == 'HMul.hMul' &&
          xs.length == 6 &&
          _isReal(xs[0])) {
        final x = _realSign(tc, xs[4], facts, cache);
        final y = x == null ? null : _realSign(tc, xs[5], facts, cache);
        if (x != null && y != null) {
          final helper = switch ((x.$1, y.$1)) {
            (true, true) => 'sign_mul_pos_pos',
            (true, false) => 'sign_mul_pos_neg',
            (false, true) => 'sign_mul_neg_pos',
            (false, false) => 'sign_mul_neg_neg',
          };
          return (
            x.$1 == y.$1,
            mkApp(_helper(helper), [xs[4], xs[5], x.$2, y.$2]),
          );
        }
      }
      final positive = _realComparisonProof(
        tc,
        'lt',
        _realZero,
        d,
        facts,
        nonlinear: false,
      );
      if (positive != null) return (true, positive);
      final negative = _realComparisonProof(
        tc,
        'lt',
        d,
        _realZero,
        facts,
        nonlinear: false,
      );
      if (negative != null) return (false, negative);
      return null;
    }

    return cache[d] = compute();
  }

  /// A proof of the ℝ equation [goal] `L = R` from equations among [hyps]
  /// that give an atom's value (`geomSum(r, 0) = 0`, `f(x) = 2`; a
  /// variable too, `x = y + 1`), each substituted (since 0.42.0): what
  /// Lean's `simp_all`, `rw [h]` or `subst` then `ring` do. With `a = v`
  /// each such equation, `L − R = Σ cⱼ · (aⱼ − vⱼ)` is a ring identity for
  /// cofactors found by dividing out each `aⱼ − vⱼ` ([_substituteAtom]),
  /// when what is left vanishes; then `L = R` by `field_cancel` at `D = 1`.
  /// Null otherwise. A closer of [NativeProver._close], near the top only.
  Expr? _realRingByEquations(TypeChecker tc, Expr goal, List<FVar> hyps) {
    if (!_realHelpersAvailable) return null;
    // Without hypotheses, only a goal's sums give equations ([_sumFacts]):
    // none, nothing to read.
    if (hyps.isEmpty && !_mentionsConstant(goal, 'Finset.sum')) return null;
    final (eq, sides) = appSpine(tc.whnfCore(goal));
    if (eq is! Const || '${eq.name}' != 'Eq' || sides.length != 3) return null;
    if (!_isReal(sides[0])) return null;
    final (l, r) = (sides[1], sides[2]);
    final atoms = <Expr>[];
    final pL = _realPolynomial(_realTerm(tc, l, atoms));
    final pR = _realPolynomial(_realTerm(tc, r, atoms));
    if (pL == null || pR == null) return null;
    var difference = _realSum(pL, pR, -Rational.one);
    // A plain ring identity is [_realRing]'s.
    if (difference.isEmpty) return null;
    List<int> indices(String key) =>
        key.isEmpty ? <int>[] : [for (final s in key.split(',')) int.parse(s)];
    // The equations `a = v` (or `v = a`), `a` an atom `v` does not mention:
    // the atom, its value, and a proof of `a = v`.
    final substitutions = <(int, _RealPolynomial, Expr, Expr, Expr)>[];
    final real = NativeProver._c('Real');
    // The hypotheses' equations, and (since 0.46.0) the goal's sums' over
    // `range 0` and `range (m + 1)` ([_sumFacts]): `(1 − r) · ∑ … = 1 −
    // r⁰`, a sum's induction step.
    final equations = [
      ..._facts(tc, hyps),
      for (final proof in _sumFacts(atoms))
        (proof, tc.infer(proof, inferOnly: true)),
    ];
    if (equations.isEmpty) return null;
    for (final (proof, type) in equations) {
      final (e, s) = appSpine(tc.whnfCore(type));
      if (e is! Const || '${e.name}' != 'Eq' || s.length != 3) continue;
      if (!_isReal(s[0])) continue;
      for (final (atomSide, valueSide, flipped) in [
        (s[1], s[2], false),
        (s[2], s[1], true),
      ]) {
        final pa = _realPolynomial(_realTerm(tc, atomSide, atoms));
        if (pa == null || pa.length != 1) continue;
        final key = pa.keys.single;
        if (key.isEmpty || key.contains(',') || pa[key] != Rational.one) {
          continue;
        }
        final atom = int.parse(key);
        final pv = _realPolynomial(_realTerm(tc, valueSide, atoms));
        if (pv == null || pv.keys.any((k) => indices(k).contains(atom))) {
          continue;
        }
        final equal = flipped
            ? mkApp(NativeProver._c('Eq.symm', NativeProver._one), [
                real,
                s[1],
                s[2],
                proof,
              ])
            : proof;
        substitutions.add((atom, pv, equal, atomSide, valueSide));
        break;
      }
    }
    if (substitutions.isEmpty) return null;
    // Each equation substituted, in rounds until nothing changes (a value
    // may bring back an atom an earlier equation gives: `f(x) = g(x)`
    // after `g(x) = c`), at most [_maxSubstitutionRounds]; each one's
    // cofactors summed over the rounds.
    final cofactors = [for (final _ in substitutions) <String, Rational>{}];
    for (var round = 0; round < _maxSubstitutionRounds; round++) {
      var changed = false;
      for (var j = 0; j < substitutions.length; j++) {
        final (atom, value, _, _, _) = substitutions[j];
        final step = _substituteAtom(difference, atom, value);
        if (step == null) return null;
        final (rest, cofactor) = step;
        if (cofactor.isEmpty) continue;
        changed = true;
        cofactors[j] = _realSum(cofactors[j], cofactor, Rational.one);
        difference = rest;
      }
      if (!changed || difference.isEmpty) break;
    }
    if (difference.isNotEmpty) return null;

    // `s = Σ cⱼ · (aⱼ − vⱼ) = 0`, right-nested from `0`.
    final one = _sideOf(tc, _helper('field_one'), 1);
    var sProof = _helper('field_zero');
    var sExpr = _sideOf(tc, sProof, 1);
    for (var j = 0; j < substitutions.length; j++) {
      final (_, _, equal, a, v) = substitutions[j];
      final he = mkApp(_helper('sub_eq_zero_of_eq\''), [a, v, equal]);
      final e = _sideOf(tc, he, 1);
      for (final MapEntry(:key, :value) in cofactors[j].entries) {
        if (value.denominator != BigInt.one) return null;
        final negative = value.numerator.isNegative;
        sProof = mkApp(
          _helper(negative ? 'field_term_zero_neg' : 'field_term_zero'),
          [
            NatLit(value.numerator.abs()),
            _monomialExpr(key, atoms, one),
            e,
            sExpr,
            he,
            sProof,
          ],
        );
        sExpr = _sideOf(tc, sProof, 1);
      }
    }
    // `1 · L = 1 · R + s`, a ring identity; then `L = R`.
    final identity = _realRingEq(
      tc,
      _realArith('HMul.hMul', 'Real.instMul', one, l),
      _realArith(
        'HAdd.hAdd',
        'Real.instAdd',
        _realArith('HMul.hMul', 'Real.instMul', one, r),
        sExpr,
      ),
    );
    if (identity == null) return null;
    return mkApp(_helper('field_cancel'), [
      one,
      l,
      r,
      sExpr,
      _helper('field_one_ne_zero'),
      identity,
      sProof,
    ]);
  }

  /// The most rounds [_realRingByEquations] substitutes its equations in:
  /// enough for a chain of a few (`f(x) = g(x)`, `g(x) = c`), and bounded
  /// when values feed one another.
  static const _maxSubstitutionRounds = 4;

  /// [p] with atom [atom] replaced by [replacement], and the cofactor `c`
  /// with `p = p[atom := replacement] + c · (atom − replacement)` as
  /// polynomials: each monomial `m · aᵏ` gives `m · (aᵏ − vᵏ) = m · (a −
  /// v) · Σ aᵏ⁻¹⁻ⁱ vⁱ`. Null past [_maxRealMonomials]. For
  /// [_realRingByEquations].
  static (_RealPolynomial, _RealPolynomial)? _substituteAtom(
    _RealPolynomial p,
    int atom,
    _RealPolynomial replacement,
  ) {
    var rest = <String, Rational>{};
    var cofactor = <String, Rational>{};
    for (final MapEntry(:key, value: coefficient) in p.entries) {
      final indices = key.isEmpty
          ? <int>[]
          : [for (final s in key.split(',')) int.parse(s)];
      final k = indices.where((x) => x == atom).length;
      final others = [
        for (final x in indices)
          if (x != atom) x,
      ]..sort();
      final m = <String, Rational>{others.join(','): coefficient};
      if (k == 0) {
        rest = _realSum(rest, m, Rational.one);
        continue;
      }
      // `m · vᵏ` into the rest; `m · Σ aᵏ⁻¹⁻ⁱ vⁱ` into the cofactor.
      _RealPolynomial? power = _realConstant(Rational.one);
      final powers = <_RealPolynomial>[power];
      for (var i = 0; i < k; i++) {
        power = _realProduct(power!, replacement);
        if (power == null) return null;
        powers.add(power);
      }
      final mv = _realProduct(m, powers[k]);
      if (mv == null) return null;
      rest = _realSum(rest, mv, Rational.one);
      for (var i = 0; i < k; i++) {
        final aPower = <String, Rational>{
          List.filled(k - 1 - i, atom).join(','): Rational.one,
        };
        final term = _realProduct(m, aPower);
        final full = term == null ? null : _realProduct(term, powers[i]);
        if (full == null) return null;
        cofactor = _realSum(cofactor, full, Rational.one);
      }
    }
    if (rest.length > _maxRealMonomials ||
        cofactor.length > _maxRealMonomials) {
      return null;
    }
    return (rest, cofactor);
  }

  /// The monomial [key] as an ℝ product of [atoms] (the empty monomial
  /// [one]). For [_realRingByEquations]' cofactors.
  static Expr _monomialExpr(String key, List<Expr> atoms, Expr one) {
    if (key.isEmpty) return one;
    Expr? product;
    for (final s in key.split(',')) {
      final factor = atoms[int.parse(s)];
      product = product == null
          ? factor
          : _realArith('HMul.hMul', 'Real.instMul', product, factor);
    }
    return product!;
  }

  /// Where [_clearedDenominators] numbers its stand-ins `tⱼ` for the
  /// denominators: `tⱼ` is atom `_denominatorIndex + j` (`j` the inverse
  /// atom's index), past any real atom.
  static const _denominatorIndex = 1000000;

  /// [difference] (over atoms, some of them inverses `wⱼ = dⱼ⁻¹`, their
  /// indices [inverses]) times `D = Π tⱼ^kⱼ` (`kⱼ` the highest power of
  /// `wⱼ` in it), with every `tⱼ · wⱼ` cancelled: `(kⱼ, cofactors,
  /// remainder)` with `D · difference = remainder + Σ cⱼ · (tⱼ · wⱼ − 1)`
  /// as polynomials, no `wⱼ` in the remainder. Null when one is left there
  /// or the polynomials grow past [_maxRealMonomials]. For [_realFieldEq].
  static (Map<int, int>, Map<int, _RealPolynomial>, _RealPolynomial)?
  _clearedDenominators(_RealPolynomial difference, Iterable<int> inverses) {
    // A monomial key's atom indices, with repetition (`'0,0,3'`: atom 0
    // squared times atom 3), as the cancellation counts them.
    List<int> indices(String key) =>
        key.isEmpty ? <int>[] : [for (final s in key.split(',')) int.parse(s)];
    // `c · monomial` added into [p], under the monomial's canonical
    // (sorted) key, a coefficient that cancels removed: how the cofactors
    // and the remainder accumulate.
    void addTo(_RealPolynomial p, List<int> monomial, Rational c) {
      final key = (List.of(monomial)..sort()).join(',');
      final sum = (p[key] ?? Rational.zero) + c;
      if (sum.isZero) {
        p.remove(key);
      } else {
        p[key] = sum;
      }
    }

    final powers = <int, int>{for (final i in inverses) i: 0};
    for (final key in difference.keys) {
      final m = indices(key);
      for (final i in inverses) {
        final k = m.where((x) => x == i).length;
        if (k > powers[i]!) powers[i] = k;
      }
    }
    final cofactors = <int, _RealPolynomial>{for (final i in inverses) i: {}};
    final remainder = <String, Rational>{};
    for (final MapEntry(:key, :value) in difference.entries) {
      var monomial = [
        ...indices(key),
        for (final i in inverses)
          for (var k = 0; k < powers[i]!; k++) _denominatorIndex + i,
      ];
      for (final i in inverses) {
        final t = _denominatorIndex + i;
        final ts = monomial.where((x) => x == t).length;
        final ws = monomial.where((x) => x == i).length;
        final pairs = ts < ws ? ts : ws;
        if (pairs == 0) continue;
        // `m = m' · (t·w)^r = m' + m' · (1 + t·w + … + (t·w)^(r−1)) ·
        // (t·w − 1)`.
        final rest = List.of(monomial);
        for (var k = 0; k < pairs; k++) {
          rest
            ..remove(t)
            ..remove(i);
        }
        for (var k = 0; k < pairs; k++) {
          addTo(cofactors[i]!, [
            ...rest,
            for (var n = 0; n < k; n++) ...[t, i],
          ], value);
        }
        monomial = rest;
      }
      if (monomial.any(inverses.contains)) return null;
      addTo(remainder, monomial, value);
    }
    if (remainder.length > _maxRealMonomials ||
        cofactors.values.any((c) => c.length > _maxRealMonomials)) {
      return null;
    }
    cofactors.removeWhere((_, c) => c.isEmpty);
    return (powers, cofactors, remainder);
  }

  /// [p] with each stand-in `tⱼ` ([_denominatorIndex]` + j`) replaced by
  /// the denominator's polynomial [denominators]`[j]`, or null past
  /// [_maxRealMonomials]. For [_realFieldEq]'s check that the remainder
  /// vanishes.
  static _RealPolynomial? _substituteDenominators(
    _RealPolynomial p,
    Map<int, _RealPolynomial> denominators,
  ) {
    var total = <String, Rational>{};
    for (final MapEntry(:key, :value) in p.entries) {
      _RealPolynomial? term = _realConstant(value);
      if (key.isNotEmpty) {
        for (final s in key.split(',')) {
          final idx = int.parse(s);
          final factor = idx >= _denominatorIndex
              ? denominators[idx - _denominatorIndex]!
              : <String, Rational>{'$idx': Rational.one};
          term = _realProduct(term!, factor);
          if (term == null) return null;
        }
      }
      total = _realSum(total, term!, Rational.one);
    }
    return total;
  }

  /// A proof that [d] ≠ 0 over ℝ, or null: a hypothesis stating it (among
  /// [known], [hyps]' facts); a product or power of nonzero factors (`a *
  /// b`, `a ^ n`); or `0 < d` (`d < 0`) by linear arithmetic over [facts],
  /// with [hyps] as the `linarith`'s own (so the supremum's facts count).
  /// Each denominator once ([cache], shared by one equation's). For
  /// [_realFieldEq]'s denominators.
  Expr? _realNonzero(
    TypeChecker tc,
    Expr d,
    List<FVar> hyps,
    List<(Expr, Expr)> known,
    List<_RealFact> facts,
    Map<Expr, Expr?> cache,
  ) {
    if (cache.containsKey(d)) return cache[d];
    return cache[d] = _realNonzeroUncached(tc, d, hyps, known, facts, cache);
  }

  /// [_realNonzero], computed.
  Expr? _realNonzeroUncached(
    TypeChecker tc,
    Expr d,
    List<FVar> hyps,
    List<(Expr, Expr)> known,
    List<_RealFact> facts,
    Map<Expr, Expr?> cache,
  ) {
    final ne = mkApp(NativeProver._c('Ne', NativeProver._one), [
      NativeProver._c('Real'),
      d,
      _realZero,
    ]);
    for (final (proof, type) in known) {
      if (NativeProver._defEqWithin(tc, type, ne)) return proof;
    }
    Expr? factor(Expr x) => _realNonzero(tc, x, hyps, known, facts, cache);
    final (h, xs) = appSpine(d);
    if (h is Const && xs.length == 6 && _isReal(xs[0])) {
      switch ('${h.name}') {
        // A product of nonzero factors (`a * b` from `a ≠ 0`, `b ≠ 0`).
        case 'HMul.hMul':
          final a = factor(xs[4]);
          final b = a == null ? null : factor(xs[5]);
          if (a != null && b != null) {
            return mkApp(_helper('field_mul_ne_zero'), [xs[4], xs[5], a, b]);
          }
        // A power of a nonzero base (`a ^ 2` from `a ≠ 0`).
        case 'HPow.hPow' when _isNat(xs[1]):
          final a = factor(xs[4]);
          if (a != null) {
            return mkApp(_helper('field_pow_ne_zero'), [xs[4], xs[5], a]);
          }
      }
    }
    // Linear arithmetic, with [hyps] as `_realLinarith` sets them.
    final outerHyps = _linarithHyps;
    final outerCache = _supremumFactsCache;
    final outerBases = _nonnegativeBaseCache;
    _linarithHyps = hyps;
    _supremumFactsCache = {};
    _nonnegativeBaseCache = {};
    try {
      final positive = _realComparisonProof(
        tc,
        'lt',
        _realZero,
        d,
        facts,
        nonlinear: false,
      );
      if (positive != null) {
        return mkApp(_helper('field_ne_of_pos'), [d, positive]);
      }
      final negative = _realComparisonProof(
        tc,
        'lt',
        d,
        _realZero,
        facts,
        nonlinear: false,
      );
      if (negative != null) {
        return mkApp(_helper('field_ne_of_neg'), [d, negative]);
      }
      return null;
    } finally {
      _linarithHyps = outerHyps;
      _supremumFactsCache = outerCache;
      _nonnegativeBaseCache = outerBases;
    }
  }

  /// The [index]th argument (1: the left side) of the `Eq`/`Ne` [proof]
  /// states, as its type has it. For [_realFieldEq], which reads the terms
  /// it builds off its helpers' statements.
  static Expr _sideOf(TypeChecker tc, Expr proof, int index) {
    final (_, args) = appSpine(tc.whnfCore(tc.infer(proof, inferOnly: true)));
    return args[index];
  }

  /// `(F, D, P)` when [type] is `∀ y : D, F y = P` at ℝ with `F` a free
  /// variable not in `P` (`P` under the binder `y`), else null. For
  /// [_realRingByDefinitions].
  (FVar, Expr, Expr)? _definedFunction(TypeChecker tc, Expr type) {
    final pi = tc.whnfCore(type);
    if (pi is! Pi) return null;
    final (eq, sides) = appSpine(pi.body);
    if (eq is! Const || '${eq.name}' != 'Eq' || sides.length != 3) return null;
    if (!_isReal(sides[0])) return null;
    final lhs = sides[1];
    if (lhs is! App ||
        lhs.fn is! FVar ||
        lhs.arg is! BVar ||
        (lhs.arg as BVar).index != 0) {
      return null;
    }
    final f = lhs.fn as FVar;
    if (NativeProver._mentions(sides[2], f)) return null;
    return (f, pi.type, sides[2]);
  }

  /// The level `u` of [type]'s sort `Sort u`, or null. For the universe
  /// arguments of [_realRingByDefinitions]' `funext` and `congrArg`.
  static Level? _sortLevel(TypeChecker tc, Expr type) {
    final sort = tc.whnf(tc.infer(type, inferOnly: true));
    return sort is Sort ? sort.level : null;
  }

  /// [e] with every β-redex `(λ y, b) a` reduced, nothing else: the goal
  /// [_realRingByDefinitions] rewrites, `F x` become `P[x]` as the reifiers
  /// read them.
  static Expr _betaRedexes(Expr e) => switch (e) {
    App(:final fn, :final arg) => switch (_betaRedexes(fn)) {
      Lam(:final body) => _betaRedexes(instantiate1(body, _betaRedexes(arg))),
      final f => App(f, _betaRedexes(arg)),
    },
    Lam(:final name, :final type, :final body, :final info) => Lam(
      name,
      _betaRedexes(type),
      _betaRedexes(body),
      info,
    ),
    Pi(:final name, :final type, :final body, :final info) => Pi(
      name,
      _betaRedexes(type),
      _betaRedexes(body),
      info,
    ),
    _ => e,
  };

  /// `@Eq.refl ℝ e`.
  static Expr _reflReal(Expr e) => mkApp(
    NativeProver._c('Eq.refl', NativeProver._one),
    [NativeProver._c('Real'), e],
  );

  /// [e] with each `p / d` among its ring operations
  /// (`+`, `-`, `*`, unary `-`, `^ n`) as `p * d⁻¹`, and a proof of `e =`
  /// that; null when there is none. Atoms (`|t|`, `f(x)`, `d⁻¹` itself)
  /// are left as they are. For [_realRingWithInverses].
  (Expr, Expr)? _realInverses(TypeChecker tc, Expr e) {
    final (h, xs) = appSpine(e);
    if (h is! Const) return null;
    bool homogeneous() =>
        xs.length == 6 && _isReal(xs[0]) && _isReal(xs[1]) && _isReal(xs[2]);
    // Both operands' rewrites, unchanged ones as themselves with `rfl`.
    (Expr, Expr, Expr, Expr)? operands() {
      final l = _realInverses(tc, xs[4]), r = _realInverses(tc, xs[5]);
      if (l == null && r == null) return null;
      final (l2, pl) = l ?? (xs[4], _reflReal(xs[4]));
      final (r2, pr) = r ?? (xs[5], _reflReal(xs[5]));
      return (l2, pl, r2, pr);
    }

    switch ('${h.name}') {
      case final op && ('HAdd.hAdd' || 'HSub.hSub' || 'HMul.hMul')
          when homogeneous():
        final o = operands();
        if (o == null) return null;
        final (l2, pl, r2, pr) = o;
        final congr = switch (op) {
          'HAdd.hAdd' => 'add_congr\'',
          'HSub.hSub' => 'sub_congr\'',
          _ => 'mul_congr\'',
        };
        return (
          mkApp(h, [...xs.sublist(0, 4), l2, r2]),
          mkApp(_helper(congr), [xs[4], l2, xs[5], r2, pl, pr]),
        );
      case 'Neg.neg' when xs.length == 3 && _isReal(xs[0]):
        final inner = _realInverses(tc, xs[2]);
        if (inner == null) return null;
        final (t2, pt) = inner;
        return (
          mkApp(h, [xs[0], xs[1], t2]),
          mkApp(_helper('neg_congr\''), [xs[2], t2, pt]),
        );
      case 'HPow.hPow'
          when xs.length == 6 &&
              _isReal(xs[0]) &&
              _isNat(xs[1]) &&
              _isReal(xs[2]):
        final inner = _realInverses(tc, xs[4]);
        if (inner == null) return null;
        final (t2, pt) = inner;
        return (
          mkApp(h, [...xs.sublist(0, 4), t2, xs[5]]),
          mkApp(_helper('pow_congr\''), [xs[4], t2, xs[5], pt]),
        );
      case 'HDiv.hDiv' when homogeneous():
        // `p / d = p * d⁻¹`, its right side read off the helper. A numeral
        // `d` too (`2⁻¹` an atom): this runs only once the plain identity
        // failed, where `p / 2` as an atom proves nothing either.
        final (p, d) = (xs[4], xs[5]);
        final split = mkApp(_helper('div_eq_mul_inv\''), [p, d]);
        final (_, eqArgs) = appSpine(
          tc.whnfCore(tc.infer(split, inferOnly: true)),
        );
        final product = eqArgs[2];
        final inner = _realInverses(tc, p);
        if (inner == null) return (product, split);
        // `p * d⁻¹ = p' * d⁻¹` after it, `p` rewritten too.
        final (p2, pp) = inner;
        final (mul, mulArgs) = appSpine(product);
        final inverse = mulArgs[5];
        final product2 = mkApp(mul, [...mulArgs.sublist(0, 4), p2, inverse]);
        final carry = mkApp(_helper('mul_congr\''), [
          p,
          p2,
          inverse,
          inverse,
          pp,
          _reflReal(inverse),
        ]);
        return (
          product2,
          mkApp(NativeProver._c('Eq.trans', NativeProver._one), [
            NativeProver._c('Real'),
            e,
            product,
            product2,
            split,
            carry,
          ]),
        );
    }
    return null;
  }

  /// A proof of `f(…, A, …) = f(…, B, …)` over ℝ from `A = B` by ring
  /// normalisation (`congr_real`), or null: what `ring_nf` does under a
  /// function (`|u n + v n - (a + b)| = |u n - a + (v n - b)|`). The two
  /// sides must apply the same constant to arguments that agree but for
  /// one, at ℝ. For [_realRing], when the sides are no ring identity.
  Expr? _realRingUnder(TypeChecker tc, Expr a, Expr b) =>
      _realCongruence(tc, a, b, (x, y) => _realRingEq(tc, x, y));

  /// A proof of `f(…, A, …) = f(…, B, …)` over ℝ (the same constant, its
  /// arguments agreeing but for one, at ℝ) by `congr_real` from [inner]'s
  /// proof of `A = B`, or null. For [_realRingUnder] (a ring identity) and
  /// [_realCongruenceByFact] (a hypothesis).
  Expr? _realCongruence(
    TypeChecker tc,
    Expr a,
    Expr b,
    Expr? Function(Expr, Expr) inner,
  ) {
    final (ha, xa) = appSpine(a);
    final (hb, xb) = appSpine(b);
    if (ha is! Const || hb is! Const || !identical(ha.name, hb.name)) {
      return null;
    }
    if (xa.length != xb.length) return null;
    var differing = -1;
    for (var i = 0; i < xa.length; i++) {
      if (NativeProver._defEqWithin(tc, xa[i], xb[i])) continue;
      if (differing >= 0) return null;
      differing = i;
    }
    if (differing < 0) return null;
    final i = differing;
    final real = NativeProver._c('Real');
    if (!NativeProver._defEqWithin(
          tc,
          tc.infer(xa[i], inferOnly: true),
          real,
        ) ||
        !NativeProver._defEqWithin(tc, tc.infer(a, inferOnly: true), real)) {
      return null;
    }
    final equal = inner(xa[i], xb[i]);
    if (equal == null) return null;
    // `fun x => f(…, x, …)`: the other arguments are closed (no loose
    // bound variables), so they go under the binder as they are.
    final f = Lam(
      KName.parse('x'),
      real,
      mkApp(ha, [for (var k = 0; k < xa.length; k++) k == i ? BVar(0) : xa[k]]),
      BinderInfo.defaultInfo,
    );
    return mkApp(_helper('congr_real'), [f, xa[i], xb[i], equal]);
  }

  /// A proof of the ℝ equation [goal], `f(…, A, …) = f(…, B, …)`, from a
  /// hypothesis `A = B` (or `B = A`) by `congr_real` (since 0.29.0):
  /// `|r - c * d| = |c * (q - d)|` from `r - c * d = c * (q - d)`, as
  /// Lean's `rw [h]` does. Null otherwise. A closer of
  /// [NativeProver._close].
  Expr? _realCongruenceByFact(TypeChecker tc, Expr goal, List<FVar> hyps) {
    if (!_realHelpersAvailable) return null;
    final (eq, sides) = appSpine(tc.whnfCore(goal));
    if (eq is! Const || '${eq.name}' != 'Eq' || sides.length != 3) return null;
    if (!_isReal(sides[0])) return null;
    final facts = _facts(tc, hyps);
    Expr? fact(Expr x, Expr y) {
      for (final (proof, type) in facts) {
        final (e, s) = appSpine(tc.whnfCore(type));
        if (e is! Const || '${e.name}' != 'Eq' || s.length != 3) continue;
        if (!_isReal(s[0])) continue;
        if (NativeProver._defEqWithin(tc, s[1], x) &&
            NativeProver._defEqWithin(tc, s[2], y)) {
          return proof;
        }
        if (NativeProver._defEqWithin(tc, s[1], y) &&
            NativeProver._defEqWithin(tc, s[2], x)) {
          return mkApp(NativeProver._c('Eq.symm', NativeProver._one), [
            s[0],
            s[1],
            s[2],
            proof,
          ]);
        }
      }
      return null;
    }

    return _realCongruence(tc, sides[1], sides[2], fact);
  }

  /// A proof of `a = b` over ℝ by ring normalisation (`ring_eq`), or null
  /// when their polynomials differ. For [_realRing], and for [_certify]'s
  /// closing identity (the scaled sum is zero).
  Expr? _realRingEq(TypeChecker tc, Expr a, Expr b) {
    final atoms = <Expr>[];
    final ta = _realTerm(tc, a, atoms), tb = _realTerm(tc, b, atoms);
    final pa = _realPolynomial(ta), pb = _realPolynomial(tb);
    // Equal polynomials here mean equal `toPoly` normal forms in the
    // kernel (both are canonical): the Dart comparison spares the kernel
    // evaluating a failing one.
    if (pa == null || pb == null || !_samePolynomial(pa, pb)) return null;
    final ctx = _context(atoms, element: 'Real', zero: _realZero);
    final ea = _grindExpr(ta), eb = _grindExpr(tb);
    // `rfl : (ea.toPoly == eb.toPoly) = true`, which the kernel checks by
    // evaluating the comparison.
    final proof = mkApp(_helper('ring_eq'), [
      ctx,
      ea,
      eb,
      NativeProver._rflTrue,
    ]);
    // The denotations must be the sides (instances unfold to ℝ's own: a
    // bounded check here, the kernel's in full on the final proof).
    final expected = mkApp(NativeProver._c('Eq', NativeProver._one), [
      NativeProver._c('Real'),
      a,
      b,
    ]);
    final stated = tc.infer(proof, inferOnly: true);
    final agrees = NativeProver._withinFuel(
      tc,
      _realDenotationFuel,
      () => tc.isDefEq(stated, expected),
    );
    return agrees == true ? proof : null;
  }

  /// The reduction budget of checking a ring proof's denotations against
  /// the goal's sides ([_realRingEq]): ℝ's instances unfold through
  /// Mathlib's hierarchy, past the heuristic budget of
  /// [NativeProver._defEqWithin].
  static const _realDenotationFuel = 4000000;

  /// Whether [a] and [b] are the same polynomial (Map equality compares
  /// identity, not entries). For [_realRingEq].
  static bool _samePolynomial(_RealPolynomial a, _RealPolynomial b) =>
      a.length == b.length && a.entries.every((e) => b[e.key] == e.value);

  // -----------------------------------------------------------------
  // Linear arithmetic

  /// A proof of [goal] by linear arithmetic over ℝ from [hyps], or null. A
  /// closer of [NativeProver._close]:
  /// - `a ≤ b` (`a ≥ b`) and `a < b` (`a > b`), by contradiction;
  /// - `a = b`, as `a ≤ b` and `b ≤ a`;
  /// - `False`, and any other goal (`exfalso`, as `linarith` does), from
  ///   contradictory hypotheses alone.
  ///
  /// [nonlinear]: whether a failing linear round is followed by the
  /// nonlinear one (products and squares; see [_refute]).
  Expr? _realLinarith(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps, {
    bool nonlinear = true,
  }) {
    if (!_realHelpersAvailable) return null;
    final outerHyps = _linarithHyps;
    final outerCache = _supremumFactsCache;
    final outerBases = _nonnegativeBaseCache;
    _linarithHyps = hyps;
    _supremumFactsCache = {};
    _nonnegativeBaseCache = {};
    try {
      return _realLinarithWith(tc, goal, hyps, nonlinear: nonlinear);
    } finally {
      _linarithHyps = outerHyps;
      _supremumFactsCache = outerCache;
      _nonnegativeBaseCache = outerBases;
    }
  }

  /// [_realLinarith], with [_linarithHyps] set.
  Expr? _realLinarithWith(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps, {
    required bool nonlinear,
  }) {
    final facts = [
      for (final (proof, type) in _facts(tc, hyps))
        ..._realFactsOf(tc, proof, type),
    ];
    final comparison = _realGoal(tc, goal);
    if (comparison == null) {
      if (facts.isEmpty) return null;
      final refuted = _refute(tc, facts, nonlinear: nonlinear);
      if (refuted == null) return null;
      final (gh, _) = appSpine(tc.whnfCore(goal));
      if (gh is Const && '${gh.name}' == 'False') return refuted;
      return mkApp(NativeProver._c('False.elim', [Level.zero]), [
        goal,
        refuted,
      ]);
    }
    final (rel, a, b) = comparison;
    if (rel == 'eq') {
      final le = _realComparisonProof(
        tc,
        'le',
        a,
        b,
        facts,
        nonlinear: nonlinear,
      );
      if (le == null) return null;
      final ge = _realComparisonProof(
        tc,
        'le',
        b,
        a,
        facts,
        nonlinear: nonlinear,
      );
      if (ge == null) return null;
      return mkApp(_helper('le_antisymm'), [a, b, le, ge]);
    }
    return _realComparisonProof(tc, rel, a, b, facts, nonlinear: nonlinear) ??
        _realAbsBound(tc, rel, a, b, facts, nonlinear: nonlinear);
  }

  /// A proof of `|t| < e` (`|t| ≤ e`) as `-e < t` and `t < e` (`abs_lt_intro`,
  /// `abs_le_intro`), each by linear arithmetic from [facts], or null when
  /// [a] is no `|t|`. The facts give no upper bound on `|t|` by themselves
  /// (only `±t ≤ |t|`): what `rw [abs_lt]; constructor <;> linarith` does
  /// in Lean. For [_realLinarith], after the bound by itself fails (since
  /// 0.25.0).
  Expr? _realAbsBound(
    TypeChecker tc,
    String rel,
    Expr a,
    Expr b,
    List<_RealFact> facts, {
    required bool nonlinear,
  }) {
    final (h, xs) = appSpine(a);
    if (h is! Const || '${h.name}' != 'abs' || xs.length != 4) return null;
    final helper = mkApp(
      _helper(rel == 'lt' ? 'abs_lt_intro' : 'abs_le_intro'),
      [xs[3], b],
    );
    // The two premises, as the helper states them (`-e < t`, `t < e`).
    final type = tc.whnfCore(tc.infer(helper, inferOnly: true));
    if (type is! Pi || type.body.hasLooseBVars) return null;
    final second = tc.whnfCore(type.body);
    if (second is! Pi) return null;
    final proofs = <Expr>[];
    for (final premise in [type.type, second.type]) {
      final c = _realGoal(tc, premise);
      if (c == null) return null;
      final proof = _realComparisonProof(
        tc,
        c.$1,
        c.$2,
        c.$3,
        facts,
        nonlinear: nonlinear,
      );
      if (proof == null) return null;
      proofs.add(proof);
    }
    return mkApp(helper, proofs);
  }

  /// [goal] as a comparison over ℝ (`le`, `lt` or `eq`, its sides; `≥`
  /// and `>` flipped), or null. For [_realLinarith], which proves `eq` as
  /// two `le`s.
  (String, Expr, Expr)? _realGoal(TypeChecker tc, Expr goal) {
    final (h, xs) = appSpine(tc.whnfCore(goal));
    if (h is! Const) return null;
    final n = '${h.name}';
    if (n == 'Eq' && xs.length == 3 && _isReal(xs[0])) {
      return ('eq', xs[1], xs[2]);
    }
    if (xs.length != 4 || !_isReal(xs[0])) return null;
    return switch (n) {
      'LE.le' => ('le', xs[2], xs[3]),
      'LT.lt' => ('lt', xs[2], xs[3]),
      'GE.ge' => ('le', xs[3], xs[2]),
      'GT.gt' => ('lt', xs[3], xs[2]),
      _ => null,
    };
  }

  /// A proof of the ℝ comparison [goal] `↑a ≤ ↑b` (or `<`; `≥`, `>` read
  /// flipped) between two casts of naturals, from `a ≤ b` over ℕ by
  /// [NativeProver._close] (one level down): `cast_le_of_le`,
  /// `cast_lt_of_lt` (`Nat.cast_le.mpr`). What `exact_mod_cast` does with
  /// a hypothesis `n ≥ N`. Null when [goal] has another shape or the ℕ
  /// comparison is not proved (since 0.46.0). For [NativeProver._close].
  Expr? _realCastComparison(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps,
    int depth,
  ) {
    if (!_realHelpersAvailable) return null;
    final comparison = _realGoal(tc, goal);
    if (comparison == null || comparison.$1 == 'eq') return null;
    final (rel, a, b) = comparison;
    Expr? natural(Expr e) {
      final (h, xs) = appSpine(e);
      return h is Const &&
              const {'Nat.cast', 'NatCast.natCast'}.contains('${h.name}') &&
              xs.length == 3
          ? xs[2]
          : null;
    }

    final x = natural(a), y = natural(b);
    if (x == null || y == null) return null;
    final nat = NativeProver._c('Nat');
    final natGoal = mkApp(
      NativeProver._c(rel == 'le' ? 'LE.le' : 'LT.lt', [Level.zero]),
      [nat, NativeProver._c(rel == 'le' ? 'instLENat' : 'instLTNat'), x, y],
    );
    final proof = _close(tc, natGoal, hyps, depth + 1);
    if (proof == null) return null;
    return mkApp(_helper(rel == 'le' ? 'cast_le_of_le' : 'cast_lt_of_lt'), [
      x,
      y,
      proof,
    ]);
  }

  /// A proof of `a ≤ b` ([rel] `le`) or `a < b` (`lt`) from [facts], by
  /// contradiction: the negation (`b < a`, or `b ≤ a`) a new local, its
  /// fact refuted with the others. For [_realLinarith].
  Expr? _realComparisonProof(
    TypeChecker tc,
    String rel,
    Expr a,
    Expr b,
    List<_RealFact> facts, {
    bool nonlinear = true,
  }) {
    final (intro, negationFact) = rel == 'le'
        ? ('le_of_not_lt\'', 'sub_pos_of_lt')
        : ('lt_of_not_le\'', 'sub_nonneg_of_le');
    // The negation's type, as the helper states it: the premise of its
    // premise (`(b < a → False) → a ≤ b`).
    final helperType = tc.whnfCore(
      tc.infer(mkApp(_helper(intro), [a, b]), inferOnly: true),
    );
    if (helperType is! Pi) return null;
    final premise = tc.whnfCore(helperType.type);
    if (premise is! Pi) return null;
    final negation = tc.mkLocal(KName.parse('_negation'), premise.type);
    final fact = _realFact(tc, negationFact, b, a, negation, rel == 'le');
    final refuted = _refute(tc, [...facts, fact], nonlinear: nonlinear);
    if (refuted == null) return null;
    return mkApp(_helper(intro), [
      a,
      b,
      tc.lamOver([negation], refuted),
    ]);
  }

  /// The facts `0 ≤ p` / `0 < p` a hypothesis [proof] of [type] gives (none
  /// when it is no comparison over ℝ): `a ≤ b` gives `0 ≤ b - a`, `a < b`
  /// gives `0 < b - a`, `a = b` both `0 ≤ b - a` and `0 ≤ a - b`, `¬ a < b`
  /// gives `0 ≤ a - b`, and `¬ a ≤ b` gives `0 < a - b`. For
  /// [_realLinarith], over each hypothesis and its `∧` components.
  List<_RealFact> _realFactsOf(TypeChecker tc, Expr proof, Expr type) {
    var (h, xs) = appSpine(tc.whnfCore(type));
    if (h is! Const) return const [];
    var n = '${h.name}';
    var negated = false;
    if (n == 'Not' && xs.length == 1) {
      (h, xs) = appSpine(tc.whnfCore(xs.single));
      if (h is! Const) return const [];
      n = '${h.name}';
      negated = true;
    }
    if (!negated && n == 'Eq' && xs.length == 3 && _isReal(xs[0])) {
      return [
        _realFact(
          tc,
          'sub_nonneg_of_eq',
          xs[1],
          xs[2],
          proof,
          false,
          equation: true,
        ),
        _realFact(
          tc,
          'sub_nonneg_of_eq\'',
          xs[1],
          xs[2],
          proof,
          false,
          equation: true,
        ),
      ];
    }
    if (xs.length != 4 || !_isReal(xs[0])) return const [];
    // The comparison as `a ≤ b` or `a < b` (`≥`, `>` flipped: the kernel
    // takes a proof of `a ≥ b` as one of `b ≤ a` by unfolding).
    final (strict, a, b) = switch (n) {
      'LE.le' => (false, xs[2], xs[3]),
      'LT.lt' => (true, xs[2], xs[3]),
      'GE.ge' => (false, xs[3], xs[2]),
      'GT.gt' => (true, xs[3], xs[2]),
      _ => (null, xs[2], xs[3]),
    };
    if (strict == null) return const [];
    if (!negated) {
      return [
        strict
            ? _realFact(tc, 'sub_pos_of_lt', a, b, proof, true)
            : _realFact(tc, 'sub_nonneg_of_le', a, b, proof, false),
      ];
    }
    // `¬ a < b` is `b ≤ a`; `¬ a ≤ b` is `b < a`.
    final flipped = mkApp(_helper(strict ? 'le_of_not_lt' : 'lt_of_not_le'), [
      a,
      b,
      proof,
    ]);
    return [
      strict
          ? _realFact(tc, 'sub_nonneg_of_le', b, a, flipped, false)
          : _realFact(tc, 'sub_pos_of_lt', b, a, flipped, true),
    ];
  }

  /// The fact the helper [helper] makes of [proof] (about `a` and `b`, its
  /// implicit arguments), its term read off the helper's conclusion. For
  /// [_realFactsOf] and the negated goal of [_realComparisonProof].
  _RealFact _realFact(
    TypeChecker tc,
    String helper,
    Expr a,
    Expr b,
    Expr proof,
    bool strict, {
    bool equation = false,
  }) {
    final fact = mkApp(_helper(helper), [a, b, proof]);
    return (
      proof: fact,
      term: _factTerm(tc, fact),
      strict: strict,
      equation: equation,
    );
  }

  /// The `p` of a proof [fact] of `0 ≤ p` or `0 < p`, read off its type
  /// (so each term is exactly what the helper's statement makes it). For
  /// building facts, products, and [_certify]'s running sum.
  static Expr _factTerm(TypeChecker tc, Expr fact) {
    final (_, xs) = appSpine(tc.whnfCore(tc.infer(fact, inferOnly: true)));
    return xs.last;
  }

  /// A proof of `False` from [facts], or null: a certificate over the
  /// facts alone, then with the nonlinear products and squares. For
  /// [_realLinarith] (contradictory hypotheses) and
  /// [_realComparisonProof] (with the negated goal).
  Expr? _refute(
    TypeChecker tc,
    List<_RealFact> facts, {
    bool nonlinear = true,
  }) {
    final atoms = <Expr>[];
    // The latest facts' atoms first (since 0.35.0): the negated goal's and
    // the steps just before it, which [_atomFacts] then reaches within
    // [_maxFactAtoms] (the product rule's `|p + q + r|`, after thirty
    // steps, was past it).
    for (final f in facts.reversed) {
      _realTerm(tc, f.term, atoms);
    }
    // The facts' own atoms, before [_atomFacts] adds those its facts
    // mention: the nonlinear round squares these.
    final factAtoms = [...atoms];
    // The facts alone first (since 0.35.0), as Lean's `linarith` reads
    // them: in a large context (the product rule's, a dozen `|·|` and
    // quotient atoms) the atoms' facts can grow the problem past
    // [_maxRealMonomials] when the hypotheses already suffice.
    final plain = _certify(tc, facts, [...atoms]);
    if (plain != null) return plain;
    final known = _atomFacts(tc, atoms, facts);
    final linear = _certify(tc, [...facts, ...known], atoms);
    if (linear != null || !nonlinear) return linear;
    // The products over the facts themselves (the atoms' facts would only
    // multiply their number past [_maxProductFacts]).
    final extended = _withProducts(tc, facts, factAtoms);
    if (extended.length == facts.length) return null;
    return _certify(tc, [...extended, ...known], atoms);
  }

  /// The proofs of what [_linarithHyps] give about `sSup S` (since 0.38.0),
  /// each checked by the kernel (a candidate that does not typecheck is
  /// left out):
  /// - `le_csSup hb hx : x ≤ sSup S`, for each `hx : x ∈ S` and each other
  ///   hypothesis `hb` mentioning `S` (one that is `BddAbove S`, up to the
  ///   definitions it unfolds to: the project's `BoundedAbove(S)`);
  /// - `csSup_le hne hub : sSup S ≤ b`, for each two hypotheses mentioning
  ///   `S`, `hne` nonemptiness and `hub` a bound, `b` a real argument of
  ///   `hub`'s statement (`UpperBound(S, b)`).
  ///
  /// With [infimum] (since 0.41.0), the same of `sInf S`, reversed:
  /// `csInf_le hb hx : sInf S ≤ x` (`hb` a lower bound's `BddBelow S`) and
  /// `le_csInf hne hlb : b ≤ sInf S` (`hlb` a lower bound `b`).
  ///
  /// For [_atomFacts]: what `strategy automatic` knows of the supremum and
  /// the infimum.
  List<Expr> _supremumFacts(TypeChecker tc, Expr s, {bool infimum = false}) =>
      _supremumFactsCache[(s, infimum)] ??= _supremumFactsOf(
        tc,
        s,
        infimum: infimum,
      );

  /// The most candidates [_supremumFactsOf] checks for one set: each is a
  /// kernel check through `BddAbove`/`upperBounds` (since 0.38.0).
  static const _maxSupremumCandidates = 16;

  /// The reduction budget of each candidate's check in [_supremumFactsOf],
  /// apart from the `linarith`'s own: a failing one (a hypothesis of
  /// another shape) must not starve the certificate after it.
  static const _supremumCandidateFuel = 200000;

  /// [_supremumFacts], computed.
  List<Expr> _supremumFactsOf(TypeChecker tc, Expr s, {required bool infimum}) {
    final memberships = <(FVar, Expr)>[];
    final others = <(FVar, Expr)>[];
    final (element, bound) = infimum
        ? ('csInf_le', 'le_csInf')
        : ('le_csSup', 'csSup_le');
    for (final h in _linarithHyps) {
      final Expr type;
      try {
        type = tc.whnfCore(tc.localOf(h).type);
      } on KernelError {
        continue;
      }
      final (head, args) = appSpine(type);
      if (head is Const &&
          '${head.name}' == 'Membership.mem' &&
          args.length == 5 &&
          args[3] == s) {
        memberships.add((h, args[4]));
        continue;
      }
      // About `S` itself, not only through `Sup(S)` or `Inf(S)` (`h:
      // Sup(S) < 3` bounds nothing, for either).
      final all = _countTerm(type, s);
      final insideSup = _countTerm(type, s, under: _boundOperators);
      if (all > insideSup) others.add((h, type));
    }
    // A candidate, if the kernel accepts it (the hypothesis is of the
    // premise's type, through definitions), within a budget of its own.
    var candidates = 0;
    Expr? checked(Expr proof) {
      if (candidates++ >= _maxSupremumCandidates) return null;
      final ok = NativeProver._withinFuel(tc, _supremumCandidateFuel, () {
        try {
          tc.infer(proof);
          return true;
        } on KernelError {
          return null;
        } on StackOverflowError {
          return null;
        }
      });
      return ok == true ? proof : null;
    }

    final out = <Expr>[];
    for (final (hb, _) in others) {
      for (final (hx, x) in memberships) {
        final p = checked(mkApp(_helper(element), [s, x, hb, hx]));
        if (p != null) out.add(p);
      }
    }
    for (final (hne, _) in others) {
      for (final (hub, type) in others) {
        if (hub == hne) continue;
        for (final b in _boundCandidates(type, s, lower: infimum)) {
          final p = checked(mkApp(_helper(bound), [s, b, hne, hub]));
          if (p != null) out.add(p);
        }
      }
    }
    return out;
  }

  /// The `b`s a bound [type] may be about: the real arguments of a
  /// definition's application (`UpperBound(S, b)`), or the side of the
  /// comparison an inline bound concludes (`∀ x, x ∈ S → x ≤ b`; with
  /// [lower], `b ≤ x`). For [_supremumFactsOf]'s `csSup_le` (`le_csInf`).
  static List<Expr> _boundCandidates(Expr type, Expr s, {bool lower = false}) {
    var t = type;
    while (t is Pi) {
      t = t.body;
    }
    if (!identical(t, type)) {
      final (le, args) = appSpine(t);
      final side = lower ? 2 : 3;
      if (le is Const &&
          '${le.name}' == 'LE.le' &&
          args.length == 4 &&
          !args[side].hasLooseBVars) {
        return [args[side]];
      }
      return const [];
    }
    return [
      for (final b in appSpine(type).$2)
        if (b != s && !b.hasLooseBVars) b,
    ];
  }

  /// The supremum and the infimum: a hypothesis that mentions a set only
  /// through either (`Sup(S) < 3`) is no bound on the set itself. For
  /// [_supremumFactsOf], both kinds (since 0.41.0).
  static const _boundOperators = {'SupSet.sSup', 'InfSet.sInf'};

  /// How many times [term] occurs in [e] (structurally); with [under], only
  /// those inside an application of one of those constants (`sSup T`). For
  /// [_supremumFactsOf], which looks at the hypotheses about the set itself.
  static int _countTerm(Expr e, Expr term, {Set<String>? under}) {
    int go(Expr x, bool inside) {
      if (x == term) return under == null || inside ? 1 : 0;
      final (h, _) = appSpine(x);
      final now =
          inside || (h is Const && (under?.contains('${h.name}') ?? false));
      return switch (x) {
        App(:final fn, :final arg) => go(fn, now) + go(arg, now),
        Lam(:final type, :final body) ||
        Pi(:final type, :final body) => go(type, now) + go(body, now),
        Let(:final type, :final value, :final body) =>
          go(type, now) + go(value, now) + go(body, now),
        Proj(:final of) => go(of, now),
        _ => 0,
      };
    }

    return go(e, false);
  }

  /// The most atoms [_atomFacts] looks at: it reads the atoms its facts
  /// mention too (`x` of `x / 2`), so the list grows while it runs. Past
  /// it, only the quotients of [_isConstantQuotient].
  static const _maxFactAtoms = 24;

  /// Whether [atom] is `x / c` over ℝ with `c` a positive constant (a
  /// numeral, or a sum and product of numerals): its fact needs no proof
  /// search. For [_atomFacts], which looks at these past [_maxFactAtoms].
  bool _isConstantQuotient(TypeChecker tc, Expr atom, List<Expr> atoms) {
    final (h, xs) = appSpine(atom);
    if (h is! Const || '${h.name}' != 'HDiv.hDiv') return false;
    if (xs.length != 6 || !_isReal(xs[0])) return false;
    // Read into a copy: a denominator that is no constant (`|g a| + 1`)
    // must not register its atoms past the limit.
    final d = _realPolynomial(_realTerm(tc, xs[5], [...atoms]));
    if (d == null || !d.keys.every((m) => m.isEmpty)) return false;
    return d['']?.isPositive ?? false;
  }

  /// What `linarith` knows of [atoms] it cannot see into (growing [atoms]
  /// with the atoms these facts mention):
  /// - a cast `(↑n : ℝ)` is nonnegative (`cast_nonneg`);
  /// - `|t|` is nonnegative and bounds `t` and `-t` (`abs_nonneg'`,
  ///   `le_abs_self'`, `neg_abs_le'`);
  /// - `d · (x / d) = x` when `d` is positive (`mul_div_cancel_of_pos`, `0
  ///   < d` by linear arithmetic): a constant `d` by itself (`x / 2` is
  ///   then `½·x` to the certificate), any other from [problem]'s facts
  ///   (`|m| + 1 > 0`, since 0.27.0).
  ///
  /// For [_refute], in both its rounds.
  List<_RealFact> _atomFacts(
    TypeChecker tc,
    List<Expr> atoms,
    List<_RealFact> problem,
  ) {
    final facts = <_RealFact>[];
    void add(Expr proof) {
      final type = tc.infer(proof, inferOnly: true);
      for (final f in _realFactsOf(tc, proof, type)) {
        facts.add(f);
        _realTerm(tc, f.term, atoms);
      }
    }

    // Each atom as visited: a fact read later may replace an atom already
    // passed by its `max` form ([_realTerm]), revisited after the loop.
    final visited = <int, Expr>{};
    for (var i = 0; i < atoms.length; i++) {
      final atom = atoms[i];
      visited[i] = atom;
      final (h, xs) = appSpine(atom);
      if (h is! Const) continue;
      // Past [_maxFactAtoms], only a quotient by a constant (`ε / 3`): one
      // fact, its denominator positive by itself (since 0.35.0). In the
      // product rule's context `ε / 3` came 26th, after the quotients and
      // `|·|`s of an equation before it, and the bound `|p + q + r| < ε`
      // from three `< ε / 3` then failed for want of `3 · (ε / 3) = ε`.
      // Nor `sSup S` (since 0.38.0) and `sInf S` (since 0.41.0): their facts
      // are what Lean's portfolio gives too, wherever the atom comes.
      if (i >= _maxFactAtoms &&
          !_isConstantQuotient(tc, atom, atoms) &&
          '${h.name}' != 'SupSet.sSup' &&
          '${h.name}' != 'InfSet.sInf') {
        continue;
      }
      switch ('${h.name}') {
        case 'Nat.cast' || 'NatCast.natCast' when xs.length == 3:
          add(App(_helper('cast_nonneg'), xs[2]));
        case 'abs' when xs.length == 4 && _isReal(xs[0]):
          final t = xs[3];
          add(App(_helper('abs_nonneg\''), t));
          add(App(_helper('le_abs_self\''), t));
          add(App(_helper('neg_abs_le\''), t));
          // `|p · q| = |p| · |q|` (since 0.27.0); the triangle inequality
          // `|p + q| ≤ |p| + |q|` (since 0.35.0: `linarith` then bounds a
          // sum of terms each bounded, with no `abs_add_le` cited; the
          // `|p|`, `|q|` atoms get these facts in turn, so `|p + q + r|`
          // splits all the way). Not `|p − q|`: `|x − a|` is in every ε-δ
          // context, and `|x|`, `|a|` would only crowd the problem.
          final (op, operands) = appSpine(t);
          if (op is Const && operands.length == 6 && _isReal(operands[0])) {
            final helper = switch ('${op.name}') {
              'HMul.hMul' => 'abs_mul',
              'HAdd.hAdd' => 'abs_add_le',
              _ => null,
            };
            if (helper != null) {
              add(mkApp(_helper(helper), [operands[4], operands[5]]));
            }
          }
        // `sInf S` (since 0.41.0): `csInf_le`, `le_csInf`.
        case 'InfSet.sInf' when xs.length == 3 && _isReal(xs[0]):
          for (final f in _supremumFacts(tc, xs[2], infimum: true)) {
            add(f);
          }
        // `√a` (since 0.41.0): nonnegative, and `√a · √a = a` when `0 ≤ a`
        // by linear arithmetic: a constant by itself (a negative one
        // never), else from the hypotheses alone, not the negated goal, as
        // the generated Lean's `linarith` sees them.
        case 'Real.sqrt' when xs.length == 1:
          final a = xs.single;
          add(App(_helper('sqrt_nonneg\''), a));
          final aPolynomial = _realPolynomial(_realTerm(tc, a, [...atoms]));
          final constant =
              aPolynomial != null && aPolynomial.keys.every((m) => m.isEmpty);
          if (constant && (aPolynomial['']?.isNegative ?? false)) continue;
          if (!constant && _denominatorProofs > 0) continue;
          final hypotheses = constant
              ? const <_RealFact>[]
              : [
                  for (final (proof, type) in _facts(tc, _linarithHyps))
                    ..._realFactsOf(tc, proof, type),
                ];
          _denominatorProofs++;
          final Expr? nonnegative;
          try {
            nonnegative = _realComparisonProof(
              tc,
              'le',
              _realZero,
              a,
              hypotheses,
              nonlinear: false,
            );
          } finally {
            _denominatorProofs--;
          }
          if (nonnegative != null) {
            add(mkApp(_helper('mul_self_sqrt\''), [a, nonnegative]));
          }
        // `x ^ n` that stays an atom (since 0.42.0: `n` no numeral, or one
        // past [_maxRealExponent]; a smaller one is the ring's): nonnegative
        // when `0 ≤ x` by linear arithmetic over the hypotheses
        // (`pow_nonneg`), as the geometric series' `rⁿ ≥ 0`. Each base once
        // per `linarith` ([_nonnegativeBaseCache]).
        case 'HPow.hPow'
            when xs.length == 6 &&
                _isReal(xs[0]) &&
                _isNat(xs[1]) &&
                ((NativeProver._literalOf(xs[5]) ??
                        BigInt.from(_maxRealExponent + 1)) >
                    BigInt.from(_maxRealExponent)):
          final base = xs[4];
          if (_denominatorProofs > 0) continue;
          if (!_nonnegativeBaseCache.containsKey(base)) {
            final hypotheses = [
              for (final (proof, type) in _facts(tc, _linarithHyps))
                ..._realFactsOf(tc, proof, type),
            ];
            _denominatorProofs++;
            try {
              _nonnegativeBaseCache[base] = _realComparisonProof(
                tc,
                'le',
                _realZero,
                base,
                hypotheses,
                nonlinear: false,
              );
            } finally {
              _denominatorProofs--;
            }
          }
          if (_nonnegativeBaseCache[base] case final nonnegative?) {
            add(mkApp(_helper('pow_nonneg'), [base, nonnegative, xs[5]]));
          }
        // `sSup S` (since 0.38.0): what the hypotheses about `S` give, as
        // `le_csSup` and `csSup_le` state it ([_supremumFacts]).
        case 'SupSet.sSup' when xs.length == 3 && _isReal(xs[0]):
          for (final f in _supremumFacts(tc, xs[2])) {
            add(f);
          }
        // `min(a, b)` is at most both (since 0.27.0).
        case 'Min.min' when xs.length == 4 && _isReal(xs[0]):
          add(mkApp(_helper('min_le_left'), [xs[2], xs[3]]));
          add(mkApp(_helper('min_le_right'), [xs[2], xs[3]]));
        // A sum over `range 0` is 0, over `range (m + 1)` the one over
        // `range m` and the last term (since 0.46.0).
        case 'Finset.sum' when xs.length == 5 && _isReal(xs[1]):
          for (final proof in _sumFacts([atom])) {
            add(proof);
          }
        // `max(a, b)` is at least both (since 0.45.0: a bound by the larger
        // of two, `|u(n)| ≤ max(maxAbs(u, N), |u(N)| + 1)`).
        case 'Max.max' when xs.length == 4 && _isReal(xs[0]):
          add(mkApp(_helper('atReal.le_max_left'), [xs[2], xs[3]]));
          add(mkApp(_helper('atReal.le_max_right'), [xs[2], xs[3]]));
        case 'HDiv.hDiv' when xs.length == 6 && _isReal(xs[0]):
          final (x, d) = (xs[4], xs[5]);
          final dPolynomial = _realPolynomial(_realTerm(tc, d, atoms));
          // Past [_maxRealMonomials]: too large to prove positive.
          if (dPolynomial == null) continue;
          final isConstant = dPolynomial.keys.every((m) => m.isEmpty);
          // A constant denominator must be positive by itself; any other
          // (`|m| + 1`, since 0.27.0) from the problem's facts, linearly
          // (they may include the goal's negation: the fact is used only
          // in the refutation, where that negation is in scope).
          if (isConstant && !(dPolynomial['']?.isPositive ?? false)) continue;
          // Not inside another denominator's proof ([_denominatorProofs]).
          if (!isConstant && _denominatorProofs > 0) continue;
          _denominatorProofs++;
          final Expr? positive;
          try {
            positive = _realComparisonProof(
              tc,
              'lt',
              _realZero,
              d,
              isConstant ? const [] : problem,
              nonlinear: false,
            );
          } finally {
            _denominatorProofs--;
          }
          if (positive == null) continue;
          add(mkApp(_helper('mul_div_cancel_of_pos'), [x, d, positive]));
      }
    }
    // The atoms replaced by a `max` or `min` after the loop passed them:
    // their facts now (a replacement only ever brings one of these).
    for (final MapEntry(key: i, value: before) in visited.entries) {
      final atom = atoms[i];
      if (identical(atom, before) || !_factBearing(atom)) continue;
      final (h, xs) = appSpine(atom);
      final (left, right) = '${(h as Const).name}' == 'Max.max'
          ? ('atReal.le_max_left', 'atReal.le_max_right')
          : ('min_le_left', 'min_le_right');
      add(mkApp(_helper(left), [xs[2], xs[3]]));
      add(mkApp(_helper(right), [xs[2], xs[3]]));
    }
    return facts;
  }

  /// [_maxProductFacts] of [inequalities] for the nonlinear round: the last
  /// (the negated goal), then those sharing the most atoms with it, those
  /// bringing fewer other atoms first among equals (since 0.35.0), then the
  /// latest (since 0.29.0; the latest only before). A
  /// product the goal needs is of facts about its own atoms (`|c| + 1 > 0`
  /// times `|Q| < ε / (|c| + 1)` for `(|c| + 1) · |Q| < …`), wherever the
  /// steps put them. Kept in their order. For [_withProducts].
  List<_RealFact> _relevantInequalities(
    TypeChecker tc,
    List<_RealFact> inequalities,
  ) {
    final atoms = <Expr>[];
    Set<int> atomsOf(_RealTerm t) => switch (t) {
      _RealAtom(:final index) => {index},
      _RealBinary(:final left, :final right) => {
        ...atomsOf(left),
        ...atomsOf(right),
      },
      _RealNegation(:final operand) => atomsOf(operand),
      _RealPower(:final base) => atomsOf(base),
      _ => const {},
    };
    final of = [
      for (final f in inequalities) atomsOf(_realTerm(tc, f.term, atoms)),
    ];
    final goal = of.last;
    // The atoms shared with the goal, then (since 0.35.0) the fewer brought
    // that are not: `|d| + 1 > 0` (one atom, the goal's) before `|x − a| <
    // δ` (one shared, one not) for `(|d| + 1)·|x − a| < (|d| + 1)·(ε / (|d|
    // + 1))`. Only a tie-break: a fact sharing more atoms is still first.
    int shared(int i) => of[i].intersection(goal).length;
    int brought(int i) => of[i].length - shared(i);

    final ranked = [for (var i = 0; i < inequalities.length - 1; i++) i]
      ..sort((i, j) {
        final byShared = shared(j).compareTo(shared(i));
        if (byShared != 0) return byShared;
        final byBrought = brought(i).compareTo(brought(j));
        return byBrought != 0 ? byBrought : j.compareTo(i);
      });
    final chosen = {
      ...ranked.take(_maxProductFacts - 1),
      inequalities.length - 1,
    };
    return [
      for (var i = 0; i < inequalities.length; i++)
        if (chosen.contains(i)) inequalities[i],
    ];
  }

  /// [facts] with `nlinarith`'s extra facts: the products of every two of
  /// them (`mul_nonneg`, `mul_pos`; a strict factor weakened by `le_of_lt`
  /// beside a non-strict one), and the squares of [atoms] (the facts' own,
  /// not those [_atomFacts] added: they would push a problem past the limit
  /// below) and, up to [_maxPairedAtoms] of them, of their pairwise sums and
  /// differences (`sq_nonneg`). Past [_maxProductFacts] facts, only their
  /// inequalities multiply; past it again, the [_relevantInequalities].
  /// For [_refute]'s second round.
  List<_RealFact> _withProducts(
    TypeChecker tc,
    List<_RealFact> facts,
    List<Expr> atoms,
  ) {
    final extended = [...facts];
    // All the facts when they fit; past [_maxProductFacts], the
    // inequalities (an equation's halves left out), past it again the most
    // relevant of them ([_relevantInequalities]).
    final inequalities = facts.where((f) => !f.equation).toList();
    final multiplied = facts.length <= _maxProductFacts
        ? facts
        : inequalities.length <= _maxProductFacts
        ? inequalities
        : _relevantInequalities(tc, inequalities);
    if (multiplied.isNotEmpty) {
      final facts = multiplied;
      Expr weakened(_RealFact f) {
        if (!f.strict) return f.proof;
        final (_, xs) = appSpine(
          tc.whnfCore(tc.infer(f.proof, inferOnly: true)),
        );
        return mkApp(_helper('le_of_lt'), [xs[2], xs[3], f.proof]);
      }

      for (var i = 0; i < facts.length; i++) {
        for (var j = i; j < facts.length; j++) {
          final x = facts[i], y = facts[j];
          final strict = x.strict && y.strict;
          final product = strict
              ? mkApp(_helper('mul_pos'), [x.term, y.term, x.proof, y.proof])
              : mkApp(_helper('mul_nonneg'), [
                  x.term,
                  y.term,
                  weakened(x),
                  weakened(y),
                ]);
          extended.add((
            proof: product,
            term: _factTerm(tc, product),
            strict: strict,
            equation: false,
          ));
        }
      }
    }
    // The pairs only for a few atoms: their number grows with its square.
    final pairs = atoms.length <= _maxPairedAtoms;
    final squared = <Expr>[
      ...atoms,
      for (var i = 0; pairs && i < atoms.length; i++)
        for (var j = i + 1; j < atoms.length; j++) ...[
          _realArith('HSub.hSub', 'Real.instSub', atoms[i], atoms[j]),
          _realArith('HAdd.hAdd', 'Real.instAdd', atoms[i], atoms[j]),
        ],
    ];
    for (final x in squared) {
      final square = App(_helper('sq_nonneg'), x);
      extended.add((
        proof: square,
        term: _factTerm(tc, square),
        strict: false,
        equation: false,
      ));
    }
    return extended;
  }

  /// `a op b` over ℝ, as Lean elaborates it (`@HSub.hSub ℝ ℝ ℝ (@instHSub
  /// ℝ Real.instSub) a b`), for [_withProducts]' squares.
  static Expr _realArith(String op, String instance, Expr a, Expr b) {
    final real = NativeProver._c('Real');
    return mkApp(NativeProver._c(op, [Level.zero, Level.zero, Level.zero]), [
      real,
      real,
      real,
      mkApp(NativeProver._c('inst${op.split('.').first}', [Level.zero]), [
        real,
        NativeProver._c(instance),
      ]),
      a,
      b,
    ]);
  }

  /// A proof of `False` from a certificate over [facts] (see the section
  /// comment), or null when the simplex finds none or the proof fails its
  /// ring identity. [atoms] is shared with the caller's readings.
  Expr? _certify(TypeChecker tc, List<_RealFact> given, List<Expr> atoms) {
    // A fact too large to read as a polynomial ([_maxRealMonomials]) is
    // left out (since 0.35.0), not the whole certificate: the product
    // rule's `q`, an equation of products of quotients, sits in the context
    // of a `linarith` its other facts suffice for. With fewer facts the
    // certificate is still a proof; without the goal's own, none is found.
    final facts = <_RealFact>[];
    final polynomials = <_RealPolynomial>[];
    for (final f in given) {
      final p = _realPolynomial(_realTerm(tc, f.term, atoms));
      if (p == null) continue;
      facts.add(f);
      polynomials.add(p);
    }
    final coefficients = _certificate(polynomials, [
      for (final f in facts) f.strict,
    ]);
    if (coefficients == null) return null;
    final (found, constant) = coefficients;
    final scaled = _withoutCancellingEquations(facts, found);
    // The positive sum: strict terms first, so it is strict from the start.
    final terms = <({Expr proof, bool strict})>[
      for (var i = 0; i < facts.length; i++)
        if (scaled[i] > BigInt.zero && facts[i].strict)
          (
            proof: mkApp(_helper('pos_scale'), [
              NatLit(scaled[i] - BigInt.one),
              facts[i].term,
              facts[i].proof,
            ]),
            strict: true,
          ),
      if (constant > BigInt.zero)
        (
          proof: App(_helper('succ_pos'), NatLit(constant - BigInt.one)),
          strict: true,
        ),
      for (var i = 0; i < facts.length; i++)
        if (scaled[i] > BigInt.zero && !facts[i].strict)
          (
            proof: mkApp(_helper('nonneg_scale'), [
              NatLit(scaled[i]),
              facts[i].term,
              facts[i].proof,
            ]),
            strict: false,
          ),
    ];
    if (terms.isEmpty || !terms.first.strict) return null;
    var sum = terms.first.proof;
    for (final t in terms.skip(1)) {
      final p = _factTerm(tc, sum), q = _factTerm(tc, t.proof);
      sum = mkApp(_helper(t.strict ? 'add_pos' : 'pos_add_nonneg'), [
        p,
        q,
        sum,
        t.proof,
      ]);
    }
    final total = _factTerm(tc, sum);
    final zero = tc.whnfCore(tc.infer(sum, inferOnly: true));
    final isZero = _realRingEq(tc, total, appSpine(zero).$2[2]);
    if (isZero == null) return null;
    return mkApp(_helper('false_of_pos_eq_zero'), [total, sum, isZero]);
  }

  /// [scaled] with each equation's two facts (`0 ≤ b − a`, `0 ≤ a − b`,
  /// adjacent, as [_realFactsOf] makes them) reduced by their common
  /// coefficient: `n·(b − a) + n·(a − b)` is zero, so the certificate stays
  /// one. The simplex may return such a vertex (since 0.35.0: the product
  /// rule's `q`, an equation of products of quotients the bound does not
  /// need, then entered the sum, and the ring identity over its expansion
  /// failed — or not, depending on the hypotheses' order). For [_certify].
  static List<BigInt> _withoutCancellingEquations(
    List<_RealFact> facts,
    List<BigInt> scaled,
  ) {
    final result = [...scaled];
    for (var i = 0; i + 1 < facts.length; i++) {
      if (!facts[i].equation || !facts[i + 1].equation) continue;
      final (hx, x) = appSpine(facts[i].proof);
      final (hy, y) = appSpine(facts[i + 1].proof);
      // The same equation: the same sides and proof, under the two helpers
      // (one each: two of the same half would not cancel).
      if (hx is! Const || hy is! Const) continue;
      if ('${hx.name}' != '$_realHelpers.sub_nonneg_of_eq' ||
          '${hy.name}' != '$_realHelpers.sub_nonneg_of_eq\'') {
        continue;
      }
      if (x.length != 3 || y.length != 3) continue;
      if (x[0] != y[0] || x[1] != y[1] || x[2] != y[2]) continue;
      final common = result[i] < result[i + 1] ? result[i] : result[i + 1];
      result[i] -= common;
      result[i + 1] -= common;
      i++;
    }
    return result;
  }

  /// A Farkas certificate for the facts `0 ≤ pᵢ` / `0 < pᵢ` ([polynomials],
  /// [strict]): natural coefficients `nᵢ` and a constant `n₀`, with `∑ nᵢ
  /// pᵢ + n₀ = 0` as polynomials and some strict `nᵢ` or `n₀` positive; or
  /// null when the simplex finds none.
  ///
  /// The rational problem, for `λᵢ ≥ 0` and `c ≥ 0`: each nonconstant
  /// monomial's coefficients sum to zero, the constants' with `c` too, and
  /// `c + ∑ λᵢ` over the strict facts is 1 (the scale; positive, so the sum
  /// is strict). The coefficients are then cleared of their denominators.
  static (List<BigInt>, BigInt)? _certificate(
    List<_RealPolynomial> polynomials,
    List<bool> strict,
  ) {
    final k = polynomials.length;
    final monomials = {
      for (final p in polynomials)
        for (final m in p.keys)
          if (m.isNotEmpty) m,
    };
    // Variables λ₀ … λₖ₋₁, then c; each row ends with its right side.
    final rows = <List<Rational>>[
      for (final m in monomials)
        [
          for (final p in polynomials) p[m] ?? Rational.zero,
          Rational.zero,
          Rational.zero,
        ],
      [
        for (final p in polynomials) p[''] ?? Rational.zero,
        Rational.one,
        Rational.zero,
      ],
      [
        for (var i = 0; i < k; i++) strict[i] ? Rational.one : Rational.zero,
        Rational.one,
        Rational.one,
      ],
    ];
    final solution = nonnegativeSolution(rows);
    if (solution == null) return null;
    final denominators = solution.fold<BigInt>(
      BigInt.one,
      (l, x) => l * x.denominator ~/ l.gcd(x.denominator),
    );
    BigInt clear(Rational x) => x.numerator * (denominators ~/ x.denominator);
    return (
      [for (var i = 0; i < k; i++) clear(solution[i])],
      clear(solution[k]),
    );
  }
}
