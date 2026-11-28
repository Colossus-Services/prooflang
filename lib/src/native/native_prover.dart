// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_type_checker.dart';

/// Proves kernel statements without Lean, by producing proof *terms* —
/// which ProofLang's kernel then checks like any other: this prover is not
/// trusted, only fallible. Null when it finds no proof.
///
/// Closers, cheapest first, on a goal under its hypotheses:
/// - an assumption whose type is the goal;
/// - `rfl`: `a = b` when the kernel finds a and b definitionally equal
///   (by computation: `n + 0 = n`, `2 ^ 10 = 1024`);
/// - `Nat.le.refl` for `a ≤ a`;
/// - `decide`, for closed decidable goals (`¬ (3 ∣ …)`, `7 < 2 ^ 3`): the
///   `Decidable` instance is built structurally and evaluated by the
///   kernel;
/// - `∧` by both sides.
///
/// [induction] adds structural induction on the last natural number
/// variable (`Nat.rec`), closing the step also by congruence: `succ x =
/// succ y` from the hypothesis `x = y`.
final class NativeProver {
  final KernelEnv env;

  /// The project's own definitions (compiled natively), which linear
  /// arithmetic may unfold; library definitions are kept as atoms.
  final Set<KName> projectDefinitions;

  NativeProver(this.env, {Set<KName>? projectDefinitions})
    : projectDefinitions = projectDefinitions ?? {};

  static Expr _c(String n, [List<Level> ls = const []]) =>
      Const(KName.parse(n), ls);
  static final _one = [Level.zero.succ()];
  static final _natName = KName.parse('Nat');

  /// A proof of [statement] (closed), or null.
  ///
  /// [cite]: a theorem already in [env] stating exactly this (direct
  /// resolution): the proof applies it to the binders.
  Expr? prove(Expr statement, {KName? cite, bool induction = false}) {
    final tc = TypeChecker(env, fuel: 20000000);
    final fvars = <FVar>[];
    var goal = statement;
    while (true) {
      final w = tc.whnfCore(goal);
      if (w is! Pi) break;
      final v = tc.mkLocal(w.name, w.type);
      fvars.add(v);
      goal = instantiate1(w.body, v);
    }
    final Expr? proof;
    if (cite != null) {
      proof = mkApp(Const(cite, const []), fvars);
    } else {
      proof =
          _attempt(() => _close(tc, goal, fvars)) ??
          (induction ? _attempt(() => _induction(tc, goal, fvars)) : null);
    }
    return proof == null ? null : tc.lamOver(fvars, proof);
  }

  /// [strategy]'s result, or null when it fails with a [KernelError] (fuel
  /// exhaustion, an unknown constant) or overflows the stack: a failed
  /// attempt falls through to the next strategy instead of abandoning the
  /// obligation, or crashing the build. Used around each strategy in
  /// [prove] and each induction variable in [_induction].
  ///
  /// The stack overflow is real: the kernel evaluates by recursion, and a
  /// symbolic `2^(k + 3000)` unfolds once per unit of the exponent.
  static Expr? _attempt(Expr? Function() strategy) {
    try {
      return strategy();
    } on KernelError {
      return null;
    } on StackOverflowError {
      return null;
    }
  }

  /// The facts [hyps] provide: each hypothesis, and the components of a
  /// conjunction (`h.1 : p`, `h.2 : q` from `h : p ∧ q`), recursively.
  List<(Expr, Expr)> _facts(TypeChecker tc, List<FVar> hyps) {
    final out = <(Expr, Expr)>[];
    void add(Expr proof, Expr type) {
      out.add((proof, type));
      final (head, args) = appSpine(tc.whnfCore(type));
      if (head is Const && '${head.name}' == 'And' && args.length == 2) {
        final and = KName.parse('And');
        add(Proj(and, 0, proof), args[0]);
        add(Proj(and, 1, proof), args[1]);
      }
    }

    for (final h in hyps) {
      add(h, tc.localOf(h).type);
    }
    return out;
  }

  Expr? _close(TypeChecker tc, Expr goal, List<FVar> hyps, [int depth = 0]) {
    if (depth > 4) return null;
    // An assumption (or part of one).
    for (final (proof, type) in _facts(tc, hyps).reversed) {
      if (tc.isDefEq(type, goal)) return proof;
    }
    final (head, args) = appSpine(tc.whnfCore(goal));
    if (head is Const) {
      final n = '${head.name}';
      if (n == 'Eq' && args.length == 3 && tc.isDefEq(args[1], args[2])) {
        return mkApp(Const(KName.parse('Eq.refl'), head.levels), [
          args[0],
          args[1],
        ]);
      }
      if (n == 'LE.le' && args.length == 4 && _isNat(args[0])) {
        if (tc.isDefEq(args[2], args[3])) {
          return App(_c('Nat.le.refl'), args[2]);
        }
      }
      if (n == 'True') return _c('True.intro');
      if (n == 'And' && args.length == 2) {
        final l = _close(tc, args[0], hyps, depth + 1);
        final r = l == null ? null : _close(tc, args[1], hyps, depth + 1);
        if (l != null && r != null) {
          return mkApp(_c('And.intro'), [args[0], args[1], l, r]);
        }
      }
      if (n == 'Or' && args.length == 2) {
        final l = _close(tc, args[0], hyps, depth + 1);
        if (l != null) return mkApp(_c('Or.inl'), [args[0], args[1], l]);
        final r = _close(tc, args[1], hyps, depth + 1);
        if (r != null) return mkApp(_c('Or.inr'), [args[0], args[1], r]);
      }
      // `∃ n, P n` over ℕ: a small witness that closes `P w`.
      if (n == 'Exists' &&
          args.length == 2 &&
          _isNat(args[0]) &&
          args[1] is Lam) {
        final p = args[1] as Lam;
        for (var w = 0; w <= 16; w++) {
          final witness = mkApp(_c('OfNat.ofNat', [Level.zero]), [
            _c('Nat'),
            NatLit(BigInt.from(w)),
            App(_c('instOfNatNat'), NatLit(BigInt.from(w))),
          ]);
          final body = instantiate1(p.body, witness);
          final proof = _close(tc, body, hyps, depth + 1);
          if (proof != null) {
            return mkApp(Const(KName.parse('Exists.intro'), _one), [
              args[0],
              p,
              witness,
              proof,
            ]);
          }
        }
      }
    }
    final lin = _linear(tc, goal);
    if (lin != null) return lin;
    final ring = _ring(tc, goal);
    if (ring != null) return ring;
    if (hyps.isNotEmpty) {
      final combined = _fromHypotheses(tc, goal, hyps);
      if (combined != null) return combined;
    }
    if (!goal.hasFVar) {
      final d = _decide(tc, goal);
      if (d != null) return d;
    }
    return null;
  }

  // ===================================================================
  // Linear arithmetic over ℕ, by reflection (`Nat.Internal.Linear`, the
  // engine of Lean's `simp_arith`): the goal is reified into a linear
  // `ExprCnstr` over atoms (anything non-linear: variables, applications,
  // products), whose normal form the kernel evaluates. Sound by Init's
  // theorem `ExprCnstr.eq_true_of_isValid`.

  static const _lin = 'Nat.Internal.Linear';

  /// `a + b`, `a * b` and the numeral `n` over ℕ, as Lean elaborates them
  /// (the terms the reifiers recognise, and the kernel compares goals to).
  static Expr _add(Expr a, Expr b) =>
      mkApp(_c('HAdd.hAdd', [Level.zero, Level.zero, Level.zero]), [
        _c('Nat'),
        _c('Nat'),
        _c('Nat'),
        mkApp(_c('instHAdd', [Level.zero]), [_c('Nat'), _c('instAddNat')]),
        a,
        b,
      ]);
  static Expr _mul(Expr a, Expr b) =>
      mkApp(_c('HMul.hMul', [Level.zero, Level.zero, Level.zero]), [
        _c('Nat'),
        _c('Nat'),
        _c('Nat'),
        mkApp(_c('instHMul', [Level.zero]), [_c('Nat'), _c('instMulNat')]),
        a,
        b,
      ]);
  static Expr _numeral(int n) => mkApp(_c('OfNat.ofNat', [Level.zero]), [
    _c('Nat'),
    NatLit(BigInt.from(n)),
    App(_c('instOfNatNat'), NatLit(BigInt.from(n))),
  ]);

  /// [goal] as a comparison over ℕ: `(isEq, lhs, rhs)`, an equation or
  /// `lhs ≤ rhs`; `a < b` is `a + 1 ≤ b` (definitionally, as `Nat.lt` is),
  /// `a ≥ b` is `b ≤ a`. Null for anything else. Used by [_linear] and
  /// [_fromHypotheses] for goals, and on hypotheses' types by the latter.
  (bool, Expr, Expr)? _comparison(TypeChecker tc, Expr goal) {
    final (head, args) = appSpine(tc.whnfCore(goal));
    if (head is! Const) return null;
    return switch ('${head.name}') {
      'Eq' when args.length == 3 && _isNat(args[0]) => (true, args[1], args[2]),
      'LE.le' when args.length == 4 && _isNat(args[0]) => (
        false,
        args[2],
        args[3],
      ),
      'GE.ge' when args.length == 4 && _isNat(args[0]) => (
        false,
        args[3],
        args[2],
      ),
      'LT.lt' when args.length == 4 && _isNat(args[0]) => (
        false,
        _add(args[2], _numeral(1)),
        args[3],
      ),
      'GT.gt' when args.length == 4 && _isNat(args[0]) => (
        false,
        _add(args[3], _numeral(1)),
        args[2],
      ),
      _ => null,
    };
  }

  /// A proof of `a = b`, `a ≤ b` (also `<`, `≥`, `>`), or `a ≠ b`, by
  /// linear arithmetic; null if the reified constraint is not valid.
  Expr? _linear(TypeChecker tc, Expr goal) {
    final shape = _comparison(tc, goal);
    if (shape != null) return _linearValid(tc, shape.$1, shape.$2, shape.$3);
    final (head, args) = appSpine(tc.whnfCore(goal));
    if (head is! Const ||
        '${head.name}' != 'Ne' ||
        args.length != 3 ||
        !_isNat(args[0])) {
      return null;
    }
    // a ≠ b: λ h, Eq.mp (eq_false_of_isUnsat ctx c rfl) h
    final atoms = <Expr>[];
    final lhs = _reify(tc, args[1], atoms), rhs = _reify(tc, args[2], atoms);
    if (lhs == null || rhs == null) return null;
    final c = mkApp(_c('$_lin.ExprCnstr.mk'), [_c('Bool.true'), lhs, rhs]);
    final ctx = _context(atoms);
    final verdict = tc.whnf(
      App(
        _c('$_lin.PolyCnstr.isUnsat'),
        App(_c('$_lin.ExprCnstr.toNormPoly'), c),
      ),
    );
    if (verdict is! Const || '${verdict.name}' != 'Bool.true') return null;
    final eqFalse = mkApp(_c('$_lin.ExprCnstr.eq_false_of_isUnsat'), [
      ctx,
      c,
      _rflTrue,
    ]);
    return Lam(
      KName.parse('h'),
      mkApp(_c('Eq', _one), args),
      mkApp(_c('Eq.mp', [Level.zero]), [
        mkApp(_c('$_lin.ExprCnstr.denote'), [ctx, c]),
        _c('False'),
        eqFalse,
        BVar(0),
      ]),
    );
  }

  /// `Eq.refl true`: the proof every reflection theorem takes that its
  /// decision procedure returned `true` (the kernel evaluates it).
  static final _rflTrue = mkApp(_c('Eq.refl', _one), [
    _c('Bool'),
    _c('Bool.true'),
  ]);

  /// A proof of `a = b` ([isEq]) or `a ≤ b` by linear arithmetic, or null
  /// when that is not linearly valid (hypotheses are not used: see
  /// [_fromHypotheses]). Used by [_linear] for goals, and by
  /// [_leCombination] for the combined inequality.
  Expr? _linearValid(TypeChecker tc, bool isEq, Expr a, Expr b) {
    final atoms = <Expr>[];
    final lhs = _reify(tc, a, atoms), rhs = _reify(tc, b, atoms);
    if (lhs == null || rhs == null) return null;
    final c = mkApp(_c('$_lin.ExprCnstr.mk'), [
      _c(isEq ? 'Bool.true' : 'Bool.false'),
      lhs,
      rhs,
    ]);
    final ctx = _context(atoms);
    final verdict = tc.whnf(
      App(
        _c('$_lin.PolyCnstr.isValid'),
        App(_c('$_lin.ExprCnstr.toNormPoly'), c),
      ),
    );
    if (verdict is! Const || '${verdict.name}' != 'Bool.true') return null;
    // of_eq_true (eq_true_of_isValid ctx c rfl) : denote ctx c (≡ goal)
    return mkApp(_c('of_eq_true'), [
      mkApp(_c('$_lin.ExprCnstr.denote'), [ctx, c]),
      mkApp(_c('$_lin.ExprCnstr.eq_true_of_isValid'), [ctx, c, _rflTrue]),
    ]);
  }

  // ===================================================================
  // Commutative-semiring normalisation over ℕ, by reflection
  // (`Nat.Internal.SOM`: sums of monomials). Both sides are reified over
  // atoms, with `*` between atoms kept (unlike linear arithmetic) and
  // powers with a literal exponent expanded; the kernel evaluates and
  // compares their normal forms. Sound by Init's `Expr.eq_of_toPoly_eq`.

  static const _som = 'Nat.Internal.SOM';

  /// A proof of an equation over ℕ by ring normalisation, or null. A
  /// closer of [_close], after [_linear].
  Expr? _ring(TypeChecker tc, Expr goal) {
    final shape = _comparison(tc, goal);
    if (shape == null || !shape.$1) return null;
    return _ringEq(tc, shape.$2, shape.$3);
  }

  /// A proof of `a = b` by ring normalisation, or null when their normal
  /// forms differ. Used by [_ring] for goals, and by [_eqFrom] for the
  /// identity a hypothesis is combined with.
  Expr? _ringEq(TypeChecker tc, Expr a, Expr b) {
    final atoms = <Expr>[];
    final lhs = _reify(tc, a, atoms, ring: true);
    final rhs = _reify(tc, b, atoms, ring: true);
    if (lhs == null || rhs == null) return null;
    final ctx = _context(atoms);
    final theorem = _c('$_som.Expr.eq_of_toPoly_eq');
    // The theorem's hypothesis, `toPoly a == toPoly b = true`, read off
    // its own type (so the `BEq` instance is exactly Init's).
    var type = env[KName.parse('$_som.Expr.eq_of_toPoly_eq')]!.type;
    for (final arg in [ctx, lhs, rhs]) {
      type = instantiate1((type as Pi).body, arg);
    }
    final (_, eqArgs) = appSpine((type as Pi).type);
    if (eqArgs.length != 3) return null;
    final verdict = tc.whnf(eqArgs[1]);
    if (verdict is! Const || '${verdict.name}' != 'Bool.true') return null;
    return mkApp(theorem, [ctx, lhs, rhs, _rflTrue]);
  }

  // ===================================================================
  // Hypotheses, by linear combination. Each combination is checked by the
  // reflection above (so the search is untrusted, like everything here):
  //
  // - `L = R` from `h : l = r`: ring-check `L + c·r = R + c·l`, rewrite
  //   with `h` to `L + c·r = R + c·r`, and cancel (`Nat.add_right_cancel`).
  // - `L ≤ R` from `hᵢ : lᵢ ≤ rᵢ` (also `<`, `≥`, `>`, and both directions
  //   of an equation): with `Sl = Σ cᵢ·lᵢ ≤ Sr = Σ cᵢ·rᵢ`, linear-check
  //   `L + Sr ≤ R + Sl`; then `L + Sr ≤ R + Sl ≤ R + Sr`, and cancel
  //   (`Nat.le_of_add_le_add_right`).
  // - `L = R` also as `L ≤ R` and `R ≤ L` (`Nat.le_antisymm`).

  /// The coefficients tried for each hypothesis.
  static const _coefficients = [1, 2, 3];

  /// A proof of [goal] from a linear combination of [hyps], or null. The
  /// last arithmetic closer of [_close], tried only when there are
  /// hypotheses; it dispatches to [_eqFrom] and [_leFrom].
  Expr? _fromHypotheses(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final shape = _comparison(tc, goal);
    if (shape == null) return null;
    final (isEq, l, r) = shape;
    final eqs = <(Expr, Expr, Expr)>[];
    final les = <(Expr, Expr, Expr)>[];
    // The fact each of [les] comes from: an equation gives two, which are
    // never combined with each other (their sum is trivial).
    final sources = <int>[];
    final facts = _facts(tc, hyps);
    for (var i = 0; i < facts.length; i++) {
      final (proof, type) = facts[i];
      final h = _comparison(tc, type);
      if (h == null) continue;
      final (hEq, hl, hr) = h;
      if (hEq) {
        eqs.add((hl, hr, proof));
        les.add((hl, hr, mkApp(_c('Nat.le_of_eq'), [hl, hr, proof])));
        final symm = mkApp(_c('Eq.symm', _one), [_c('Nat'), hl, hr, proof]);
        les.add((hr, hl, mkApp(_c('Nat.le_of_eq'), [hr, hl, symm])));
        sources.addAll([i, i]);
      } else {
        les.add((hl, hr, proof));
        sources.add(i);
      }
    }
    if (isEq) {
      for (final (hl, hr, h) in eqs) {
        for (final c in _coefficients) {
          final p =
              _eqFrom(tc, l, r, hl, hr, h, c) ??
              _eqFrom(
                tc,
                l,
                r,
                hr,
                hl,
                mkApp(_c('Eq.symm', _one), [_c('Nat'), hl, hr, h]),
                c,
              );
          if (p != null) return p;
        }
      }
      final le = _leFrom(tc, l, r, les, sources);
      final ge = le == null ? null : _leFrom(tc, r, l, les, sources);
      if (le != null && ge != null) {
        return mkApp(_c('Nat.le_antisymm'), [l, r, le, ge]);
      }
      return null;
    }
    return _leFrom(tc, l, r, les, sources);
  }

  /// `L = R` from `h : hl = hr` with coefficient [c] (see the section
  /// comment), or null when `L + c·hr = R + c·hl` is not a ring identity.
  /// Used by [_fromHypotheses] for equation goals, with each equation
  /// hypothesis in both orientations.
  Expr? _eqFrom(
    TypeChecker tc,
    Expr l,
    Expr r,
    Expr hl,
    Expr hr,
    Expr h,
    int c,
  ) {
    final k = _numeral(c);
    final left = _add(l, _mul(k, hr));
    final identity = _ringEq(tc, left, _add(r, _mul(k, hl)));
    if (identity == null) return null;
    // congrArg (λ t, R + c·t) h : R + c·hl = R + c·hr
    final rewrite = mkApp(_c('congrArg', [_one.single, _one.single]), [
      _c('Nat'),
      _c('Nat'),
      hl,
      hr,
      Lam(KName.parse('t'), _c('Nat'), _add(r, _mul(k, BVar(0)))),
      h,
    ]);
    final right = _add(r, _mul(k, hr));
    final joined = mkApp(_c('Eq.trans', _one), [
      _c('Nat'),
      left,
      _add(r, _mul(k, hl)),
      right,
      identity,
      rewrite,
    ]);
    return mkApp(_c('Nat.add_right_cancel'), [l, _mul(k, hr), r, joined]);
  }

  /// The most combinations [_leFrom] checks for one goal (each is a
  /// kernel evaluation of a linear normal form).
  static const _maxCombinations = 200;

  /// `L ≤ R` from a combination of one or two of [les] (`(lo, hi, proof
  /// of lo ≤ hi)`, with [sources] the fact each comes from), or null.
  /// Used by [_fromHypotheses], for `≤`-shaped goals and both halves of an
  /// equation.
  ///
  /// The candidates are generated lazily, newest facts first: in an
  /// induction step the hypothesis is the last fact, and must not be cut
  /// by [_maxCombinations]. Two facts from one equation are never paired.
  Expr? _leFrom(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(Expr, Expr, Expr)> les,
    List<int> sources,
  ) {
    Iterable<List<(int, (Expr, Expr, Expr))>> picks() sync* {
      for (var i = les.length - 1; i >= 0; i--) {
        for (final c in _coefficients) {
          yield [(c, les[i])];
        }
      }
      for (var i = les.length - 1; i >= 0; i--) {
        for (var j = i - 1; j >= 0; j--) {
          if (sources[i] == sources[j]) continue;
          for (final ci in _coefficients) {
            for (final cj in _coefficients) {
              yield [(ci, les[i]), (cj, les[j])];
            }
          }
        }
      }
    }

    for (final pick in picks().take(_maxCombinations)) {
      final p = _leCombination(tc, l, r, pick);
      if (p != null) return p;
    }
    return null;
  }

  /// `L ≤ R` from the weighted hypotheses [pick] (see the section
  /// comment), or null when the combined inequality is not linearly valid.
  /// Used by [_leFrom], once per candidate combination.
  Expr? _leCombination(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(int, (Expr, Expr, Expr))> pick,
  ) {
    Expr? sumLo, sumHi, combined;
    for (final (c, (lo, hi, proof)) in pick) {
      final k = _numeral(c);
      final tLo = _mul(k, lo), tHi = _mul(k, hi);
      final scaled = mkApp(_c('Nat.mul_le_mul_left'), [lo, hi, k, proof]);
      if (sumLo == null) {
        (sumLo, sumHi, combined) = (tLo, tHi, scaled);
      } else {
        combined = mkApp(_c('Nat.add_le_add'), [
          sumLo,
          sumHi!,
          tLo,
          tHi,
          combined!,
          scaled,
        ]);
        sumLo = _add(sumLo, tLo);
        sumHi = _add(sumHi, tHi);
      }
    }
    final left = _add(l, sumHi!);
    final key = _linearValid(tc, false, left, _add(r, sumLo!));
    if (key == null) return null;
    // R + Sl ≤ R + Sr
    final step = mkApp(_c('Nat.add_le_add'), [
      r,
      r,
      sumLo,
      sumHi,
      App(_c('Nat.le.refl'), r),
      combined!,
    ]);
    final chained = mkApp(_c('Nat.le_trans'), [
      left,
      _add(r, sumLo),
      _add(r, sumHi),
      key,
      step,
    ]);
    return mkApp(_c('Nat.le_of_add_le_add_right'), [l, sumHi, r, chained]);
  }

  /// [e] as a `Nat.Internal.Linear.Expr` (or, with [ring], a
  /// `Nat.Internal.SOM.Expr`), its other parts as atoms (indices into
  /// [atoms], which grows; one list per reflection, shared by its sides).
  ///
  /// A power with a literal or successor exponent is unfolded as `Nat.pow`
  /// computes (`b^0 = 1`, `b^(n+1) = b^n * b`), so the reified term stays
  /// definitionally equal to [e]: linearly only for a literal base.
  Expr? _reify(TypeChecker tc, Expr e, List<Expr> atoms, {bool ring = false}) {
    final prefix = ring ? '$_som.Expr' : '$_lin.Expr';
    Expr num(BigInt v) => App(_c('$prefix.num'), NatLit(v));
    Expr? go(Expr x) => _reify(tc, x, atoms, ring: ring);
    Expr atom(Expr x) {
      var i = atoms.indexWhere((a) => tc.isDefEq(a, x));
      if (i < 0) {
        atoms.add(x);
        i = atoms.length - 1;
      }
      return App(_c('$prefix.var'), NatLit(BigInt.from(i)));
    }

    BigInt? literal(Expr x) {
      final (h, xs) = appSpine(x);
      if (x is NatLit) return x.value;
      if (h is Const && '${h.name}' == 'OfNat.ofNat' && xs.length == 3) {
        final v = xs[1];
        if (v is NatLit) return v.value;
      }
      return null;
    }

    final lit = literal(e);
    if (lit != null) return num(lit);
    final (h, xs) = appSpine(e);
    if (h is Const) {
      final n = '${h.name}';
      if (n == 'HAdd.hAdd' && xs.length == 6 && _isNat(xs[0])) {
        final x = go(xs[4]), y = go(xs[5]);
        if (x == null || y == null) return null;
        return mkApp(_c('$prefix.add'), [x, y]);
      }
      if (n == 'HMul.hMul' && xs.length == 6 && _isNat(xs[0])) {
        if (ring) {
          final x = go(xs[4]), y = go(xs[5]);
          if (x == null || y == null) return null;
          return mkApp(_c('$prefix.mul'), [x, y]);
        }
        final kl = literal(xs[4]), kr = literal(xs[5]);
        if (kl != null) {
          final y = go(xs[5]);
          return y == null ? null : mkApp(_c('$prefix.mulL'), [NatLit(kl), y]);
        }
        if (kr != null) {
          final x = go(xs[4]);
          return x == null ? null : mkApp(_c('$prefix.mulR'), [x, NatLit(kr)]);
        }
      }
      if (n == 'HPow.hPow' && xs.length == 6 && _isNat(xs[0])) {
        final p = _pow(tc, e, xs, go, atom, num, ring: ring, literal: literal);
        if (p != null) return p;
      }
      if (n == 'Nat.succ' && xs.length == 1) {
        final x = go(xs[0]);
        return x == null
            ? null
            : mkApp(_c('$prefix.add'), [x, num(BigInt.one)]);
      }
      // A project definition: reify what it unfolds to (`double(n)` is
      // `n + n`, `sum_to(k + 1)` is `sum_to(k) + (k + 1)`), when that is
      // arithmetic.
      final d = env[h.name];
      if (d is DefinitionDecl && projectDefinitions.contains(h.name)) {
        var unfolded = tc.whnfCore(
          mkApp(instantiateLevels(d.value, d.levelParams, h.levels), xs),
        );
        // A recursive definition is a `Nat.rec`: it computes once its
        // argument is a successor, which may take unfolding (`k + 1`).
        final (rh, rs) = appSpine(unfolded);
        if (rh is Const && '${rh.name}' == 'Nat.rec' && rs.length == 4) {
          unfolded = tc.whnfCore(mkApp(rh, [...rs.take(3), tc.whnf(rs[3])]));
        }
        final (uh, _) = appSpine(unfolded);
        if (uh is Const &&
            const {
              'HAdd.hAdd',
              'HMul.hMul',
              'HPow.hPow',
            }.contains('${uh.name}')) {
          return go(unfolded);
        }
      }
    }
    return atom(e);
  }

  /// The largest literal exponent [_pow] expands.
  static const _maxExpandedExponent = 16;

  /// `b^e` ([e], with [xs] its `HPow.hPow` arguments) unfolded as
  /// `Nat.pow` computes, for [_reify]: `b^0` is `1` and `b^(n+1)` is
  /// `b^n * b`. A small literal exponent is expanded fully; one that
  /// computes to a successor, one step. Linearly ([ring] false) only for a
  /// literal base, where `b^n * b` is `mulR`; otherwise null (an atom).
  Expr? _pow(
    TypeChecker tc,
    Expr e,
    List<Expr> xs,
    Expr? Function(Expr) go,
    Expr Function(Expr) atom,
    Expr Function(BigInt) num, {
    required bool ring,
    required BigInt? Function(Expr) literal,
  }) {
    final base = xs[4], exponent = xs[5];
    final k = literal(base);
    if (!ring && k == null) return null;
    final prefix = ring ? '$_som.Expr' : '$_lin.Expr';
    // `b^n` for the predecessor n of the exponent, with Lean's arguments.
    Expr powerOf(Expr n) => mkApp(appSpine(e).$1, [...xs.take(5), n]);
    Expr? times(Expr? lower) {
      if (lower == null) return null;
      if (ring) {
        final b = go(base);
        return b == null ? null : mkApp(_c('$prefix.mul'), [lower, b]);
      }
      return mkApp(_c('$prefix.mulR'), [lower, NatLit(k!)]);
    }

    final lit = literal(exponent);
    if (lit != null) {
      if (lit == BigInt.zero) return num(BigInt.one);
      if (lit > BigInt.from(_maxExpandedExponent)) return null;
      return times(go(powerOf(_numeral(lit.toInt() - 1))));
    }
    // A successor exponent: one step only, `b^(x+1)` as `b^x * b` with
    // `b^x` an atom. Peeling every successor would recurse once per unit
    // of `x + 3000` (a stack overflow), and one step is what induction
    // steps need (`2^(k+1)` linear in `2^k`).
    final w = tc.whnf(exponent);
    final (wh, ws) = appSpine(w);
    if (wh is Const && '${wh.name}' == 'Nat.succ' && ws.length == 1) {
      return times(atom(powerOf(ws[0])));
    }
    return null;
  }

  /// The atoms as a `Lean.RArray ℕ` (a balanced tree: `get i` finds atom
  /// i by comparing with the branch points).
  Expr _context(List<Expr> atoms) {
    final rarray = KName.parse('Lean.RArray');
    if (atoms.isEmpty) {
      return mkApp(Const(rarray.str('leaf'), [Level.zero]), [
        _c('Nat'),
        NatLit(BigInt.zero),
      ]);
    }
    Expr build(int lo, int hi) {
      if (hi - lo == 1) {
        return mkApp(Const(rarray.str('leaf'), [Level.zero]), [
          _c('Nat'),
          atoms[lo],
        ]);
      }
      final mid = (lo + hi) ~/ 2;
      return mkApp(Const(rarray.str('branch'), [Level.zero]), [
        _c('Nat'),
        NatLit(BigInt.from(mid)),
        build(lo, mid),
        build(mid, hi),
      ]);
    }

    return build(0, atoms.length);
  }

  /// Whether [e] is the type `Nat` (names are interned, so identity is
  /// enough). Guards every ℕ-specific closer: they must not fire on `Eq`
  /// or `≤` at another type.
  bool _isNat(Expr e) => e is Const && identical(e.name, _natName);

  /// `of_decide_eq_true (Eq.refl true)`, when the instance evaluates to
  /// `true` (checked here, then again by the kernel).
  Expr? _decide(TypeChecker tc, Expr goal) {
    final inst = _decidable(goal);
    if (inst == null) return null;
    final decided = tc.whnf(mkApp(_c('Decidable.decide'), [goal, inst]));
    if (decided is! Const || '${decided.name}' != 'Bool.true') return null;
    return mkApp(_c('of_decide_eq_true'), [
      goal,
      inst,
      mkApp(_c('Eq.refl', _one), [_c('Bool'), _c('Bool.true')]),
    ]);
  }

  /// A `Decidable p` instance, by the shape of [p].
  Expr? _decidable(Expr p) {
    final (head, args) = appSpine(p);
    if (head is! Const) return null;
    switch ('${head.name}') {
      case 'Eq' when args.length == 3 && _isNat(args[0]):
        return mkApp(_c('instDecidableEqNat'), [args[1], args[2]]);
      case 'Ne' when args.length == 3 && _isNat(args[0]):
        final eq = mkApp(_c('Eq', _one), args);
        return mkApp(_c('instDecidableNot'), [
          eq,
          mkApp(_c('instDecidableEqNat'), [args[1], args[2]]),
        ]);
      case 'LE.le' when args.length == 4 && _isNat(args[0]):
        return mkApp(_c('Nat.decLe'), [args[2], args[3]]);
      case 'LT.lt' when args.length == 4 && _isNat(args[0]):
        return mkApp(_c('Nat.decLt'), [args[2], args[3]]);
      case 'GE.ge' when args.length == 4 && _isNat(args[0]):
        return mkApp(_c('Nat.decLe'), [args[3], args[2]]);
      case 'GT.gt' when args.length == 4 && _isNat(args[0]):
        return mkApp(_c('Nat.decLt'), [args[3], args[2]]);
      case 'Not' when args.length == 1:
        final d = _decidable(args[0]);
        return d == null ? null : mkApp(_c('instDecidableNot'), [args[0], d]);
      case 'And' || 'Or' || 'Iff' when args.length == 2:
        final a = _decidable(args[0]);
        final b = a == null ? null : _decidable(args[1]);
        if (a == null || b == null) return null;
        final inst = switch ('${head.name}') {
          'And' => 'instDecidableAnd',
          'Or' => 'instDecidableOr',
          _ => 'instDecidableIff',
        };
        return mkApp(_c(inst), [args[0], args[1], a, b]);
      case 'True':
        return _c('instDecidableTrue');
      case 'False':
        return _c('instDecidableFalse');
    }
    return null;
  }

  /// `Nat.rec` on the last natural variable that nothing after it
  /// depends on; each case closed by [_close], the step also by
  /// congruence from the induction hypothesis.
  Expr? _induction(TypeChecker tc, Expr goal, List<FVar> fvars) {
    for (var i = fvars.length - 1; i >= 0; i--) {
      final n = fvars[i];
      if (!_isNat(tc.localOf(n).type)) continue;
      final proof = _attempt(() => _inductionOn(tc, goal, fvars, i));
      if (proof != null) return proof;
    }
    return null;
  }

  /// Induction on `fvars[i]`, for [_induction]. The binders before it stay
  /// in scope in both cases, so they are offered as facts too.
  Expr? _inductionOn(TypeChecker tc, Expr goal, List<FVar> fvars, int i) {
    final n = fvars[i];
    final earlier = fvars.sublist(0, i);
    final later = fvars.sublist(i + 1);
    // The motive abstracts n (and generalizes what follows it).
    final body = tc.piOver(later, goal);
    final motive = Lam(KName.parse('n'), _c('Nat'), abstractFVars(body, [n]));
    final base = _caseProof(
      tc,
      instantiate1(motive.body, _c('Nat.zero')),
      earlier,
    );
    if (base == null) return null;
    final k = tc.mkLocal(KName.parse('k'), _c('Nat'));
    final ih = tc.mkLocal(KName.parse('ih'), instantiate1(motive.body, k));
    final stepGoal = instantiate1(motive.body, App(_c('Nat.succ'), k));
    final step = _caseProof(tc, stepGoal, [...earlier, ih]);
    if (step == null) return null;
    final rec = mkApp(Const(KName.parse('Nat.rec'), [Level.zero]), [
      motive,
      base,
      tc.lamOver([k, ih], step),
      n,
    ]);
    return mkApp(rec, later);
  }

  /// A case of an induction: its own binders introduced, then [_close],
  /// or congruence `succ x = succ y` from a hypothesis `x = y`.
  Expr? _caseProof(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final local = <FVar>[];
    var g = goal;
    while (true) {
      final w = tc.whnfCore(g);
      if (w is! Pi) break;
      final v = tc.mkLocal(w.name, w.type);
      local.add(v);
      g = instantiate1(w.body, v);
    }
    final all = [...hyps, ...local];
    var p = _close(tc, g, all);
    p ??= _congruence(tc, g, all);
    return p == null ? null : tc.lamOver(local, p);
  }

  /// A proof of `succ x = succ y` (either side may also be a positive
  /// literal) as `congrArg Nat.succ h`, from a hypothesis `h : x = y` in
  /// [hyps]. Used by [_caseProof] for induction steps, whose goal is
  /// typically the hypothesis under one `succ` once both sides compute.
  Expr? _congruence(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final (head, args) = appSpine(goal);
    if (head is! Const || '${head.name}' != 'Eq' || args.length != 3) {
      return null;
    }
    if (!_isNat(args[0])) return null;
    Expr? succArg(Expr e) {
      final w = tc.whnf(e);
      if (w is App &&
          w.fn is Const &&
          '${(w.fn as Const).name}' == 'Nat.succ') {
        return w.arg;
      }
      if (w is NatLit && w.value > BigInt.zero) {
        return NatLit(w.value - BigInt.one);
      }
      return null;
    }

    final x = succArg(args[1]), y = succArg(args[2]);
    if (x == null || y == null) return null;
    final inner = mkApp(_c('Eq', _one), [_c('Nat'), x, y]);
    for (final h in hyps) {
      if (tc.isDefEq(tc.localOf(h).type, inner)) {
        return mkApp(_c('congrArg', [Level.zero.succ(), Level.zero.succ()]), [
          _c('Nat'),
          _c('Nat'),
          x,
          y,
          _c('Nat.succ'),
          h,
        ]);
      }
    }
    return null;
  }
}
