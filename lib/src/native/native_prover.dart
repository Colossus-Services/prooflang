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
  /// exhaustion, an unknown constant): a failed attempt falls through to
  /// the next strategy instead of abandoning the obligation. Used around
  /// each strategy in [prove] and each induction variable in [_induction].
  static Expr? _attempt(Expr? Function() strategy) {
    try {
      return strategy();
    } on KernelError {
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

  /// A proof of `a = b`, `a ≤ b` (also `<`, `≥`, `>`), or `a ≠ b`, by
  /// linear arithmetic; null if the reified constraint is not valid.
  Expr? _linear(TypeChecker tc, Expr goal) {
    final (head, args) = appSpine(tc.whnfCore(goal));
    if (head is! Const) return null;
    final n = '${head.name}';
    final atoms = <Expr>[];
    Expr? reify(Expr e) => _reify(tc, e, atoms);
    // (eq, lhs, rhs): `a < b` is `a + 1 ≤ b`, `a ≥ b` is `b ≤ a`.
    Expr one() => mkApp(_c('OfNat.ofNat', [Level.zero]), [
      _c('Nat'),
      NatLit(BigInt.one),
      App(_c('instOfNatNat'), NatLit(BigInt.one)),
    ]);
    Expr plusOne(Expr a) =>
        mkApp(_c('HAdd.hAdd', [Level.zero, Level.zero, Level.zero]), [
          _c('Nat'),
          _c('Nat'),
          _c('Nat'),
          mkApp(_c('instHAdd', [Level.zero]), [_c('Nat'), _c('instAddNat')]),
          a,
          one(),
        ]);
    final (bool, Expr, Expr)? shape = switch (n) {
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
        plusOne(args[2]),
        args[3],
      ),
      'GT.gt' when args.length == 4 && _isNat(args[0]) => (
        false,
        plusOne(args[3]),
        args[2],
      ),
      _ => null,
    };
    final negated = n == 'Ne' && args.length == 3 && _isNat(args[0]);
    if (shape == null && !negated) return null;
    final (eq, a, b) = shape ?? (true, args[1], args[2]);
    final lhs = reify(a), rhs = reify(b);
    if (lhs == null || rhs == null) return null;
    final c = mkApp(_c('$_lin.ExprCnstr.mk'), [
      _c(eq ? 'Bool.true' : 'Bool.false'),
      lhs,
      rhs,
    ]);
    final ctx = _context(atoms);
    final check = negated ? 'isUnsat' : 'isValid';
    final verdict = tc.whnf(
      App(
        _c('$_lin.PolyCnstr.$check'),
        App(_c('$_lin.ExprCnstr.toNormPoly'), c),
      ),
    );
    if (verdict is! Const || '${verdict.name}' != 'Bool.true') return null;
    final rflTrue = mkApp(_c('Eq.refl', _one), [_c('Bool'), _c('Bool.true')]);
    final denote = mkApp(_c('$_lin.ExprCnstr.denote'), [ctx, c]);
    if (!negated) {
      // of_eq_true (eq_true_of_isValid ctx c rfl) : denote ctx c (≡ goal)
      return mkApp(_c('of_eq_true'), [
        denote,
        mkApp(_c('$_lin.ExprCnstr.eq_true_of_isValid'), [ctx, c, rflTrue]),
      ]);
    }
    // a ≠ b: λ h, Eq.mp (eq_false_of_isUnsat ctx c rfl) h
    final eqFalse = mkApp(_c('$_lin.ExprCnstr.eq_false_of_isUnsat'), [
      ctx,
      c,
      rflTrue,
    ]);
    return Lam(
      KName.parse('h'),
      mkApp(_c('Eq', _one), args),
      mkApp(_c('Eq.mp', [Level.zero]), [denote, _c('False'), eqFalse, BVar(0)]),
    );
  }

  /// [e] as a `Nat.Internal.Linear.Expr`, its non-linear parts as atoms
  /// (indices into [atoms], which grows).
  Expr? _reify(TypeChecker tc, Expr e, List<Expr> atoms) {
    Expr num(BigInt v) => App(_c('$_lin.Expr.num'), NatLit(v));
    Expr atom(Expr x) {
      var i = atoms.indexWhere((a) => tc.isDefEq(a, x));
      if (i < 0) {
        atoms.add(x);
        i = atoms.length - 1;
      }
      return App(_c('$_lin.Expr.var'), NatLit(BigInt.from(i)));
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
        final x = _reify(tc, xs[4], atoms), y = _reify(tc, xs[5], atoms);
        if (x == null || y == null) return null;
        return mkApp(_c('$_lin.Expr.add'), [x, y]);
      }
      if (n == 'HMul.hMul' && xs.length == 6 && _isNat(xs[0])) {
        final kl = literal(xs[4]), kr = literal(xs[5]);
        if (kl != null) {
          final y = _reify(tc, xs[5], atoms);
          return y == null
              ? null
              : mkApp(_c('$_lin.Expr.mulL'), [NatLit(kl), y]);
        }
        if (kr != null) {
          final x = _reify(tc, xs[4], atoms);
          return x == null
              ? null
              : mkApp(_c('$_lin.Expr.mulR'), [x, NatLit(kr)]);
        }
      }
      if (n == 'Nat.succ' && xs.length == 1) {
        final x = _reify(tc, xs[0], atoms);
        return x == null
            ? null
            : mkApp(_c('$_lin.Expr.add'), [x, num(BigInt.one)]);
      }
      // A project definition: reify what it unfolds to (`double(n)` is
      // `n + n`), when that is arithmetic.
      final d = env[h.name];
      if (d is DefinitionDecl && projectDefinitions.contains(h.name)) {
        final unfolded = tc.whnfCore(
          mkApp(instantiateLevels(d.value, d.levelParams, h.levels), xs),
        );
        final (uh, _) = appSpine(unfolded);
        if (uh is Const && '${uh.name}' == 'HAdd.hAdd' ||
            uh is Const && '${uh.name}' == 'HMul.hMul') {
          return _reify(tc, unfolded, atoms);
        }
      }
    }
    return atom(e);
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
