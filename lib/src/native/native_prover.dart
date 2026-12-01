// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_type_checker.dart';
import 'native_library.dart';
import 'native_simplex.dart';

part 'native_integer.dart';
part 'native_natural.dart';
part 'native_real.dart';

/// [e] with every occurrence of [pattern] (closed: no loose variables)
/// replaced by a new bound variable 0, the body of a rewrite's motive `λ
/// z, e[z]`; under binders, the index rises. Used by the tactics' `rw`
/// (`NativeTactics._rewriteOnce`, native_tactics.dart), the ℤ ring's
/// `Int.pow_succ` rewrite (`_intRingByPowSucc`, native_integer.dart), and
/// the native plans' `induction` (`NativePlanProver._castsAtLeaves`,
/// native_plans.dart), which rewrites `↑(k + 1)` to `↑k + 1` at ℝ.
Expr abstractOccurrences(Expr e, Expr pattern) {
  Expr go(Expr x, int depth) {
    if (x == pattern) return BVar(depth);
    return switch (x) {
      App(:final fn, :final arg) => App(go(fn, depth), go(arg, depth)),
      Lam(:final name, :final type, :final body, :final info) => Lam(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      Pi(:final name, :final type, :final body, :final info) => Pi(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      _ => x.hasLooseBVars ? x : liftLooseBVars(x, 1),
    };
  }

  // Loose variables of [e] (none: goals are closed over locals) would need
  // lifting; leaves are lifted above for safety.
  return go(e, 0);
}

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

  /// Those of [projectDefinitions] that are recursive (their ProofLang
  /// definition calls itself): unfolded one step, and on a goal's sides
  /// only, in polynomial mode.
  final Set<KName> recursiveDefinitions = {};

  /// The project's own inductive types (compiled natively, since 0.49.0):
  /// the only ones whose recursor arithmetic computes at a constructor
  /// (`_reify`); a library type's stays an atom, as before.
  final Set<KName> projectInductives = {};

  /// The library index of `strategy search` (since 0.50.0): the theorems
  /// of [env] by the shape of their conclusion, built at the first search
  /// (the snapshot's and the project's proved so far) and kept for the
  /// build's other obligations.
  NativeLemmaLibrary? _libraryResolved;

  /// [_libraryResolved], built on first use.
  NativeLemmaLibrary get library =>
      _libraryResolved ??= NativeLemmaLibrary(env);

  /// How many denominators' positivity proofs are under way (since
  /// 0.27.0): proving `0 < d` for an atom `x / d` refutes again, over facts
  /// that mention `x / d` themselves, so non-constant denominators are not
  /// expanded inside one (it would recurse without end). For
  /// `_atomFacts` (native_real.dart).
  int _denominatorProofs = 0;

  /// The hypotheses of the ℝ `linarith` under way (since 0.38.0), for the
  /// atom facts that need them (`_supremumFacts`, native_real.dart). Set
  /// by `_realLinarith`, restored after it.
  List<FVar> _linarithHyps = const [];

  /// The supremum's facts for each set (`_supremumFacts`), within the ℝ
  /// `linarith` under way: its rounds and `|·|` splits read the same atoms
  /// again, and each fact costs kernel checks. Replaced with
  /// [_linarithHyps].
  Map<(Expr, bool), List<Expr>> _supremumFactsCache = {};

  /// For each base of a power atom (`r` of `rⁿ`), the proof of `0 ≤ r`
  /// from [_linarithHyps], or null (since 0.42.0): `_atomFacts` asks again
  /// in every round of the `linarith` under way. Replaced with
  /// [_linarithHyps].
  Map<Expr, Expr?> _nonnegativeBaseCache = {};

  /// Whether `--explain` asks what was tried (since 0.37.0). The plan
  /// prover then sets [explanation] around each strategy goal.
  bool explaining = false;

  /// What [prove] tried on the goal the plan prover is at, when it is
  /// [explaining]: one line per strategy, with how it ended. Null otherwise
  /// (nothing is recorded: a `by:` block's or a lemma premise's prover
  /// calls, and every call without `--explain`).
  List<String>? explanation;

  /// Adds [line] to [explanation], when it is recorded.
  void explain(String line) => explanation?.add(line);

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
      Expr w;
      try {
        w = tc.whnfCore(goal);
        // A project definition at the head (a law, `associative(ℕ, op)`):
        // unfolded to reach its binders. The kernel may run out of fuel or
        // stack on a deep definition: the goal is then taken as it is.
        if (w is! Pi) w = _unfoldProjectHead(tc, w) ?? w;
      } on KernelError {
        break;
      } on StackOverflowError {
        break;
      }
      if (w is! Pi) break;
      final v = tc.mkLocal(w.name, w.type);
      fvars.add(v);
      goal = instantiate1(w.body, v);
    }
    final Expr? proof;
    if (cite != null) {
      proof = mkApp(Const(cite, const []), fvars);
    } else {
      // Each strategy recorded for `--explain`, with how it ended.
      Expr? attempt(String name, Expr? Function() strategy) {
        final p = _strategy(tc, strategy);
        explain('$name: ${p == null ? 'not closed' : 'closed'}');
        return p;
      }

      proof =
          attempt(
            'the closers (assumption, rfl, ∧/∨/∃, linear arithmetic at ℕ, '
            'ℤ and ℝ, ring, cases on bounded terms, hypotheses and lemmas '
            'applied)',
            () => _close(tc, goal, fvars),
          ) ??
          attempt(
            'implications introduced',
            () => _byImplications(tc, goal, fvars),
          ) ??
          attempt('witnesses tried', () => _byWitnesses(tc, goal, fvars)) ??
          (induction
              ? attempt('induction', () => _induction(tc, goal, fvars))
              : null) ??
          attempt('remainders split', () => _byRemainders(tc, goal, fvars));
    }
    return proof == null ? null : tc.lamOver(fvars, proof);
  }

  /// The reduction budget of each of [prove]'s strategies.
  static const _strategyFuel = 20000000;

  /// [strategy] as [_attempt] runs it, with a full budget of its own: a
  /// strategy that spends everything and fails (induction, say) must not
  /// starve the next one (the remainder split). For [prove].
  static Expr? _strategy(TypeChecker tc, Expr? Function() strategy) {
    tc.fuel = _strategyFuel;
    return _attempt(strategy);
  }

  /// [e] with the project definition at its head unfolded one step (then
  /// `whnfCore`), or null when its head is not one. For [prove], to reach
  /// the binders of a goal stated through a definition (an instance law
  /// is its law applied to the instance's fields).
  Expr? _unfoldProjectHead(TypeChecker tc, Expr e) {
    final (head, args) = appSpine(e);
    if (head is! Const || !projectDefinitions.contains(head.name)) {
      return null;
    }
    final d = env[head.name];
    if (d is! DefinitionDecl) return null;
    return tc.whnfCore(
      mkApp(instantiateLevels(d.value, d.levelParams, head.levels), args),
    );
  }

  /// [e] β-reduced at its head when it applies a λ (an instance's field
  /// `(λ a b, a + b) x y`, once its law is unfolded), else [e]. For the
  /// reifiers, which would otherwise take the redex for an atom.
  static Expr _betaHead(TypeChecker tc, Expr e) =>
      appSpine(e).$1 is Lam ? tc.whnfCore(e) : e;

  /// The fuel a heuristic definitional-equality test may spend
  /// ([_defEqWithin]).
  static const _heuristicFuel = 200000;

  /// Whether [a] and [b] are definitionally equal, deciding within
  /// [_heuristicFuel] reduction steps (over budget counts as no). For the
  /// prover's *searches* (is this hypothesis the goal? is this atom one
  /// seen before?), where the answer is usually no and the kernel would
  /// otherwise unfold both sides symbolically before saying so:
  /// `pow2(k + 4) ≥ (k + 4)^2` against `pow2(k + 5) ≥ (k + 5)^2` exhausted
  /// the whole 20M budget of an induction step. The spent fuel is charged
  /// to [tc]; the kernel's own check of the final proof is unbounded by
  /// this.
  static bool _defEqWithin(TypeChecker tc, Expr a, Expr b) {
    final saved = tc.fuel;
    final limit = saved < _heuristicFuel ? saved : _heuristicFuel;
    tc.fuel = limit;
    try {
      return tc.isDefEq(a, b);
    } on KernelError {
      return false;
    } finally {
      tc.fuel = saved - (limit - tc.fuel);
    }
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

  /// [goal] closed with the implications among [hyps] used, as `omega`
  /// and Lean's automation use them:
  /// - **modus ponens**, to saturation: `h : A → B` with `A` among the
  ///   facts gives `B` (`small : p ≤ n → p ∣ m`, `one : p ∣ m → p = 1`,
  ///   and `p ≤ n` give `p = 1`);
  /// - then, if [_close] still fails, a **case split** on the premise `A`
  ///   of an implication left, when `A` is an order comparison over ℕ:
  ///   with `A`, its `B` joins the facts; without, the comparison's
  ///   negation as an order (`¬ a ≤ b` as `b < a`). So `p ≥ 2` and `p ≤ n
  ///   → p = 1` give `p ≥ n`.
  /// Each derived fact is a local, bound by a β-redex around the proof.
  /// [depth] bounds the nested splits. For [prove], after [_close].
  Expr? _byImplications(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps, [
    int depth = 0,
  ]) {
    final derived = <(FVar, Expr)>[];
    final context = [...hyps];
    // The implications not used yet: (proof, premise, conclusion).
    List<(Expr, Expr, Expr)> implications() => [
      for (final (proof, type) in _facts(tc, context))
        if (tc.whnfCore(type) case Pi(:final type, :final body)
            when !body.hasLooseBVars && _isProp(tc, type))
          (proof, type, body),
    ];
    final used = <Expr>{};
    var changed = true;
    // To saturation: each implication is used at most once, so this ends
    // (a chain `A → B → … → F` takes one round per link).
    while (changed) {
      changed = false;
      for (final (proof, premise, conclusion) in implications()) {
        if (used.contains(proof)) continue;
        // The premise: a fact, else what the arithmetic closers prove of
        // the facts (`a = 0` gives `a ≤ 1`), as `omega` would; at depth 3
        // [_close] applies no lemmas, so this stays cheap.
        Expr? premiseProof;
        for (final (p, t) in _facts(tc, context)) {
          if (_defEqWithin(tc, t, premise)) {
            premiseProof = p;
            break;
          }
        }
        premiseProof ??= _close(tc, premise, context, 3);
        if (premiseProof == null) continue;
        final fact = tc.mkLocal(KName.parse('mp'), conclusion);
        derived.add((fact, App(proof, premiseProof)));
        context.add(fact);
        used.add(proof);
        changed = true;
      }
    }
    Expr wrap(Expr proof) {
      for (final (fact, value) in derived.reversed) {
        proof = App(tc.lamOver([fact], proof), value);
      }
      return proof;
    }

    // (At the top, [prove] tried [_close] on the hypotheses alone; in a
    // case split's branch, the branch's new facts may close it.)
    if (derived.isNotEmpty || depth > 0) {
      // (Contradictory comparisons among them: [_close]'s, at its top.)
      final closed = _close(tc, goal, context);
      if (closed != null) return wrap(closed);
    }
    if (depth >= 2) return null;
    for (final (proof, premise, conclusion) in implications()) {
      if (used.contains(proof)) continue;
      final c = _comparison(tc, premise);
      if (c == null || c.$1) continue;
      final (_, lhs, rhs) = c;
      // With `A`: `B` (and `A`) join the facts.
      final yes = tc.mkLocal(KName.parse('h'), premise);
      final b = tc.mkLocal(KName.parse('mp'), conclusion);
      final withA = _byImplications(tc, goal, [...context, yes, b], depth + 1);
      if (withA == null) continue;
      // Without: `¬ (lhs ≤ rhs)` as `rhs < lhs`.
      final no = tc.mkLocal(KName.parse('h'), App(_c('Not'), premise));
      final lt = tc.mkLocal(
        KName.parse('lt'),
        mkApp(_c('LT.lt', [Level.zero]), [
          _c('Nat'),
          _c('instLTNat'),
          rhs,
          lhs,
        ]),
      );
      final withoutA = _byImplications(tc, goal, [
        ...context,
        no,
        lt,
      ], depth + 1);
      if (withoutA == null) continue;
      return wrap(
        mkApp(_c('Classical.byCases'), [
          premise,
          goal,
          tc.lamOver([yes], App(tc.lamOver([b], withA), App(proof, yes))),
          tc.lamOver(
            [no],
            App(
              tc.lamOver([lt], withoutA),
              mkApp(_c('Nat.lt_of_not_le'), [lhs, rhs, no]),
            ),
          ),
        ]),
      );
    }
    return null;
  }

  /// [goal] from the existential hypotheses among [hyps], eliminated
  /// (`Exists.elim`): each one's variable `k` (and its property, split at
  /// `∧` by [_facts]) is in context, the `∀` hypotheses instantiated at it
  /// (`large : ∀ p, Prime p → p ∣ m → p ≥ n` at `k`), and an `∃` goal
  /// tries each such `k` as its witness, its body closed by
  /// [_byImplications] (modus ponens on the instances). So `∃ p, Prime p ∧
  /// p ∣ m` and `large` give `∃ p ≥ n, Prime p`. For [prove], after
  /// [_byImplications].
  Expr? _byWitnesses(TypeChecker tc, Expr goal, List<FVar> hyps) {
    // The eliminations: (the hypothesis' proof, its type's parts, k, hk).
    final eliminated = <(Expr, Expr, Lam, FVar, FVar)>[];
    final context = [...hyps];
    for (final (proof, type) in _facts(tc, hyps)) {
      final (head, args) = appSpine(tc.whnfCore(type));
      if (head is! Const || '${head.name}' != 'Exists' || args.length != 2) {
        continue;
      }
      final p = args[1];
      if (p is! Lam) continue;
      final k = tc.mkLocal(p.name, args[0]);
      final hk = tc.mkLocal(
        KName.parse('h${p.name}'),
        tc.whnfCore(instantiate1(p.body, k)),
      );
      eliminated.add((proof, args[0], p, k, hk));
      context.addAll([k, hk]);
    }
    if (eliminated.isEmpty) return null;
    // The `∀` hypotheses at each witness (of its type).
    final instances = <(FVar, Expr)>[];
    for (final (proof, type) in _facts(tc, hyps)) {
      final w = tc.whnfCore(type);
      if (w is! Pi || !w.body.hasLooseBVars) continue;
      for (final (_, alpha, _, k, _) in eliminated) {
        if (!_defEqWithin(tc, w.type, alpha)) continue;
        final at = tc.mkLocal(KName.parse('inst'), instantiate1(w.body, k));
        instances.add((at, App(proof, k)));
        context.add(at);
      }
    }
    Expr? body;
    final (gh, gargs) = appSpine(tc.whnfCore(goal));
    if (gh is Const &&
        '${gh.name}' == 'Exists' &&
        gargs.length == 2 &&
        gargs[1] is Lam) {
      final p = gargs[1] as Lam;
      for (final (_, alpha, _, k, _) in eliminated) {
        if (!_defEqWithin(tc, alpha, gargs[0])) continue;
        final at = tc.whnfCore(instantiate1(p.body, k));
        final proof =
            _close(tc, at, context) ?? _byImplications(tc, at, context, 1);
        if (proof == null) continue;
        body = mkApp(Const(KName.parse('Exists.intro'), gh.levels), [
          gargs[0],
          p,
          k,
          proof,
        ]);
        break;
      }
    }
    body ??= _close(tc, goal, context) ?? _byImplications(tc, goal, context, 1);
    if (body == null) return null;
    for (final (at, value) in instances.reversed) {
      body = App(tc.lamOver([at], body!), value);
    }
    for (final (proof, alpha, p, k, hk) in eliminated.reversed) {
      final level = switch (tc.whnf(tc.infer(alpha))) {
        Sort(:final level) => level,
        _ => null,
      };
      if (level == null) return null;
      body = mkApp(Const(KName.parse('Exists.elim'), [level]), [
        alpha,
        p,
        goal,
        proof,
        tc.lamOver([k, hk], body!),
      ]);
    }
    return body;
  }

  /// Whether [type] is a proposition (its sort `Prop`). For
  /// [_byImplications]'s premises.
  static bool _isProp(TypeChecker tc, Expr type) {
    try {
      final s = tc.whnf(tc.infer(type));
      return s is Sort && s.level == Level.zero;
    } on KernelError {
      return false;
    }
  }

  /// The facts [hyps] provide: each hypothesis, and the components of a
  /// conjunction (`h.1 : p`, `h.2 : q` from `h : p ∧ q`), recursively.
  List<(Expr, Expr)> _facts(TypeChecker tc, List<FVar> hyps) {
    final out = <(Expr, Expr)>[];
    void add(Expr proof, Expr type) {
      out.add((proof, type));
      var (head, args) = appSpine(tc.whnfCore(type));
      // A project definition that computes to a conjunction at these
      // arguments (since 0.48.0: `allBelow(cons(x, xs), b)` is `x ≤ b ∧
      // allBelow(xs, b)`), as Lean's `simp_all [allBelow]` splits it. Its
      // two parts are facts as they are, not split or reduced again: they
      // are the definition's recursor applications, which at a literal
      // argument (`allPos(100000)`) would reduce and split without end.
      if (head is Const && projectDefinitions.contains(head.name)) {
        final unfolded = _withinFuel(
          tc,
          _heuristicFuel,
          () => _unfoldProjectHead(tc, mkApp(head, args)),
        );
        if (unfolded != null) {
          final (h, xs) = appSpine(unfolded);
          // One that computes to `False` (since 0.49.0: `finite(lim(f))`):
          // a contradiction, which [_close] uses.
          if (h is Const && '${h.name}' == 'False' && xs.isEmpty) {
            out.add((proof, h));
            return;
          }
          if (h is Const && '${h.name}' == 'And' && xs.length == 2) {
            final and = KName.parse('And');
            out.add((Proj(and, 0, proof), xs[0]));
            out.add((Proj(and, 1, proof), xs[1]));
            return;
          }
        }
      }
      if (head is Const && '${head.name}' == 'And' && args.length == 2) {
        final and = KName.parse('And');
        add(Proj(and, 0, proof), args[0]);
        add(Proj(and, 1, proof), args[1]);
      }
      // A negated comparison over ℕ, as the comparison it means (since
      // 0.45.0), as Lean's `omega` reads it: `¬ a < b` is `b ≤ a`
      // (`Nat.le_of_not_lt`), `¬ a ≤ b` is `b < a` (`Nat.lt_of_not_le`);
      // `≥` and `>` the same with their sides swapped (`a ≥ b` is `b ≤ a`
      // by definition, which the kernel sees). The `by_cases h : n < N`
      // branch `¬ n < N` gives `n ≥ N`.
      if (head is Const && '${head.name}' == 'Not' && args.length == 1) {
        final (rel, xs) = appSpine(args.single);
        if (rel is Const && xs.length == 4 && _isNat(xs[0])) {
          final (a, b) = switch ('${rel.name}') {
            'LT.lt' || 'LE.le' => (xs[2], xs[3]),
            'GT.gt' || 'GE.ge' => (xs[3], xs[2]),
            _ => (null, null),
          };
          if (a != null && b != null) {
            final strict = const {'LT.lt', 'GT.gt'}.contains('${rel.name}');
            final nat = _c('Nat');
            add(
              mkApp(_c(strict ? 'Nat.le_of_not_lt' : 'Nat.lt_of_not_le'), [
                a,
                b,
                proof,
              ]),
              mkApp(_c(strict ? 'LE.le' : 'LT.lt', [Level.zero]), [
                nat,
                _c(strict ? 'instLENat' : 'instLTNat'),
                b,
                a,
              ]),
            );
          }
        }
      }
    }

    for (final h in hyps) {
      add(h, tc.localOf(h).type);
    }
    return out;
  }

  Expr? _close(TypeChecker tc, Expr goal, List<FVar> hyps, [int depth = 0]) {
    if (depth > 4) return null;
    // An assumption (or part of one), or (since 0.49.0) a fact that is
    // `False`, which proves anything.
    for (final (proof, type) in _facts(tc, hyps).reversed) {
      if (_defEqWithin(tc, type, goal)) return proof;
      if (tc.whnfCore(type) case Const(:final name) when '$name' == 'False') {
        return mkApp(_c('False.elim', [Level.zero]), [goal, proof]);
      }
    }
    final (head, args) = appSpine(tc.whnfCore(goal));
    if (head is Const) {
      final n = '${head.name}';
      // Reflexivity: closed goals compute with the full budget (`2^10 =
      // 1024`); open ones within the heuristic one, since a symbolic
      // comparison (a recursive definition at a variable) can exhaust it
      // and take down the whole attempt.
      bool same(Expr x, Expr y) =>
          goal.hasFVar ? _defEqWithin(tc, x, y) : tc.isDefEq(x, y);
      if (n == 'Eq' && args.length == 3 && same(args[1], args[2])) {
        return mkApp(Const(KName.parse('Eq.refl'), head.levels), [
          args[0],
          args[1],
        ]);
      }
      if (n == 'LE.le' && args.length == 4 && _isNat(args[0])) {
        if (same(args[2], args[3])) {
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
        // `a < b ∨ a ≥ b` over ℕ, the order's two cases (since 0.32.0: a
        // `cases` step's disjunction), by `Nat.lt_or_ge`.
        final (lt, ls) = appSpine(tc.whnfCore(args[0]));
        final (ge, gs) = appSpine(tc.whnfCore(args[1]));
        if (lt is Const &&
            ge is Const &&
            '${lt.name}' == 'LT.lt' &&
            '${ge.name}' == 'GE.ge' &&
            ls.length == 4 &&
            gs.length == 4 &&
            _isNat(ls[0]) &&
            _isNat(gs[0]) &&
            ls[2] == gs[2] &&
            ls[3] == gs[3]) {
          return mkApp(_c('Nat.lt_or_ge'), [ls[2], ls[3]]);
        }
        // `a < b ∨ a = b` over ℕ from `a ≤ b` (since 0.45.0: `cases c: k
        // < m ∨ k = m` from `k < m + 1`), by `Nat.lt_or_eq_of_le`, the `≤`
        // by the closers.
        if (lt is Const &&
            ge is Const &&
            '${lt.name}' == 'LT.lt' &&
            '${ge.name}' == 'Eq' &&
            ls.length == 4 &&
            gs.length == 3 &&
            _isNat(ls[0]) &&
            _isNat(gs[0]) &&
            ls[2] == gs[1] &&
            ls[3] == gs[2]) {
          final le = mkApp(_c('LE.le', [Level.zero]), [
            _c('Nat'),
            _c('instLENat'),
            ls[2],
            ls[3],
          ]);
          final proof = _close(tc, le, hyps, depth + 1);
          if (proof != null) {
            return mkApp(_c('Nat.lt_or_eq_of_le'), [ls[2], ls[3], proof]);
          }
        }
        // `P ∨ ¬P`, excluded middle (since 0.32.0: `cases h: Prime(m) ∨
        // ¬Prime(m)`), by `Classical.em`.
        if ((ge, gs) case (Const(name: final not), [final p])
            when '$not' == 'Not' && _defEqWithin(tc, p, args[0])) {
          return App(_c('Classical.em'), args[0]);
        }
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
        // A hypothesis that concludes it first (since 0.33.0: a strong
        // induction's `ih` at `n / 2`): `∃ k, m` nests the search 17 × 17
        // deep, each attempt running every closer, which took `odd_part`
        // past 100 seconds and 10 GB.
        if (depth == 0 && hyps.isNotEmpty) {
          final applied = _applyHypotheses(tc, goal, hyps, depth);
          if (applied != null) return applied;
        }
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
    final integer = _intLinear(tc, goal, hyps);
    if (integer != null) return integer;
    // ℤ: `a ≠ b` from a strict order (since 0.30.0).
    final distinct = _intNotEqual(tc, goal, hyps);
    if (distinct != null) return distinct;
    final intRing = _intRing(tc, goal);
    if (intRing != null) return intRing;
    // ℝ ring identities (native_real.dart), within a budget of their own:
    // a failure inside (fuel, an unknown constant) falls through to the
    // closers below instead of ending the strategy.
    final realRing = _withinFuel(tc, _realFuel, () => _realRing(tc, goal));
    if (realRing != null) return realRing;
    // ℤ: a term bounded to a few values, case by case (since 0.30.0); its
    // bounds may come from the goal alone (`0 ≤ n % 2 < 2`), so before the
    // closers that need hypotheses.
    if (depth <= 1) {
      final cases = _withinFuel(
        tc,
        _heuristicFuel,
        () => _intBoundedCases(tc, goal, hyps),
      );
      if (cases != null) return cases;
    }
    if (hyps.isNotEmpty) {
      final combined = _fromHypotheses(tc, goal, hyps, shallow: depth <= 1);
      if (combined != null) return combined;
      // Any goal from contradictory comparisons over ℕ (since 0.45.0), as
      // Lean's `omega` closes one: `|u(k)| ≤ maxAbs(u, 0)` from `k < 0`.
      // At the top only: the answer does not depend on the goal, so an `∃`
      // witness's or a branch's `_close` would only repeat it.
      if (depth == 0) {
        final absurd = _withinFuel(
          tc,
          _heuristicFuel,
          () => _contradiction(tc, goal, hyps),
        );
        if (absurd != null) return absurd;
      }
      // A variable replaced by its equation in the goal (since 0.45.0), as
      // Lean's `subst`: `|u(m)| ≤ …` from `c : k = m` for `|u(k)| ≤ …`.
      // At the top only, within its own fuel as the closers around it:
      // each equation is another closing attempt.
      if (depth == 0) {
        final substituted = _withinFuel(
          tc,
          _heuristicFuel,
          () => _closeBySubstitution(tc, goal, hyps),
        );
        if (substituted != null) return substituted;
      }
      // Near the top only (a goal, or a divisibility witness's equation):
      // two ring evaluations per equation hypothesis, which every `∃`
      // witness and `∧`/`∨` branch deeper down would otherwise repeat.
      if (depth <= 1) {
        final substituted = _ringBySubstitution(tc, goal, hyps);
        if (substituted != null) return substituted;
        // ℕ: a term bounded to a few values, case by case (since 0.32.0).
        final natCases = _withinFuel(
          tc,
          _heuristicFuel,
          () => _natBoundedCases(tc, goal, hyps),
        );
        if (natCases != null) return natCases;
        // ℕ: `a ≠ b` hypotheses split into `<` and `>` (since 0.32.0).
        final disequal = _withinFuel(
          tc,
          _heuristicFuel,
          () => _byDisequalities(tc, goal, hyps),
        );
        if (disequal != null) return disequal;
        // ℤ: variables replaced by their equations (since 0.30.0).
        final replaced = _withinFuel(
          tc,
          _heuristicFuel,
          () => _intRingBySubstitution(tc, goal, hyps),
        );
        if (replaced != null) return replaced;
        // ℤ: a combination of equation hypotheses (since 0.30.0).
        final combination = _withinFuel(
          tc,
          _heuristicFuel,
          () => _intLinearCombination(tc, goal, hyps),
        );
        if (combination != null) return combination;
        // ℝ: the functions the hypotheses define rewritten (since 0.29.0).
        final defined = _withinFuel(
          tc,
          _realFuel,
          () => _realRingByDefinitions(tc, goal, hyps),
        );
        if (defined != null) return defined;
        // ℝ: a congruence from a hypothesis (since 0.29.0).
        final congruent = _withinFuel(
          tc,
          _realFuel,
          () => _realCongruenceByFact(tc, goal, hyps),
        );
        if (congruent != null) return congruent;
        // ℝ: a quotient cleared of its nonzero denominator (since 0.29.0).
        final cleared = _withinFuel(
          tc,
          _realFuel,
          () => _realClearedQuotient(tc, goal, hyps, depth),
        );
        if (cleared != null) return cleared;
      }
    }
    // ℝ: a field identity, every quotient's denominator nonzero (since
    // 0.39.0): `field_simp; ring` for any equation with quotients, near the
    // top only (its denominators' proofs run `linarith`). A constant
    // denominator needs no hypothesis (`x / 2 + x / 2 = x`).
    if (depth <= 1) {
      final field = _withinFuel(
        tc,
        _realFuel,
        () => _realFieldEq(tc, goal, hyps),
      );
      if (field != null) return field;
      // ℝ: an atom's value substituted from an equation hypothesis, then a
      // ring identity (since 0.42.0): `(1 − r) · g(0) = 1 − r⁰` from `g(0)
      // = 0`.
      final substituted = _withinFuel(
        tc,
        _realFuel,
        () => _realRingByEquations(tc, goal, hyps),
      );
      if (substituted != null) return substituted;
    }
    final dvd = _divisibility(tc, goal, hyps, depth);
    if (dvd != null) return dvd;
    if (!goal.hasFVar) {
      final d = _decide(tc, goal);
      if (d != null) return d;
    }
    // Last, and near the top only: each lemma's premises start closer
    // searches of their own.
    // Linear arithmetic over ℝ (native_real.dart), each attempt within its
    // own budget. On an ℝ comparison it comes before the lemmas: their
    // premises' searches can spend the rest of the strategy's fuel on a
    // goal with many hypotheses, and a failure here still leaves the goal
    // to them. With the nonlinear round at depth ≤ 1; linear only at depth
    // 2 (the premises of a premise: `div_pos`'s `0 < ↑n + 1` under a
    // `positivity` goal one level down). Any other goal (`exfalso`, from
    // contradictory ℝ hypotheses) is tried after the lemmas, as in 0.22.0.
    Expr? realLinarith({required bool nonlinear}) => _withinFuel(
      tc,
      _realFuel,
      () => _realLinarith(tc, goal, hyps, nonlinear: nonlinear),
    );
    final realComparison = depth <= 2 && _realGoal(tc, goal) != null;
    if (realComparison) {
      final realLinear = realLinarith(nonlinear: depth <= 1);
      if (realLinear != null) return realLinear;
      // ℝ: a comparison with quotients, multiplied out by their
      // denominators' product of known sign (since 0.43.0): `x / d < e`
      // from `x > e · d` for `d < 0`, `x / a / b < e` from `x < e · a · b`.
      if (depth <= 1) {
        final cleared = _withinFuel(
          tc,
          _realFuel,
          () => _realClearedComparison(tc, goal, hyps),
        );
        if (cleared != null) return cleared;
      }
      // ℝ: two casts of naturals compared as the naturals are (since
      // 0.46.0, `exact_mod_cast`): `(N : ℝ) ≤ n` from `n ≥ N`.
      final cast = _withinFuel(
        tc,
        _realFuel,
        () => _realCastComparison(tc, goal, hyps, depth),
      );
      if (cast != null) return cast;
    }
    if (depth <= 1) {
      // A hypothesis applied (`hu (ε / 2) _`), at the goal only, before the
      // lemmas: more specific than any of them, and their premise searches
      // can spend the strategy's fuel first. Its own premises are closed
      // one level down, where the lemmas still run (`le_of_max_le_left` for
      // `n ≥ N₁` from `n ≥ max(N₁, N₂)`).
      if (depth == 0 && hyps.isNotEmpty) {
        final applied = _applyHypotheses(tc, goal, hyps, depth);
        if (applied != null) return applied;
      }
      final lemma = _applyLemmas(tc, goal, hyps, depth);
      if (lemma != null) return lemma;
      if (!realComparison) {
        final refuted = realLinarith(nonlinear: true);
        if (refuted != null) return refuted;
      }
    }
    return null;
  }

  /// The reduction budget of each ℝ closer's attempt in [_close]
  /// (`_realRing`, `_realLinarith`): what one may spend of the strategy's
  /// budget, so a failing one leaves the rest to the next goals.
  static const _realFuel = 8000000;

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
  static Expr _numeral(int n) => _numeralOf(BigInt.from(n));

  /// The numeral [n] over ℕ, of any size: for polynomial coefficients and
  /// divisibility witnesses ([_polynomialTerm]), which `int` would
  /// truncate past 64 bits.
  static Expr _numeralOf(BigInt n) => mkApp(_c('OfNat.ofNat', [Level.zero]), [
    _c('Nat'),
    NatLit(n),
    App(_c('instOfNatNat'), NatLit(n)),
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
  ///
  /// [unfoldRecursive] is [_reify]'s: [_normalised] passes its own, so the
  /// proof sees the atoms the normal form was built over.
  Expr? _ringEq(TypeChecker tc, Expr a, Expr b, {bool unfoldRecursive = true}) {
    final atoms = <Expr>[];
    final lhs = _reify(
      tc,
      a,
      atoms,
      ring: true,
      unfoldRecursive: unfoldRecursive,
    );
    final rhs = _reify(
      tc,
      b,
      atoms,
      ring: true,
      unfoldRecursive: unfoldRecursive,
    );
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

  /// The comparisons over ℕ among [hyps]' facts: the equations (sides and
  /// proof), every one as `≤` facts (an equation both ways), and the fact
  /// each `≤` comes from (an equation's two are never combined with each
  /// other: their sum is trivial). For [_fromHypotheses] and
  /// [_contradiction].
  (List<(Expr, Expr, Expr)>, List<(Expr, Expr, Expr)>, List<int>)
  _comparisonFacts(TypeChecker tc, List<FVar> hyps) {
    final eqs = <(Expr, Expr, Expr)>[];
    final les = <(Expr, Expr, Expr)>[];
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
    return (eqs, les, sources);
  }

  /// [goal] from contradictory comparisons among [hyps] (`p = 1` and `p ≥
  /// 2`): `1 ≤ 0` from a linear combination of them ([_leFrom]), so
  /// `False` (`Nat.not_succ_le_zero`), so anything. Null when they are
  /// consistent (as far as [_leFrom] sees). One fact can be enough (`k <
  /// 0`, that is `k + 1 ≤ 0`, since 0.45.0). For [_close] at its top
  /// (which [_byImplications]'s branches call).
  Expr? _contradiction(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final (_, les, sources) = _comparisonFacts(tc, hyps);
    if (les.isEmpty) return null;
    final oneLeZero = _leFrom(tc, _numeral(1), _numeral(0), les, sources);
    if (oneLeZero == null) return null;
    final falsity = mkApp(_c('Nat.not_succ_le_zero'), [_numeral(0), oneLeZero]);
    return mkApp(_c('False.elim', [Level.zero]), [goal, falsity]);
  }

  /// The most equations [_closeBySubstitution] tries, the latest first.
  static const _maxSubstitutionEquations = 2;

  /// [goal] with a variable replaced by its value from an equation among
  /// [hyps] (`k = m`, either side a variable, of a type that is not a
  /// proposition), then closed by [_close] (one level down): `Eq.mpr
  /// (congrArg (λ x, goal[k := x]) h) proof`. What Lean's `subst` then a
  /// closer do; the hypotheses are left as they are. The latest
  /// [_maxSubstitutionEquations] equations, each way it changes the goal.
  /// For [_close], at the top.
  Expr? _closeBySubstitution(TypeChecker tc, Expr goal, List<FVar> hyps) {
    var tried = 0;
    for (final (proof, type) in _facts(tc, hyps).reversed) {
      if (tried >= _maxSubstitutionEquations) break;
      final (head, args) = appSpine(type);
      if (head is! Const || '${head.name}' != 'Eq' || args.length != 3) {
        continue;
      }
      final alpha = args[0];
      final (a, b) = (args[1], args[2]);
      if (a is! FVar && b is! FVar) continue;
      final Expr sort;
      try {
        sort = tc.whnf(tc.infer(alpha));
      } on KernelError {
        continue;
      }
      if (sort is! Sort || Level.isEquiv(sort.level, Level.zero)) continue;
      // Counted only when it changes the goal: an equation of a variable
      // the goal does not mention spends nothing.
      var changes = false;
      // `variable := value`, with `h : variable = value` (or its symm).
      for (final (variable, value, eq) in [
        if (a is FVar) (a, b, proof),
        if (b is FVar)
          (
            b,
            a,
            mkApp(Const(KName.parse('Eq.symm'), head.levels), [
              alpha,
              a,
              b,
              proof,
            ]),
          ),
      ]) {
        // The occurs check: `value` must not mention `variable`.
        if (_mentionsLocal(value, variable)) continue;
        final motiveBody = abstractOccurrences(goal, variable);
        final next = instantiate1(motiveBody, value);
        if (next == goal) continue;
        changes = true;
        // The substituted goal must be well typed: Lean's `subst` reverts
        // what depends on the variable, this does not (a proof `hi : i <
        // n` inside the goal stays at `n`).
        try {
          tc.infer(next);
        } on KernelError {
          continue;
        }
        final closed = _close(tc, next, hyps, 1);
        if (closed == null) continue;
        final motive = Lam(KName.parse('x'), alpha, motiveBody);
        final congr = mkApp(
          Const(KName.parse('congrArg'), [head.levels.single, _one.single]),
          [alpha, Sort(Level.zero), variable, value, motive, eq],
        );
        return mkApp(Const(KName.parse('Eq.mpr'), [Level.zero]), [
          goal,
          next,
          congr,
          closed,
        ]);
      }
      if (changes) tried++;
    }
    return null;
  }

  /// Whether [e] mentions the local [v] anywhere, projections and `let`s
  /// included (where [abstractOccurrences] does not look). For
  /// [_closeBySubstitution]'s occurs check.
  static bool _mentionsLocal(Expr e, FVar v) => switch (e) {
    FVar() => e == v,
    App(:final fn, :final arg) =>
      _mentionsLocal(fn, v) || _mentionsLocal(arg, v),
    Lam(:final type, :final body) || Pi(:final type, :final body) =>
      _mentionsLocal(type, v) || _mentionsLocal(body, v),
    Let(:final type, :final value, :final body) =>
      _mentionsLocal(type, v) ||
          _mentionsLocal(value, v) ||
          _mentionsLocal(body, v),
    Proj(:final of) => _mentionsLocal(of, v),
    _ => false,
  };

  /// The coefficients tried for each hypothesis.
  static const _coefficients = [1, 2, 3];

  /// A proof of [goal] from a linear combination of [hyps], or null. The
  /// last arithmetic closer of [_close], tried only when there are
  /// hypotheses; it dispatches to [_eqFrom] and [_leFrom].
  ///
  /// [shallow]: near the top of [_close] (depth ≤ 1). Only there the
  /// goal's subtractions get their facts and [_leFrom] falls back on the
  /// simplex (since 0.32.0): both cost kernel work per fact, which every
  /// `∃` witness and `∧`/`∨` branch deeper down would repeat.
  Expr? _fromHypotheses(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps, {
    bool shallow = false,
  }) {
    final shape = _comparison(tc, goal);
    if (shape == null) return null;
    final (isEq, l, r) = shape;
    final (eqs, les, sources) = _comparisonFacts(tc, hyps);
    // The goal's subtractions, `a - b + b = a` where `b ≤ a` follows
    // (since 0.32.0): each an equation, both ways a `≤`, its own source.
    var source = sources.fold(0, (a, b) => a > b ? a : b) + 1;
    for (final (fl, fr, p)
        in shallow
            ? _subtractionFacts(tc, goal, les, sources)
            : const <(Expr, Expr, Expr)>[]) {
      eqs.add((fl, fr, p));
      les.add((fl, fr, mkApp(_c('Nat.le_of_eq'), [fl, fr, p])));
      final symm = mkApp(_c('Eq.symm', _one), [_c('Nat'), fl, fr, p]);
      les.add((fr, fl, mkApp(_c('Nat.le_of_eq'), [fr, fl, symm])));
      sources.addAll([source, source]);
      source++;
    }
    // The goal's divisions, `b * (a / b) + a % b = a` and `a % b < b`
    // (since 0.33.0): as hypotheses are.
    for (final (p, type)
        in shallow ? _natDivisionFacts(tc, goal) : const <(Expr, Expr)>[]) {
      final c = _comparison(tc, type);
      if (c == null) continue;
      final (factEq, fl, fr) = c;
      if (factEq) {
        eqs.add((fl, fr, p));
        les.add((fl, fr, mkApp(_c('Nat.le_of_eq'), [fl, fr, p])));
        final symm = mkApp(_c('Eq.symm', _one), [_c('Nat'), fl, fr, p]);
        les.add((fr, fl, mkApp(_c('Nat.le_of_eq'), [fr, fl, symm])));
        sources.addAll([source, source]);
      } else {
        les.add((fl, fr, p));
        sources.add(source);
      }
      source++;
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
      final le = _leFrom(tc, l, r, les, sources, programme: shallow);
      final ge = le == null
          ? null
          : _leFrom(tc, r, l, les, sources, programme: shallow);
      if (le != null && ge != null) {
        return mkApp(_c('Nat.le_antisymm'), [l, r, le, ge]);
      }
      return null;
    }
    return _leFrom(tc, l, r, les, sources, programme: shallow) ??
        _leFromPolynomials(tc, l, r, les, sources) ??
        // By contradiction, tight over ℕ (since 0.33.0).
        (shallow ? _leByContradiction(tc, l, r, les, sources) : null);
  }

  // ===================================================================
  // Polynomial mode: `L ≤ R` from hypotheses when the sides are
  // polynomials (`(k + 5)^2 ≤ 2 · pow2(k + 4)` from `(k + 4)^2 ≤
  // pow2(k + 4)`). Each side is normalised to a sum of monomials over
  // shared atoms (the rewrite proved by ring normalisation), so the
  // monomials (`k * k`, `k`, `pow2(k + 4)`) are shared atoms of the linear
  // combination ([_leFrom]).

  /// `L ≤ R` from [les] with every side normalised to a polynomial, or
  /// null. The last resort of [_fromHypotheses] for inequalities.
  ///
  /// Recursive definitions unfold on the goal's sides only: an induction
  /// step's goal is one recursion step above its hypothesis
  /// (`pow2(k + 5)` against `pow2(k + 4)`), and unfolding both would leave
  /// them a step apart again.
  Expr? _leFromPolynomials(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(Expr, Expr, Expr)> les,
    List<int> sources,
  ) {
    final atoms = <Expr>[];
    final nl = _normalised(tc, l, atoms, unfoldRecursive: true);
    final nr = _normalised(tc, r, atoms, unfoldRecursive: true);
    if (nl == null || nr == null) return null;
    final normalLes = <(Expr, Expr, Expr)>[];
    final normalSources = <int>[];
    for (var i = 0; i < les.length; i++) {
      final (lo, hi, h) = les[i];
      final nlo = _normalised(tc, lo, atoms, unfoldRecursive: false);
      final nhi = _normalised(tc, hi, atoms, unfoldRecursive: false);
      if (nlo == null || nhi == null) continue;
      // nlo ≤ lo ≤ hi ≤ nhi
      normalLes.add((
        nlo.$1,
        nhi.$1,
        _leChain([
          (nlo.$1, lo, _leOfEq(nlo.$1, lo, _symm(lo, nlo.$1, nlo.$2))),
          (lo, hi, h),
          (hi, nhi.$1, _leOfEq(hi, nhi.$1, nhi.$2)),
        ]),
      ));
      normalSources.add(sources[i]);
    }
    if (normalLes.isEmpty) return null;
    final core = _leFrom(tc, nl.$1, nr.$1, normalLes, normalSources);
    if (core == null) return null;
    // l ≤ nl ≤ nr ≤ r
    return _leChain([
      (l, nl.$1, _leOfEq(l, nl.$1, nl.$2)),
      (nl.$1, nr.$1, core),
      (nr.$1, r, _leOfEq(nr.$1, r, _symm(r, nr.$1, nr.$2))),
    ]);
  }

  /// `a = b` gives `a ≤ b` (`Nat.le_of_eq`). For [_leFromPolynomials],
  /// turning normal-form rewrites into links of a `≤` chain.
  static Expr _leOfEq(Expr a, Expr b, Expr proof) =>
      mkApp(_c('Nat.le_of_eq'), [a, b, proof]);

  /// `a = b` gives `b = a`, over ℕ (`Eq.symm`). For [_leFromPolynomials]:
  /// a rewrite `x = normal form` read backwards.
  static Expr _symm(Expr a, Expr b, Expr proof) =>
      mkApp(_c('Eq.symm', _one), [_c('Nat'), a, b, proof]);

  /// `x₀ ≤ xₙ` from the links `(xᵢ, xᵢ₊₁, proof of xᵢ ≤ xᵢ₊₁)`, by
  /// `Nat.le_trans`. For [_leFromPolynomials]: moving a hypothesis, and
  /// the goal, between their original and normalised forms.
  static Expr _leChain(List<(Expr, Expr, Expr)> links) {
    var (from, to, proof) = links.first;
    for (final (_, next, p) in links.skip(1)) {
      proof = mkApp(_c('Nat.le_trans'), [from, to, next, proof, p]);
      to = next;
    }
    return proof;
  }

  /// [e]'s polynomial normal form over [atoms] (shared, growing), with a
  /// proof of `e = normal form` by ring normalisation; null when [e] is no
  /// polynomial or the proof fails. For [_leFromPolynomials].
  (Expr, Expr)? _normalised(
    TypeChecker tc,
    Expr e,
    List<Expr> atoms, {
    required bool unfoldRecursive,
  }) {
    final p = _polynomial(tc, e, atoms, unfoldRecursive);
    if (p == null) return null;
    final normal = _polynomialTerm(p, atoms);
    final proof = _ringEq(tc, e, normal, unfoldRecursive: unfoldRecursive);
    return proof == null ? null : (normal, proof);
  }

  // Polynomials (polynomial mode) are maps from a monomial's key (its
  // sorted atom indices, joined) to (those atom indices, its nonzero
  // coefficient); the empty key is the constant term.

  /// The constant polynomial [c] (empty for 0), for [_polynomial].
  static Map<String, (List<int>, BigInt)> _constant(BigInt c) => {
    if (c != BigInt.zero) '': (const <int>[], c),
  };

  /// [e] as a polynomial over [atoms] (which grows; atoms compared by
  /// definitional equality): `+`, `*`, powers with a literal exponent,
  /// `Nat.succ`, numerals, and the project's definitions unfolded
  /// (recursive ones only when [unfoldRecursive]). Anything else is an
  /// atom. The untrusted half of [_normalised]: the ring proof checks it.
  Map<String, (List<int>, BigInt)>? _polynomial(
    TypeChecker tc,
    Expr e,
    List<Expr> atoms,
    bool unfoldRecursive,
  ) {
    final beta = _betaHead(tc, e);
    if (!identical(beta, e)) {
      return _polynomial(tc, beta, atoms, unfoldRecursive);
    }
    Map<String, (List<int>, BigInt)>? go(Expr x) =>
        _polynomial(tc, x, atoms, unfoldRecursive);
    Map<String, (List<int>, BigInt)> atom(Expr x) {
      var i = atoms.indexWhere((a) => _defEqWithin(tc, a, x));
      if (i < 0) {
        atoms.add(x);
        i = atoms.length - 1;
      }
      return {
        '$i': ([i], BigInt.one),
      };
    }

    if (e is NatLit) return _constant(e.value);
    final (h, xs) = appSpine(e);
    if (h is! Const) return atom(e);
    final n = '${h.name}';
    // The constructor zero (an induction's base case is stated at it).
    if (n == 'Nat.zero' && xs.isEmpty) return _constant(BigInt.zero);
    if (n == 'OfNat.ofNat' && xs.length == 3 && xs[1] is NatLit) {
      return _constant((xs[1] as NatLit).value);
    }
    if ((n == 'HAdd.hAdd' || n == 'HMul.hMul') &&
        xs.length == 6 &&
        _isNat(xs[0])) {
      final a = go(xs[4]), b = go(xs[5]);
      if (a == null || b == null) return null;
      return n == 'HAdd.hAdd' ? _polyAdd(a, b) : _polyMul(a, b);
    }
    if (n == 'HPow.hPow' && xs.length == 6 && _isNat(xs[0])) {
      final ex = xs[5];
      final k = ex is NatLit
          ? ex.value
          : (appSpine(ex).$1 is Const &&
                    '${(appSpine(ex).$1 as Const).name}' == 'OfNat.ofNat' &&
                    appSpine(ex).$2.length == 3 &&
                    appSpine(ex).$2[1] is NatLit
                ? (appSpine(ex).$2[1] as NatLit).value
                : null);
      if (k != null && k <= BigInt.from(_maxExpandedExponent)) {
        final b = go(xs[4]);
        if (b == null) return null;
        Map<String, (List<int>, BigInt)>? p = _constant(BigInt.one);
        for (var i = 0; i < k.toInt() && p != null; i++) {
          p = _polyMul(p, b);
        }
        return p;
      }
      return atom(e);
    }
    if (n == 'Nat.succ' && xs.length == 1) {
      final a = go(xs[0]);
      return a == null ? null : _polyAdd(a, _constant(BigInt.one));
    }
    final d = env[h.name];
    if (d is DefinitionDecl && projectDefinitions.contains(h.name)) {
      final recursive = _isRecursive(d);
      if (!recursive || unfoldRecursive) {
        final unfolded = tc.whnfCore(
          mkApp(instantiateLevels(d.value, d.levelParams, h.levels), xs),
        );
        final computed = recursive ? _computeRecursor(tc, unfolded) : unfolded;
        final (ch, _) = appSpine(computed);
        if (ch is Const &&
            const {
              'HAdd.hAdd',
              'HMul.hMul',
              'HPow.hPow',
            }.contains('${ch.name}')) {
          // One step: below it, recursive occurrences stay atoms.
          return _polynomial(tc, computed, atoms, false);
        }
      }
    }
    return atom(e);
  }

  /// Whether the definition [d] is recursive, as its ProofLang definition
  /// says ([recursiveDefinitions]). Not from its compiled body: every
  /// `match` on an inductive type compiles to a recursor, recursive or
  /// not, and an unfolding may already have computed a step. For
  /// [_polynomial] and [_reify].
  bool _isRecursive(DefinitionDecl d) => recursiveDefinitions.contains(d.name);

  // ===================================================================
  // Substitution and divisibility over ℕ.
  //
  // - Substitution: an equation hypothesis `x = P` (x a variable) is
  //   rewritten into the goal (`Eq.mpr (congrArg (λ z, goal[z]) h)`), which
  //   linear combinations cannot do across products (`b * c` from
  //   `b = a * k`).
  // - Divisibility: `a ∣ b` is `∃ c, b = a * c` (Lean's `Nat.instDvd`). The
  //   witness c is found by polynomial division (`b / a`), or from a
  //   divisibility hypothesis `a ∣ b'`, eliminated to `b' = a * k`:
  //   `k + (b - b') / a` or `k * (b / b')`. The equation is then closed by
  //   any closer (ring normalisation, hypotheses, substitution); the
  //   search is untrusted, the kernel checks the result.

  /// A proof of the equation [goal] by ring normalisation after rewriting
  /// it with an equation hypothesis `x = P` (or `P = x`), x a variable not
  /// in P; null when none makes it a ring identity. A closer of [_close].
  Expr? _ringBySubstitution(TypeChecker tc, Expr goal, List<FVar> hyps) {
    final shape = _comparison(tc, goal);
    if (shape == null || !shape.$1) return null;
    for (final (proof, type) in _facts(tc, hyps)) {
      final h = _comparison(tc, type);
      if (h == null || !h.$1) continue;
      final (_, hl, hr) = h;
      for (final (x, p, xEqP) in [
        (hl, hr, proof),
        (hr, hl, _symm(hl, hr, proof)),
      ]) {
        if (x is! FVar || _mentions(p, x)) continue;
        final body = abstractFVars(goal, [x]);
        final rewritten = instantiate1(body, p);
        final shapeP = _comparison(tc, rewritten);
        if (shapeP == null) continue;
        // A ring identity, or (since 0.32.0) one by unfolding: `fib(0) = 0`
        // once `n = 0` is in, `fib(k + 2) = fib(k) + fib(k + 1)` once `n =
        // k + 2` is.
        final identity =
            _ringEq(tc, shapeP.$2, shapeP.$3) ??
            (shapeP.$1 && _defEqWithin(tc, shapeP.$2, shapeP.$3)
                ? mkApp(_c('Eq.refl', _one), [_c('Nat'), shapeP.$2])
                : null);
        if (identity == null) continue;
        // Eq.mpr (congrArg (λ z, goal[z]) (x = P)) identity : goal
        final motive = Lam(KName.parse('z'), _c('Nat'), body);
        final rewrite = mkApp(_c('congrArg', [_one.single, _one.single]), [
          _c('Nat'),
          Sort(Level.zero),
          x,
          p,
          motive,
          xEqP,
        ]);
        final proof = mkApp(_c('Eq.mpr', [Level.zero]), [
          goal,
          rewritten,
          rewrite,
          identity,
        ]);
        // Checked here: x in a dependent position makes the motive
        // ill-typed, and then another hypothesis or closer should get its
        // turn, not a proof the kernel would reject.
        try {
          tc.infer(proof);
        } on KernelError {
          continue;
        }
        return proof;
      }
    }
    return null;
  }

  /// Whether the free variable [x] occurs in [e]. For
  /// [_ringBySubstitution] (`x = P` rewrites only when x is not in P).
  static bool _mentions(Expr e, FVar x) =>
      e.hasFVar && abstractFVars(e, [x]) != e;

  /// `(a, b)` when [e] is `a ∣ b` over ℕ, else null. For [_divisibility],
  /// on the goal and the hypotheses.
  (Expr, Expr)? _dvdShape(TypeChecker tc, Expr e) {
    final (head, args) = appSpine(tc.whnfCore(e));
    if (head is! Const ||
        '${head.name}' != 'Dvd.dvd' ||
        args.length != 4 ||
        !_isNat(args[0])) {
      return null;
    }
    return (args[2], args[3]);
  }

  /// A proof of `a ∣ b` over ℕ (see the section comment), or null. A
  /// closer of [_close]; [depth] bounds the closers of its equations.
  Expr? _divisibility(TypeChecker tc, Expr goal, List<FVar> hyps, int depth) {
    final shape = _dvdShape(tc, goal);
    if (shape == null) return null;
    final (a, b) = shape;
    // The goal as `∃ c, b = a * c` (unfolding Dvd.dvd and the instance).
    final exists = tc.whnf(goal);
    final (eh, eargs) = appSpine(exists);
    if (eh is! Const || '${eh.name}' != 'Exists' || eargs.length != 2) {
      return null;
    }
    final predicate = eargs[1];
    if (predicate is! Lam) return null;
    // `∃ c, …` from the witness c, its equation closed in [facts].
    Expr? withWitness(Expr c, List<FVar> facts) {
      final equation = tc.whnfCore(instantiate1(predicate.body, c));
      final proof = _close(tc, equation, facts, depth + 1);
      if (proof == null) return null;
      return mkApp(Const(KName.parse('Exists.intro'), _one), [
        _c('Nat'),
        predicate,
        c,
        proof,
      ]);
    }

    final atoms = <Expr>[];
    final pa = _polynomial(tc, a, atoms, true);
    final pb = _polynomial(tc, b, atoms, true);
    if (pa == null || pb == null) return null;
    // 1. The quotient itself.
    final q = _polyDivide(pb, pa);
    if (q != null) {
      final p = withWitness(_polynomialTerm(q, atoms), hyps);
      if (p != null) return p;
    }
    // 2. From a hypothesis `a ∣ b'`: eliminated to `b' = a * k`.
    for (final (proof, type) in _facts(tc, hyps)) {
      final h = _dvdShape(tc, type);
      if (h == null || !_defEqWithin(tc, h.$1, a)) continue;
      final hExists = tc.whnf(type);
      final (hh, hargs) = appSpine(hExists);
      if (hh is! Const || '${hh.name}' != 'Exists' || hargs.length != 2) {
        continue;
      }
      final hPredicate = hargs[1];
      if (hPredicate is! Lam) continue;
      final k = tc.mkLocal(KName.parse('k'), _c('Nat'));
      final hk = tc.mkLocal(
        KName.parse('hk'),
        tc.whnfCore(instantiate1(hPredicate.body, k)),
      );
      final pb2 = _polynomial(tc, h.$2, atoms, true);
      if (pb2 == null) continue;
      final kAtom = _polynomial(tc, k, atoms, true)!;
      final candidates = [
        if (_polyDivide(_polySub(pb, pb2), pa) case final d?)
          _polyAdd(kAtom, d),
        if (_polyDivide(pb, pb2) case final r?) _polyMul(kAtom, r),
      ];
      for (final c in candidates) {
        if (c == null || c.values.any((t) => t.$2 < BigInt.zero)) continue;
        final inner = withWitness(_polynomialTerm(c, atoms), [...hyps, hk]);
        if (inner == null) continue;
        // Exists.elim h (λ k hk, ∃-intro …) : goal
        return mkApp(Const(KName.parse('Exists.elim'), _one), [
          _c('Nat'),
          hPredicate,
          goal,
          proof,
          tc.lamOver([k, hk], inner),
        ]);
      }
    }
    return null;
  }

  // ===================================================================
  // Case analysis on a remainder, for a divisibility `d ∣ e(n)` with d a
  // small numeral: `n = n % d + d · (n / d)` (`Nat.mod_add_div`) with
  // `n % d < d` (`Nat.mod_lt`). So it suffices to prove, for i = 0 … d,
  //   S_i : ∀ r, r + i < d → ∀ q, G(r + i + d·q)
  // where G is the goal at n. S_d holds vacuously (`r + d < d` is false);
  // S_i is `Nat.rec` on r: the zero case `G(i + d·q)`, a polynomial
  // divisibility the closers handle (`6 ∣ (6q+1)(6q+2)(6q+3)`), the
  // successor case S_{i+1}. Then S_0 at `n % d` and `n / d` is G(n),
  // transported along `Nat.mod_add_div`.

  /// The largest divisor [_byRemainders] splits on (one case per
  /// remainder).
  static const _maxRemainderCases = 12;

  /// A proof of a divisibility [goal] `d ∣ e`, d a numeral, by case
  /// analysis on the remainder of one of [fvars] modulo d (see the
  /// section comment), or null. The last strategy of [prove].
  Expr? _byRemainders(TypeChecker tc, Expr goal, List<FVar> fvars) {
    final shape = _dvdShape(tc, goal);
    if (shape == null) return null;
    final d = _literalOf(shape.$1);
    if (d == null || d < BigInt.two || d > BigInt.from(_maxRemainderCases)) {
      return null;
    }
    final dv = d.toInt();
    final nat = _c('Nat');
    for (final n in fvars) {
      if (!_isNat(tc.whnf(tc.localOf(n).type)) || !_mentions(goal, n)) {
        continue;
      }
      // A variable a hypothesis mentions is not split on: the cases are
      // closed against the hypotheses as they are, which speak of n, not
      // of i + d·q, so no case could use them.
      if (fvars.any((h) => _mentions(tc.localOf(h).type, n))) continue;
      // Each variable's split fails on its own (fuel, a deep reduction):
      // the next one is still tried.
      try {
        final body = abstractFVars(goal, [n]);
        // The goal G at m in place of n.
        Expr at(Expr m) => instantiate1(body, m);
        final dExpr = _numeral(dv);
        // S_i for i from d down to 0.
        Expr? s;
        for (var i = dv; i >= 0; i--) {
          final r = tc.mkLocal(KName.parse('r'), nat);
          final ri = _add(r, _numeral(i));
          final h = tc.mkLocal(
            KName.parse('h'),
            mkApp(_c('LT.lt', [Level.zero]), [nat, _c('instLTNat'), ri, dExpr]),
          );
          final q = tc.mkLocal(KName.parse('q'), nat);
          if (i == dv) {
            // Vacuous: r + d < d is refuted by d ≤ r + d.
            final refuted = mkApp(_c('absurd', [Level.zero]), [
              tc.localOf(h).type,
              tc.piOver([q], at(_add(ri, _mul(dExpr, q)))),
              h,
              mkApp(_c('Nat.not_lt_of_le'), [
                dExpr,
                ri,
                mkApp(_c('Nat.le_add_left'), [dExpr, r]),
              ]),
            ]);
            s = tc.lamOver([r, h], refuted);
            continue;
          }
          // The zero case: G(i + d·q), by the closers.
          final caseGoal = at(_add(_numeral(i), _mul(dExpr, q)));
          final caseProof = _close(tc, caseGoal, fvars);
          if (caseProof == null) {
            s = null;
            break;
          }
          // Nat.rec (λ r, r + i < d → ∀ q, G(r + i + d·q)) zero succ.
          final motiveR = tc.mkLocal(KName.parse('r'), nat);
          final motiveRi = _add(motiveR, _numeral(i));
          final motive = tc.lamOver(
            [motiveR],
            Pi(
              KName.parse('h'),
              mkApp(_c('LT.lt', [Level.zero]), [
                nat,
                _c('instLTNat'),
                motiveRi,
                dExpr,
              ]),
              // No lift under `h`: this body has no loose bound variables
              // (r is still a local, abstracted by lamOver below).
              tc.piOver([q], at(_add(motiveRi, _mul(dExpr, q)))),
            ),
          );
          final h0 = tc.mkLocal(
            KName.parse('h'),
            mkApp(_c('LT.lt', [Level.zero]), [
              nat,
              _c('instLTNat'),
              _numeral(i),
              dExpr,
            ]),
          );
          final zeroCase = tc.lamOver([h0, q], caseProof);
          // The successor case: S_{i+1} at r' (its hypothesis and goal are
          // the same up to computation, i being a numeral).
          final r1 = tc.mkLocal(KName.parse('r'), nat);
          final ih = tc.mkLocal(
            KName.parse('ih'),
            tc.whnfCore(App(motive, r1)),
          );
          final succCase = tc.lamOver([r1, ih], App(s!, r1));
          s = tc.lamOver(
            [r],
            mkApp(Const(KName.parse('Nat.rec'), [Level.zero]), [
              motive,
              zeroCase,
              succCase,
              r,
            ]),
          );
        }
        if (s == null) continue;
        // S_0 (n % d) (n % d < d) (n / d) : G(n % d + 0 + d · (n / d)), then
        // along `n % d + d · (n / d) = n`.
        // `n op d` over ℕ as Lean elaborates it: `HMod.hMod` with
        // `instHMod ℕ Nat.instMod` (the homogeneous instance's name is the
        // class's, from the operator's: `HMod.hMod` → `instHMod`).
        Expr natOp(String op, String inst) =>
            mkApp(_c(op, [Level.zero, Level.zero, Level.zero]), [
              nat,
              nat,
              nat,
              mkApp(_c('inst${op.split('.').first}', [Level.zero]), [
                nat,
                _c(inst),
              ]),
              n,
              dExpr,
            ]);
        final mod = natOp('HMod.hMod', 'Nat.instMod');
        final div = natOp('HDiv.hDiv', 'Nat.instDiv');
        final dPositive = _decide(
          tc,
          mkApp(_c('LT.lt', [Level.zero]), [
            nat,
            _c('instLTNat'),
            _numeral(0),
            dExpr,
          ]),
        );
        if (dPositive == null) return null;
        final atRemainder = mkApp(s, [
          mod,
          mkApp(_c('Nat.mod_lt'), [n, dExpr, dPositive]),
          div,
        ]);
        final motive = Lam(KName.parse('m'), nat, body);
        return mkApp(_c('Eq.mp', [Level.zero]), [
          at(_add(mod, _mul(dExpr, div))),
          goal,
          mkApp(_c('congrArg', [_one.single, _one.single]), [
            nat,
            Sort(Level.zero),
            _add(mod, _mul(dExpr, div)),
            n,
            motive,
            mkApp(_c('Nat.mod_add_div'), [n, dExpr]),
          ]),
          atRemainder,
        ]);
      } on KernelError {
        continue;
      } on StackOverflowError {
        continue;
      }
    }
    return null;
  }

  /// The value of the ℕ numeral [e] (a literal, or `OfNat.ofNat ℕ n _`),
  /// or null. For [_byRemainders]' divisor.
  static BigInt? _literalOf(Expr e) {
    if (e is NatLit) return e.value;
    final (h, xs) = appSpine(e);
    if (h is Const &&
        '${h.name}' == 'OfNat.ofNat' &&
        xs.length == 3 &&
        xs[1] is NatLit) {
      return (xs[1] as NatLit).value;
    }
    return null;
  }

  // ===================================================================
  // Library lemmas, applied by first-order matching: the lemma's
  // conclusion is matched against the goal (its variables as holes), then
  // each premise is closed by any closer, or matched against a hypothesis
  // (which also fills the variables the conclusion does not fix:
  // `Nat.dvd_trans`'s middle term). The kernel checks the application.

  /// The lemmas [_applyLemmas] tries: `Init`'s, then the ℝ facts of
  /// `NativeReal.lean` (Mathlib lemmas Lean instantiated at ℝ), which only
  /// the Mathlib snapshot has: a lemma the environment lacks is skipped.
  static const _lemmas = [
    'Nat.le_of_dvd',
    'Nat.dvd_trans',
    'Nat.dvd_add',
    'Nat.dvd_mul_right',
    'Nat.dvd_mul_left',
    'Nat.dvd_refl',
    'Nat.pos_of_ne_zero',
    // (In the Mathlib snapshot only, as the ℝ facts below.)
    'Nat.factorial_pos',
    'ProofLang.Native.Real.le_refl',
    'ProofLang.Native.Real.sq_nonneg',
    'ProofLang.Native.Real.mul_self_nonneg',
    'ProofLang.Native.Real.mul_nonneg',
    'ProofLang.Native.Real.add_nonneg',
    'ProofLang.Native.Real.mul_pos',
    'ProofLang.Native.Real.add_pos',
    'ProofLang.Native.Real.le_trans',
    'ProofLang.Native.Real.lt_trans',
    'ProofLang.Native.Real.lt_of_lt_of_le',
    'ProofLang.Native.Real.lt_of_le_of_lt',
    // `0 < a / b` (since 0.23.0): `positivity`'s rule for a quotient, its
    // premises by linear arithmetic.
    'ProofLang.Native.Real.div_pos',
    // `a ≤ c` from `max a b ≤ c` (since 0.25.0): a witness `max(N₁, N₂)`
    // bounds both (the ℕ facts of `NativeReal.lean`).
    'ProofLang.Native.Real.le_of_max_le_left',
    'ProofLang.Native.Real.le_of_max_le_right',
    // `N₁ ≤ max(N₁, N₂)` (since 0.26.0): a hypothesis applied at the
    // common index `max(N₁, N₂)`.
    'ProofLang.Native.Real.le_max_left',
    'ProofLang.Native.Real.le_max_right',
    // `a < min(b, c)` from both (since 0.27.0): a common `δ` is positive.
    'ProofLang.Native.Real.lt_min',
  ];

  /// A proof of [goal] by one of [_lemmas], or null. A closer of
  /// [_close]; [depth] bounds the closers of the premises.
  Expr? _applyLemmas(TypeChecker tc, Expr goal, List<FVar> hyps, int depth) {
    if (depth >= 3) return null;
    // `a ≥ b` and `a > b` as the lemmas state them, `b ≤ a` and `b < a`:
    // `GE.ge a b` unfolds to `LE.le b a`, so a proof of the one proves the
    // other (the kernel checks it by unfolding). The ℕ and ℤ closers flip
    // them in their own comparisons.
    final (rel, args) = appSpine(tc.whnfCore(goal));
    if (rel is Const && args.length == 4) {
      final flipped = switch ('${rel.name}') {
        'GE.ge' => 'LE.le',
        'GT.gt' => 'LT.lt',
        _ => null,
      };
      if (flipped != null) {
        goal = mkApp(Const(KName.parse(flipped), rel.levels), [
          args[0],
          args[1],
          args[3],
          args[2],
        ]);
      }
    }
    for (final name in _lemmas) {
      final p = _withinFuel(
        tc,
        _lemmaFuel,
        () => _applyLemma(tc, goal, hyps, depth, name),
      );
      if (p != null) return p;
    }
    return null;
  }

  /// The reduction budget of one lemma attempt ([_applyLemmas]): its
  /// premises' searches must not spend what the rest of the closer needs.
  static const _lemmaFuel = 2000000;

  /// [search] within at most [budget] reduction steps of [tc]'s (null
  /// when it runs out, or overflows the stack); the steps it spends are
  /// charged to [tc]. For [_applyLemmas].
  static T? _withinFuel<T>(TypeChecker tc, int budget, T? Function() search) {
    final saved = tc.fuel;
    final limit = saved < budget ? saved : budget;
    tc.fuel = limit;
    try {
      return search();
    } on KernelError {
      return null;
    } on StackOverflowError {
      return null;
    } finally {
      tc.fuel = saved - (limit - tc.fuel);
    }
  }

  /// [goal] by the lemma [name] (see the section comment), or null. For
  /// [_applyLemmas].
  Expr? _applyLemma(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps,
    int depth,
    String name,
  ) {
    final lemma = env[KName.parse(name)];
    if (lemma == null || lemma.levelParams.isNotEmpty) return null;
    return _applyFact(
      tc,
      goal,
      hyps,
      depth,
      Const(lemma.name, const []),
      lemma.type,
    );
  }

  /// [type] as `LE.le`/`LT.lt` when it is `GE.ge a b`/`GT.gt a b` (`b ≤ a`,
  /// `b < a`: what they unfold to), else null. For [_applyFact]'s premises
  /// matched against hypotheses, and as [_applyLemmas] flips a goal.
  static Expr? _flippedComparison(Expr type) {
    final (rel, args) = appSpine(type);
    if (rel is! Const || args.length != 4) return null;
    final flipped = switch ('${rel.name}') {
      'GE.ge' => 'LE.le',
      'GT.gt' => 'LT.lt',
      _ => null,
    };
    if (flipped == null) return null;
    return mkApp(Const(KName.parse(flipped), rel.levels), [
      args[0],
      args[1],
      args[3],
      args[2],
    ]);
  }

  /// A proof of [goal] by one of [hyps] applied (since 0.25.0): each fact
  /// whose type is a `Π` once project definitions at its head unfold
  /// (`hu : ConvergesTo(u, a)` is `∀ ε, ε > 0 → ∃ N, …`), its conclusion
  /// matched against the goal and its premises closed ([_applyFact]). What
  /// `apply h` does in Lean, as the generated Lean's portfolio tries it.
  /// Null when none applies. A closer of [_close], near the top only.
  Expr? _applyHypotheses(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps,
    int depth,
  ) {
    // One budget for the whole loop, and at most [_maxAppliedHypotheses]
    // tried (the latest, as the generated Lean's portfolio): the closers
    // after this one must keep the fuel they had before 0.25.0.
    return _withinFuel(tc, _appliedHypothesesFuel, () {
      var tried = 0;
      final goalHead = _comparisonHead(tc.whnfCore(goal));
      for (final (proof, type) in _facts(tc, hyps).reversed) {
        if (tried >= _maxAppliedHypotheses) break;
        var t = tc.whnfCore(type);
        for (var unfolded = 0; t is! Pi && unfolded < 4; unfolded++) {
          final next = _unfoldProjectHead(tc, t);
          if (next == null) break;
          t = next;
        }
        if (t is! Pi) continue;
        // A conclusion with another head cannot match the goal: skipped
        // before any fuel is spent on its premises.
        Expr conclusion = t;
        while (conclusion is Pi) {
          conclusion = conclusion.body;
        }
        final head = _comparisonHead(conclusion);
        if (head != null && goalHead != null && head != goalHead) continue;
        tried++;
        final factType = t;
        final applied = _withinFuel(
          tc,
          _lemmaFuel,
          () => _applyFact(tc, goal, hyps, depth, proof, factType),
        );
        if (applied != null) return applied;
      }
      return null;
    });
  }

  /// The most hypotheses [_applyHypotheses] tries on one goal (the latest
  /// first), as the generated Lean tries as many.
  static const _maxAppliedHypotheses = 8;

  /// The reduction budget of all of [_applyHypotheses]' attempts on one
  /// goal: two lemma attempts' worth, the rest left to the closers after.
  static const _appliedHypothesesFuel = 2 * _lemmaFuel;

  /// The name of [e]'s head constant, with `≥`/`>` read as `≤`/`<` (what
  /// they unfold to), or null when the head is not a constant. For
  /// [_applyHypotheses]' cheap test of a conclusion against the goal.
  static String? _comparisonHead(Expr e) {
    final (head, _) = appSpine(e);
    if (head is! Const) return null;
    return switch ('${head.name}') {
      'GE.ge' => 'LE.le',
      'GT.gt' => 'LT.lt',
      final n => n,
    };
  }

  /// [goal] by the fact [head] of type [factType] (`Π binders, conclusion`)
  /// applied: its conclusion matched against the goal (its binders as
  /// holes), each premise closed by [_close] or matched against a
  /// hypothesis. For [_applyLemma] (a library lemma) and
  /// [_applyHypotheses] (a hypothesis: `h₁ : ∀ n, n ≥ N₁ → |u n - a| < ε`).
  Expr? _applyFact(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps,
    int depth,
    Expr head,
    Expr factType,
  ) {
    // The binders as holes (locals), each type under the holes before it.
    final holes = <FVar>[];
    final premises = <bool>[];
    var type = factType;
    while (type is Pi) {
      final hole = tc.mkLocal(type.name, type.type);
      holes.add(hole);
      premises.add(_isProposition(tc, type.type));
      type = instantiate1(type.body, hole);
    }
    final assigned = <int, Expr>{};
    // Whether [pattern] (with holes) matches [term], filling holes.
    bool match(Expr pattern, Expr term) {
      if (pattern is FVar) {
        final i = holes.indexWhere((h) => h.id == pattern.id);
        if (i >= 0) {
          final known = assigned[i];
          if (known != null) return _defEqWithin(tc, known, term);
          assigned[i] = term;
          return true;
        }
      }
      final (ph, pa) = appSpine(pattern);
      final (th, ta) = appSpine(term);
      // The same head, a constant or a local that is no hole (`u m`
      // against `u n`, `u` a sequence in context): argument by argument.
      final sameHead = switch ((ph, th)) {
        (Const(name: final a), Const(name: final b)) => identical(a, b),
        (FVar(id: final a), FVar(id: final b)) =>
          a == b && holes.every((h) => h.id != a),
        _ => false,
      };
      if (sameHead && pa.isNotEmpty && pa.length == ta.length) {
        for (var k = 0; k < pa.length; k++) {
          if (!match(pa[k], ta[k])) return false;
        }
        return true;
      }
      // Under binders (an `∃`'s predicate `λ N, ∀ n, …`, a `∀` premise):
      // the binder types matched, then the bodies at one fresh local.
      if (_hasHole(pattern, holes)) {
        switch ((pattern, term)) {
          case (
                Lam(type: final pt, body: final pb),
                Lam(type: final tt, body: final tb),
              ) ||
              (
                Pi(type: final pt, body: final pb),
                Pi(type: final tt, body: final tb),
              ):
            if (!match(pt, tt)) return false;
            final x = tc.mkLocal(KName.parse('x'), tt);
            return match(instantiate1(pb, x), instantiate1(tb, x));
          default:
            break;
        }
      }
      return !_hasHole(pattern, holes) && _defEqWithin(tc, pattern, term);
    }

    // [e] with each filled hole replaced by its value (unfilled ones stay).
    Expr fill(Expr e) => instantiateRev(abstractFVars(e, holes), [
      for (var i = 0; i < holes.length; i++) assigned[i] ?? holes[i],
    ]);

    if (!match(type, tc.whnfCore(goal))) return null;
    final facts = _facts(tc, hyps);
    // The premises from the i-th on, with backtracking: a premise matched
    // against a hypothesis may fill holes the next premises depend on, so
    // a later failure retries the next matching hypothesis (an unrelated
    // `a ∣ x` must not block `Nat.dvd_trans` through `a ∣ b`, `b ∣ c`).
    bool solve(int i) {
      if (i == holes.length) return assigned.length == holes.length;
      // A variable: fixed by the conclusion, or by a premise below.
      if (!premises[i]) return solve(i + 1);
      final premise = fill(tc.localOf(holes[i]).type);
      if (!_hasHole(premise, holes)) {
        final proof = _close(tc, premise, hyps, depth + 1);
        if (proof != null) {
          assigned[i] = proof;
          if (solve(i + 1)) return true;
          assigned.remove(i);
        }
      }
      for (final (factProof, factType) in facts) {
        // The fact as stated, and as `≤`/`<` when it is a `≥`/`>` (`hn : n
        // ≥ max(N₁, N₂)` is `max(N₁, N₂) ≤ n`, which `le_of_max_le_left`
        // takes; the kernel accepts the proof at either by unfolding).
        for (final candidate in [factType, ?_flippedComparison(factType)]) {
          final saved = Map.of(assigned);
          if (match(premise, candidate)) {
            assigned[i] = factProof;
            if (solve(i + 1)) return true;
          }
          assigned
            ..clear()
            ..addAll(saved);
        }
      }
      return false;
    }

    if (!solve(0)) return null;
    final application = mkApp(head, [
      for (var i = 0; i < holes.length; i++) fill(assigned[i]!),
    ]);
    // The application must state the goal (a cheap check before the
    // kernel's).
    if (!_defEqWithin(tc, tc.infer(application), goal)) return null;
    return application;
  }

  /// Whether [e] mentions one of [holes]. For [_applyLemma].
  static bool _hasHole(Expr e, List<FVar> holes) =>
      e.hasFVar && holes.any((h) => _mentions(e, h));

  /// [a] − [b] as polynomials (coefficients may be negative): for
  /// [_divisibility]'s witness search, before [_polyDivide].
  static Map<String, (List<int>, BigInt)> _polySub(
    Map<String, (List<int>, BigInt)> a,
    Map<String, (List<int>, BigInt)> b,
  ) => _polyAdd(a, {
    for (final MapEntry(:key, :value) in b.entries) key: (value.$1, -value.$2),
  });

  /// [p] divided by [d] when [d] is a single monomial (a constant, an
  /// atom, a product) dividing every term of [p] exactly, with
  /// non-negative coefficients (a witness over ℕ); else null. For
  /// [_divisibility].
  static Map<String, (List<int>, BigInt)>? _polyDivide(
    Map<String, (List<int>, BigInt)> p,
    Map<String, (List<int>, BigInt)> d,
  ) {
    if (d.length != 1) return null;
    final (dm, dc) = d.values.single;
    if (dc <= BigInt.zero) return null;
    final out = <String, (List<int>, BigInt)>{};
    for (final (m, c) in p.values) {
      if (c < BigInt.zero || c % dc != BigInt.zero) return null;
      // m without dm (as multisets of atom indices).
      final rest = [...m];
      for (final i in dm) {
        if (!rest.remove(i)) return null;
      }
      out[rest.join(',')] = (rest, c ~/ dc);
    }
    return out;
  }

  /// The sum of two polynomials, for [_polynomial].
  static Map<String, (List<int>, BigInt)> _polyAdd(
    Map<String, (List<int>, BigInt)> a,
    Map<String, (List<int>, BigInt)> b,
  ) {
    final out = {...a};
    for (final MapEntry(:key, :value) in b.entries) {
      final c = (out[key]?.$2 ?? BigInt.zero) + value.$2;
      if (c == BigInt.zero) {
        out.remove(key);
      } else {
        out[key] = (value.$1, c);
      }
    }
    return out;
  }

  /// The most monomials, and the highest degree, a polynomial in
  /// polynomial mode may have: past them, [_polyMul] gives up (the side is
  /// then no polynomial). Expansion is plain Dart, which the kernel's
  /// reduction budget does not bound: `(a + … + f)^16` would otherwise
  /// stall the build.
  static const _maxMonomials = 200, _maxDegree = 12;

  /// The product of two polynomials, for [_polynomial]; null past
  /// [_maxMonomials] or [_maxDegree]. Products accumulate in one map.
  static Map<String, (List<int>, BigInt)>? _polyMul(
    Map<String, (List<int>, BigInt)> a,
    Map<String, (List<int>, BigInt)> b,
  ) {
    final out = <String, (List<int>, BigInt)>{};
    for (final (ma, ca) in a.values) {
      for (final (mb, cb) in b.values) {
        final m = [...ma, ...mb]..sort();
        if (m.length > _maxDegree) return null;
        final key = m.join(',');
        final c = (out[key]?.$2 ?? BigInt.zero) + ca * cb;
        if (c == BigInt.zero) {
          out.remove(key);
        } else {
          out[key] = (m, c);
        }
        if (out.length > _maxMonomials) return null;
      }
    }
    return out;
  }

  /// [p] as a term over [atoms]: monomials by decreasing degree, then by
  /// their atoms; each `c * (a₁ * … * aₖ)` (no `1 *`), summed left to
  /// right; the constant last; `0` for the zero polynomial. Canonical, so
  /// equal polynomials give equal terms, which the linear combination
  /// then treats as the same atoms.
  static Expr _polynomialTerm(
    Map<String, (List<int>, BigInt)> p,
    List<Expr> atoms,
  ) {
    final monomials = p.values.toList()
      ..sort((x, y) {
        final byDegree = y.$1.length.compareTo(x.$1.length);
        return byDegree != 0
            ? byDegree
            : x.$1.join(',').compareTo(y.$1.join(','));
      });
    Expr? sum;
    for (final (m, c) in monomials) {
      Expr? product;
      for (final i in m) {
        product = product == null ? atoms[i] : _mul(product, atoms[i]);
      }
      final Expr term = product == null
          ? _numeralOf(c)
          : c == BigInt.one
          ? product
          : _mul(_numeralOf(c), product);
      sum = sum == null ? term : _add(sum, term);
    }
    return sum ?? _numeral(0);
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
  ///
  /// With [programme] (since 0.32.0: [_fromHypotheses] near the top of
  /// [_close]), any number of facts, the coefficients by the simplex
  /// ([_leByProgramme]), when one or two do not suffice.
  Expr? _leFrom(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(Expr, Expr, Expr)> les,
    List<int> sources, {
    bool programme = false,
  }) {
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
    // Since 0.32.0: any number of facts, the coefficients by the simplex.
    return programme ? _leByProgramme(tc, l, r, les) : null;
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
  ///
  /// Recursive project definitions unfold only with [unfoldRecursive] (see
  /// [_leFromPolynomials]), and one step: what that step leaves is kept.
  Expr? _reify(
    TypeChecker tc,
    Expr e,
    List<Expr> atoms, {
    bool ring = false,
    bool unfoldRecursive = true,
  }) {
    final beta = _betaHead(tc, e);
    if (!identical(beta, e)) {
      return _reify(
        tc,
        beta,
        atoms,
        ring: ring,
        unfoldRecursive: unfoldRecursive,
      );
    }
    final prefix = ring ? '$_som.Expr' : '$_lin.Expr';
    Expr num(BigInt v) => App(_c('$prefix.num'), NatLit(v));
    Expr? go(Expr x) =>
        _reify(tc, x, atoms, ring: ring, unfoldRecursive: unfoldRecursive);
    Expr atom(Expr x) {
      var i = atoms.indexWhere((a) => _defEqWithin(tc, a, x));
      if (i < 0) {
        atoms.add(x);
        i = atoms.length - 1;
      }
      return App(_c('$prefix.var'), NatLit(BigInt.from(i)));
    }

    BigInt? literal(Expr x) {
      final (h, xs) = appSpine(x);
      if (x is NatLit) return x.value;
      // The constructor zero (an induction's base case is stated at it).
      if (h is Const && '${h.name}' == 'Nat.zero' && xs.isEmpty) {
        return BigInt.zero;
      }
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
      // A recursor application whose major premise computes to a
      // constructor (since 0.49.0): what a definition unfolded one step
      // leaves of its recursive call at a constructor (`size(succ(succ(x)))`
      // is `Ord.rec … (succ(x)) + 1`), computed on, so `size(x)` meets the
      // hypotheses' atom.
      // Only a project type's recursor at a constructor as written: ℕ's at
      // `k + 4` would unroll to `pow2(k)` and miss the hypothesis' atom
      // `pow2(k + 4)`, which the recursor application itself meets.
      final rec = env[h.name];
      bool atConstructor(RecursorDecl r) {
        if (xs.length <= r.majorIndex) return false;
        final (mh, _) = appSpine(xs[r.majorIndex]);
        return mh is Const && env[mh.name] is ConstructorDecl;
      }

      if (rec is RecursorDecl &&
          rec.all.isNotEmpty &&
          rec.all.every(projectInductives.contains) &&
          atConstructor(rec)) {
        final computed = _computeRecursor(tc, e);
        // Reduced only when the recursor is gone from the head (a major
        // that is no constructor leaves it there).
        final (ch, _) = appSpine(computed);
        if (ch is! Const || !identical(ch.name, h.name)) return go(computed);
      }
      // A project definition: reify what it unfolds to (`double(n)` is
      // `n + n`, `sum_to(k + 1)` is `sum_to(k) + (k + 1)`), when that is
      // arithmetic.
      final d = env[h.name];
      if (d is DefinitionDecl &&
          projectDefinitions.contains(h.name) &&
          (unfoldRecursive || !_isRecursive(d))) {
        var unfolded = tc.whnfCore(
          mkApp(instantiateLevels(d.value, d.levelParams, h.levels), xs),
        );
        unfolded = _computeRecursor(tc, unfolded);
        // A literal (since 0.48.0: `total(nil)` is `0`, an indexed
        // family's base case).
        final value = literal(unfolded);
        if (value != null) return num(value);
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

  /// [e] computed one recursor step further, when it is a recursor
  /// application whose major premise reduces to a constructor (`k + 1` to
  /// `Nat.succ k`, `mirror(node(…))` to `node(…)`): a recursive definition
  /// unfolds to a recursor, which `whnfCore` alone does not reduce on such
  /// a major. Otherwise [e] unchanged. Used by [_reify] on unfolded
  /// project definitions.
  Expr _computeRecursor(TypeChecker tc, Expr e) {
    final (head, args) = appSpine(e);
    if (head is! Const) return e;
    final rec = env[head.name];
    if (rec is! RecursorDecl || args.length <= rec.majorIndex) return e;
    final major = tc.whnf(args[rec.majorIndex]);
    return tc.whnfCore(
      mkApp(head, [
        ...args.take(rec.majorIndex),
        major,
        ...args.skip(rec.majorIndex + 1),
      ]),
    );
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
    // `b^(x + c)`, `c` a small numeral (since 0.32.0): `b^x * b * … * b`,
    // `c` factors, `b^x` an atom, so `2^(k + 2) = 4 * 2^k` (Fibonacci's
    // bound) shares the atom `2^k`. Bounded, unlike the successors below.
    final (add, addArgs) = appSpine(exponent);
    if (add is Const &&
        '${add.name}' == 'HAdd.hAdd' &&
        addArgs.length == 6 &&
        literal(addArgs[4]) == null) {
      final c = literal(addArgs[5]);
      if (c != null &&
          c > BigInt.one &&
          c <= BigInt.from(_maxExpandedExponent)) {
        // `b^x` read again (an atom only if it is none of these shapes):
        // `2^(k + 1 + 2)` is `4 · (2 · 2^k)`, as `2^(k + 1)` alone is `2 ·
        // 2^k`, so the two share the atom `2^k`. Each round peels a
        // syntactic `+ c`, and the successor below one step, so it ends.
        Expr? power = go(powerOf(addArgs[4]));
        for (var i = 0; i < c.toInt(); i++) {
          power = times(power);
        }
        return power;
      }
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
  ///
  /// [element] is the atoms' type: ℕ (`Nat`), or ℤ for [_intLinear]
  /// (`Int.Internal.Linear.Context` is `Lean.RArray Int`), with [zero]
  /// its filler for an empty context.
  Expr _context(List<Expr> atoms, {String element = 'Nat', Expr? zero}) {
    final rarray = KName.parse('Lean.RArray');
    if (atoms.isEmpty) {
      return mkApp(Const(rarray.str('leaf'), [Level.zero]), [
        _c(element),
        zero ?? NatLit(BigInt.zero),
      ]);
    }
    Expr build(int lo, int hi) {
      if (hi - lo == 1) {
        return mkApp(Const(rarray.str('leaf'), [Level.zero]), [
          _c(element),
          atoms[lo],
        ]);
      }
      final mid = (lo + hi) ~/ 2;
      return mkApp(Const(rarray.str('branch'), [Level.zero]), [
        _c(element),
        NatLit(BigInt.from(mid)),
        build(lo, mid),
        build(mid, hi),
      ]);
    }

    return build(0, atoms.length);
  }

  // ===================================================================
  // Linear arithmetic over ℤ, by reflection through Init's
  // `Int.Internal.Linear` (the engine of Lean's `grind`), which refutes:
  // `a ≤ b` holds when `b + 1 ≤ a` (that is, `b < a`) normalises to
  // `p ≤ 0` with p a positive constant (`norm_le`, then `le_unsat`); then
  // `Int.not_lt`. Hypotheses combine as over ℕ ([_leCombination]), scaled
  // by repeated addition (no sign side conditions), with Int's lemmas.

  static const _ilin = 'Int.Internal.Linear';
  static final _intName = KName.parse('Int');

  /// Whether [e] is the type `Int`. Guards the ℤ closers.
  bool _isInt(Expr e) => e is Const && identical(e.name, _intName);

  /// `a + b` and the numeral `n` over ℤ, as Lean elaborates them.
  static Expr _iAdd(Expr a, Expr b) =>
      mkApp(_c('HAdd.hAdd', [Level.zero, Level.zero, Level.zero]), [
        _c('Int'),
        _c('Int'),
        _c('Int'),
        mkApp(_c('instHAdd', [Level.zero]), [_c('Int'), _c('Int.instAdd')]),
        a,
        b,
      ]);
  static Expr _iNumeral(int n) => mkApp(_c('OfNat.ofNat', [Level.zero]), [
    _c('Int'),
    NatLit(BigInt.from(n)),
    App(_c('instOfNat'), NatLit(BigInt.from(n))),
  ]);

  /// `a ≤ b` and `a < b` over ℤ.
  static Expr _iLe(Expr a, Expr b) =>
      mkApp(_c('LE.le', [Level.zero]), [_c('Int'), _c('Int.instLEInt'), a, b]);
  static Expr _iLt(Expr a, Expr b) =>
      mkApp(_c('LT.lt', [Level.zero]), [_c('Int'), _c('Int.instLTInt'), a, b]);

  /// [goal] as a comparison over ℤ (see [_comparison]: `a < b` is
  /// `a + 1 ≤ b`, definitionally, as `Int.lt` is), or null. For
  /// [_intLinear], on goals and hypotheses.
  (bool, Expr, Expr)? _intComparison(TypeChecker tc, Expr goal) {
    final (head, args) = appSpine(tc.whnfCore(goal));
    if (head is! Const) return null;
    return switch ('${head.name}') {
      'Eq' when args.length == 3 && _isInt(args[0]) => (true, args[1], args[2]),
      'LE.le' when args.length == 4 && _isInt(args[0]) => (
        false,
        args[2],
        args[3],
      ),
      'GE.ge' when args.length == 4 && _isInt(args[0]) => (
        false,
        args[3],
        args[2],
      ),
      'LT.lt' when args.length == 4 && _isInt(args[0]) => (
        false,
        _iAdd(args[2], _iNumeral(1)),
        args[3],
      ),
      'GT.gt' when args.length == 4 && _isInt(args[0]) => (
        false,
        _iAdd(args[3], _iNumeral(1)),
        args[2],
      ),
      _ => null,
    };
  }

  /// A proof of an integer comparison [goal] by linear arithmetic, from
  /// [hyps] (combinations of one or two, as over ℕ) or none; an equation
  /// as `≤` both ways. A closer of [_close].
  ///
  /// Since 0.30.0 also from the facts of each `a / b` and `a % b` in the
  /// goal ([_intDivisionFacts]), or [divisionFacts] when the caller has
  /// them (`_intBoundedCases` and `_intNotEqual` call this repeatedly on
  /// one problem, and compute them once). They come before the hypotheses,
  /// so they are tried last ([_intLeFrom] tries the newest first, within a
  /// budget of combinations): the hypotheses' own combinations are not
  /// crowded out. Only the goal's: a `%` in a hypothesis alone does not
  /// add facts to every comparison.
  Expr? _intLinear(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps, {
    List<(Expr, Expr)>? divisionFacts,
  }) {
    final shape = _intComparison(tc, goal);
    if (shape == null) return null;
    final (isEq, l, r) = shape;
    final les = <(Expr, Expr, Expr)>[];
    final sources = <int>[];
    final facts = [
      ...divisionFacts ?? _intDivisionFacts(tc, [goal]),
      ..._facts(tc, hyps),
    ];
    for (var i = 0; i < facts.length; i++) {
      final (proof, type) = facts[i];
      final h = _intComparison(tc, type);
      if (h == null) continue;
      final (hEq, hl, hr) = h;
      if (hEq) {
        les.add((hl, hr, mkApp(_c('Int.le_of_eq'), [hl, hr, proof])));
        final symm = mkApp(_c('Eq.symm', _one), [_c('Int'), hl, hr, proof]);
        les.add((hr, hl, mkApp(_c('Int.le_of_eq'), [hr, hl, symm])));
        sources.addAll([i, i]);
      } else {
        les.add((hl, hr, proof));
        sources.add(i);
      }
    }
    if (!isEq) return _intLeFrom(tc, l, r, les, sources);
    final le = _intLeFrom(tc, l, r, les, sources);
    final ge = le == null ? null : _intLeFrom(tc, r, l, les, sources);
    if (le == null || ge == null) return null;
    return mkApp(_c('Int.le_antisymm'), [l, r, le, ge]);
  }

  /// `l ≤ r` over ℤ: valid by itself, or from a combination of one or two
  /// of [les] (as [_leFrom] over ℕ, newest facts first). For
  /// [_intLinear].
  Expr? _intLeFrom(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(Expr, Expr, Expr)> les,
    List<int> sources,
  ) {
    final direct = _intValidLe(tc, l, r);
    if (direct != null) return direct;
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
      final p = _intLeCombination(tc, l, r, pick);
      if (p != null) return p;
    }
    return null;
  }

  /// `l ≤ r` over ℤ from the weighted hypotheses [pick], as
  /// [_leCombination] over ℕ: each `lo ≤ hi` added to itself c times
  /// (`Int.add_le_add`), then `l + Sr ≤ r + Sl` checked by [_intValidLe],
  /// chained and cancelled. For [_intLeFrom].
  Expr? _intLeCombination(
    TypeChecker tc,
    Expr l,
    Expr r,
    List<(int, (Expr, Expr, Expr))> pick,
  ) {
    Expr? sumLo, sumHi, combined;
    void addLe(Expr lo, Expr hi, Expr proof) {
      if (sumLo == null) {
        (sumLo, sumHi, combined) = (lo, hi, proof);
        return;
      }
      combined = mkApp(_c('Int.add_le_add'), [
        sumLo!,
        sumHi!,
        lo,
        hi,
        combined!,
        proof,
      ]);
      sumLo = _iAdd(sumLo!, lo);
      sumHi = _iAdd(sumHi!, hi);
    }

    for (final (c, (lo, hi, proof)) in pick) {
      for (var k = 0; k < c; k++) {
        addLe(lo, hi, proof);
      }
    }
    final left = _iAdd(l, sumHi!);
    final key = _intValidLe(tc, left, _iAdd(r, sumLo!));
    if (key == null) return null;
    final step = mkApp(_c('Int.add_le_add'), [
      r,
      r,
      sumLo!,
      sumHi!,
      App(_c('Int.le_refl'), r),
      combined!,
    ]);
    final chained = mkApp(_c('Int.le_trans'), [
      left,
      _iAdd(r, sumLo!),
      _iAdd(r, sumHi!),
      key,
      step,
    ]);
    return mkApp(_c('Int.le_of_add_le_add_right'), [l, sumHi!, r, chained]);
  }

  /// A proof of `a ≤ b` over ℤ by linear arithmetic alone, or null: the
  /// refutation of `b < a` (see the section comment). For [_intLeFrom]
  /// and [_intLeCombination].
  Expr? _intValidLe(TypeChecker tc, Expr a, Expr b) {
    final atoms = <Expr>[];
    final lhs = _intReify(tc, _iAdd(b, _iNumeral(1)), atoms);
    final rhs = _intReify(tc, a, atoms);
    if (lhs == null || rhs == null) return null;
    final ctx = _context(atoms, element: 'Int', zero: _iNumeral(0));
    // The normal form the certificate is checked against, computed by the
    // kernel: `(lhs - rhs).norm`.
    final p = _normalForm(
      tc,
      App(_c('$_ilin.Expr.norm'), mkApp(_c('$_ilin.Expr.sub'), [lhs, rhs])),
    );
    final unsat = tc.whnf(App(_c('$_ilin.Poly.isUnsatLe'), p));
    if (unsat is! Const || '${unsat.name}' != 'Bool.true') return null;
    // λ (h : b < a), le_unsat ctx p rfl (Eq.mp (norm_le ctx lhs rhs p rfl) h)
    final denoted = _iLe(
      mkApp(_c('$_ilin.Expr.denote'), [ctx, lhs]),
      mkApp(_c('$_ilin.Expr.denote'), [ctx, rhs]),
    );
    final normal = _iLe(
      mkApp(_c("$_ilin.Poly.denote'"), [ctx, p]),
      _iNumeral(0),
    );
    final normEq = mkApp(_c('$_ilin.norm_le'), [ctx, lhs, rhs, p, _rflTrue]);
    final refuted = mkApp(_c('$_ilin.le_unsat'), [
      ctx,
      p,
      _rflTrue,
      mkApp(_c('Eq.mp', [Level.zero]), [denoted, normal, normEq, BVar(0)]),
    ]);
    final notLt = Lam(KName.parse('h'), _iLt(b, a), refuted);
    return mkApp(_c('Iff.mp'), [
      App(_c('Not'), _iLt(b, a)),
      _iLe(a, b),
      mkApp(_c('Int.not_lt'), [b, a]),
      notLt,
    ]);
  }

  /// The full normal form of the closed constructor term [e] (a `Poly`,
  /// with its `Int` coefficients): its weak head normal form, with the
  /// arguments of each constructor normalised in turn. For
  /// [_intValidLe], whose certificate takes the polynomial itself.
  Expr _normalForm(TypeChecker tc, Expr e) {
    final w = tc.whnf(e);
    final (head, args) = appSpine(w);
    if (head is! Const || env[head.name] is! ConstructorDecl) return w;
    return mkApp(head, [for (final a in args) _normalForm(tc, a)]);
  }

  /// [e] as an `Int.Internal.Linear.Expr` over [atoms] (shared, growing;
  /// compared by bounded definitional equality): numerals, `+`, `-`,
  /// negation, and products with a numeral; anything else is an atom.
  /// For [_intValidLe].
  Expr? _intReify(TypeChecker tc, Expr e, List<Expr> atoms) {
    final beta = _betaHead(tc, e);
    if (!identical(beta, e)) return _intReify(tc, beta, atoms);
    Expr num(BigInt k) => App(_c('$_ilin.Expr.num'), _intLiteral(k));
    Expr atom(Expr x) {
      var i = atoms.indexWhere((a) => _defEqWithin(tc, a, x));
      if (i < 0) {
        atoms.add(x);
        i = atoms.length - 1;
      }
      return App(_c('$_ilin.Expr.var'), NatLit(BigInt.from(i)));
    }

    final k = _intValue(e);
    if (k != null) return num(k);
    final (h, xs) = appSpine(e);
    if (h is! Const) return atom(e);
    switch ('${h.name}') {
      case 'HAdd.hAdd' || 'HSub.hSub' when xs.length == 6 && _isInt(xs[0]):
        final a = _intReify(tc, xs[4], atoms), b = _intReify(tc, xs[5], atoms);
        if (a == null || b == null) return null;
        final op = '${h.name}' == 'HAdd.hAdd' ? 'add' : 'sub';
        return mkApp(_c('$_ilin.Expr.$op'), [a, b]);
      case 'Neg.neg' when xs.length == 3 && _isInt(xs[0]):
        final a = _intReify(tc, xs[2], atoms);
        return a == null ? null : App(_c('$_ilin.Expr.neg'), a);
      case 'HMul.hMul' when xs.length == 6 && _isInt(xs[0]):
        final kl = _intValue(xs[4]), kr = _intValue(xs[5]);
        if (kl != null) {
          final b = _intReify(tc, xs[5], atoms);
          return b == null
              ? null
              : mkApp(_c('$_ilin.Expr.mulL'), [_intLiteral(kl), b]);
        }
        if (kr != null) {
          final a = _intReify(tc, xs[4], atoms);
          return a == null
              ? null
              : mkApp(_c('$_ilin.Expr.mulR'), [a, _intLiteral(kr)]);
        }
    }
    return atom(e);
  }

  /// The value of the integer numeral [e] (`OfNat.ofNat ℤ n _`, its
  /// negation, `Int.ofNat n`, `Int.negSucc n`), or null. For [_intReify].
  static BigInt? _intValue(Expr e) {
    final (h, xs) = appSpine(e);
    if (h is! Const) return null;
    switch ('${h.name}') {
      case 'OfNat.ofNat' when xs.length == 3 && xs[1] is NatLit:
        return (xs[1] as NatLit).value;
      case 'Int.ofNat' when xs.length == 1 && xs[0] is NatLit:
        return (xs[0] as NatLit).value;
      case 'Int.negSucc' when xs.length == 1 && xs[0] is NatLit:
        return -(xs[0] as NatLit).value - BigInt.one;
      case 'Neg.neg' when xs.length == 3:
        final v = _intValue(xs[2]);
        return v == null ? null : -v;
    }
    return null;
  }

  /// The integer [k] as a kernel term (`Int.ofNat n`, or `Int.negSucc n`
  /// for −(n + 1)): a coefficient of [_intReify]'s expressions.
  static Expr _intLiteral(BigInt k) => k >= BigInt.zero
      ? App(_c('Int.ofNat'), NatLit(k))
      : App(_c('Int.negSucc'), NatLit(-k - BigInt.one));

  // ===================================================================
  // Commutative-ring normalisation over ℤ, by reflection through `grind`'s
  // ring engine (`Lean.Grind.CommRing`, in `Init`). Both sides are reified
  // as `CommRing.Expr`s over atoms; Init's `Expr.eq_of_toPoly_eq` says
  // equal normal forms (`e₁.toPoly == e₂.toPoly`, which the kernel
  // evaluates) give the equation `e₁.denote = e₂.denote`.
  //
  // `(x + y)^2 = x^2 + 2xy + y^2` over ℤ, which linear arithmetic cannot.

  /// The namespace of `grind`'s ring engine, for [_intRing] and
  /// [_ringReify]'s constants.
  static const _cring = 'Lean.Grind.CommRing';

  /// A proof of an equation over ℤ by ring normalisation, or null. A
  /// closer of [_close], after the linear ones. Since 0.31.0 also with
  /// powers `x ^ (e + 1)` rewritten to `x ^ e * x` first
  /// ([_intRingByPowSucc]), as an induction's `succ` case has them.
  Expr? _intRing(TypeChecker tc, Expr goal) =>
      _intRingDirect(tc, goal) ?? _intRingByPowSucc(tc, goal);

  /// [_intRing] without rewriting: the two sides reified and compared.
  Expr? _intRingDirect(TypeChecker tc, Expr goal) {
    final (h, xs) = appSpine(tc.whnfCore(goal));
    if (h is! Const || '${h.name}' != 'Eq' || xs.length != 3) return null;
    if (!_isInt(xs[0])) return null;
    final atoms = <Expr>[];
    final lhs = _ringReify(tc, xs[1], atoms);
    final rhs = _ringReify(tc, xs[2], atoms);
    if (lhs == null || rhs == null) return null;
    final ctx = _context(atoms, element: 'Int', zero: _intLiteral(BigInt.zero));
    final integer = _c('Int');
    final inst = _c('Lean.Grind.instCommRingInt');
    final ring = mkApp(_c('$_cring.toRing', [Level.zero]), [integer, inst]);
    Expr exprDenote(Expr e) =>
        mkApp(_c('$_cring.Expr.denote', [Level.zero]), [integer, ring, ctx, e]);
    // `Expr.eq_of_toPoly_eq ctx e₁ e₂ (rfl : (e₁.toPoly == e₂.toPoly) =
    // true)`: the normal forms compared as a `Bool`, which the kernel
    // evaluates outright. (Comparing the two `toPoly` calls by definitional
    // equality unfolds them lazily, side against side, and overflowed the
    // stack on `a * k * m = a * (k * m)`; ℝ's `ring_eq` does the same.)
    final lemma = mkApp(_c('$_cring.Expr.eq_of_toPoly_eq', [Level.zero]), [
      integer,
      inst,
      ctx,
      lhs,
      rhs,
    ]);
    final premise = tc.whnf(tc.infer(lemma, inferOnly: true));
    if (premise is! Pi) return null;
    final (_, sides) = appSpine(premise.type);
    if (sides.length != 3) return null;
    // Bounded, as a failing comparison is a common outcome.
    final equal = _withinFuel(tc, _heuristicFuel, () => tc.whnf(sides[1]));
    if (equal is! Const || '${equal.name}' != 'Bool.true') return null;
    // The denotations must be the goal's sides.
    if (!_defEqWithin(tc, exprDenote(lhs), xs[1]) ||
        !_defEqWithin(tc, exprDenote(rhs), xs[2])) {
      return null;
    }
    final proof = App(lemma, _rflTrue);
    // The proof states `e₁.denote = e₂.denote`; the goal is that by
    // definitional unfolding (checked by the kernel when it checks the
    // proof against the goal).
    return proof;
  }

  /// [e] as a `Lean.Grind.CommRing.Expr` over [atoms] (shared, growing;
  /// compared by bounded definitional equality): integer numerals, `+`,
  /// `-`, `*`, negation and powers by a natural numeral; anything else is
  /// an atom. For [_intRing].
  Expr? _ringReify(TypeChecker tc, Expr e, List<Expr> atoms) {
    final beta = _betaHead(tc, e);
    if (!identical(beta, e)) return _ringReify(tc, beta, atoms);
    Expr atom(Expr x) {
      var i = atoms.indexWhere((a) => _defEqWithin(tc, a, x));
      if (i < 0) {
        atoms.add(x);
        i = atoms.length - 1;
      }
      return App(_c('$_cring.Expr.var'), NatLit(BigInt.from(i)));
    }

    final k = _intValue(e);
    if (k != null) return App(_c('$_cring.Expr.num'), _intLiteral(k));
    final (h, xs) = appSpine(e);
    if (h is! Const) return atom(e);
    Expr? both(String ctor) {
      final a = _ringReify(tc, xs[4], atoms), b = _ringReify(tc, xs[5], atoms);
      if (a == null || b == null) return null;
      return mkApp(_c('$_cring.Expr.$ctor'), [a, b]);
    }

    switch ('${h.name}') {
      case 'HAdd.hAdd' when xs.length == 6 && _isInt(xs[0]):
        return both('add');
      case 'HSub.hSub' when xs.length == 6 && _isInt(xs[0]):
        return both('sub');
      case 'HMul.hMul' when xs.length == 6 && _isInt(xs[0]):
        return both('mul');
      case 'Neg.neg' when xs.length == 3 && _isInt(xs[0]):
        final a = _ringReify(tc, xs[2], atoms);
        return a == null ? null : App(_c('$_cring.Expr.neg'), a);
      // `x ^ k` with ℤ base and a natural numeral exponent.
      case 'HPow.hPow' when xs.length == 6 && _isInt(xs[0]) && _isNat(xs[1]):
        final n = _literalOf(xs[5]);
        if (n == null) return atom(e);
        final a = _ringReify(tc, xs[4], atoms);
        return a == null ? null : mkApp(_c('$_cring.Expr.pow'), [a, NatLit(n)]);
    }
    return atom(e);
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
      case 'Eq' when args.length == 3 && _isInt(args[0]):
        return mkApp(_c('Int.decEq'), [args[1], args[2]]);
      case 'Dvd.dvd' when args.length == 4 && _isNat(args[0]):
        return mkApp(_c('Nat.decidable_dvd'), [args[2], args[3]]);
      case 'LE.le' when args.length == 4 && _isInt(args[0]):
        return mkApp(_c('Int.decLe'), [args[2], args[3]]);
      case 'LT.lt' when args.length == 4 && _isInt(args[0]):
        return mkApp(_c('Int.decLt'), [args[2], args[3]]);
      case 'Ne' when args.length == 3 && (_isNat(args[0]) || _isInt(args[0])):
        final eq = mkApp(_c('Eq', _one), args);
        return mkApp(_c('instDecidableNot'), [
          eq,
          mkApp(_c(_isNat(args[0]) ? 'instDecidableEqNat' : 'Int.decEq'), [
            args[1],
            args[2],
          ]),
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
      // Reducing the type is part of the attempt: a failure there (fuel,
      // a deep recursion) skips this variable only.
      Expr? type;
      final proof = _attempt(() {
        type = tc.whnf(tc.localOf(fvars[i]).type);
        if (_isNat(type!)) return _inductionOn(tc, goal, fvars, i);
        return _inductionOnInductive(tc, goal, fvars, i, type!);
      });
      if (proof != null) return proof;
      // As Lean's `induction` (since 0.48.0): only what depends on the
      // variable generalized, the rest fixed facts, so a hypothesis keeps
      // the form its premise is given in. An attempt of its own: the first
      // may have ended in a kernel error (fuel).
      final fixed = type == null || _isNat(type!)
          ? null
          : _attempt(
              () => _inductionOnInductive(
                tc,
                goal,
                fvars,
                i,
                type!,
                generalizeAll: false,
              ),
            );
      if (fixed != null) return fixed;
    }
    return null;
  }

  /// Induction on `fvars[i]`, of the inductive type [type] (`T params
  /// indices`, not mutual), through `T.rec`: one case per constructor,
  /// under its fields, with an induction hypothesis per recursive field.
  /// For [_induction]; null when [type] is not such a type or a case does
  /// not close. As for ℕ, the binders before the variable stay facts.
  ///
  /// An indexed family (`v : Vec α n`, `h : Even n`, since 0.48.0) needs
  /// its indices to be distinct variables bound before it: the motive
  /// generalizes them (`λ k (x : Vec α k), goal[n := k]`), each case
  /// takes its constructor's indices (`0`, `k + 1`), and each induction
  /// hypothesis its field's. An index that is not a variable (`Vec α 1`)
  /// would need the equation `k = 1` carried through the cases: no
  /// induction on such a value.
  ///
  /// [generalizeAll]: every binder after the variable goes into the motive
  /// (`∀ b, allBelow(t, b) → …`), a stronger hypothesis. Otherwise
  /// (since 0.48.0) only those that depend on the variable or its indices
  /// do, as Lean's `induction` reverts them. The others stay fixed facts,
  /// so the hypothesis is an implication (`allBelow(xs, b) → total(xs) ≤
  /// k * b`), which each case then uses by modus ponens
  /// ([_byImplications]).
  Expr? _inductionOnInductive(
    TypeChecker tc,
    Expr goal,
    List<FVar> fvars,
    int i,
    Expr type, {
    bool generalizeAll = true,
  }) {
    final (head, args) = appSpine(type);
    if (head is! Const) return null;
    final ind = env[head.name];
    final rec = env[head.name.str('rec')];
    if (ind is! InductiveDecl ||
        rec is! RecursorDecl ||
        ind.all.length != 1 ||
        // Nested types (auxiliary types' motives and minors) need a
        // recursor application this one-motive construction does not
        // build. (Reflexive ones, since 0.49.0, take function-valued
        // hypotheses.)
        ind.numNested != 0 ||
        args.length != ind.numParams + ind.numIndices) {
      return null;
    }
    final params = args.sublist(0, ind.numParams);
    final x = fvars[i];
    final indices = _generalizableIndices(
      args.sublist(ind.numParams),
      params,
      fvars.sublist(0, i),
    );
    if (indices == null) return null;
    final earlier = <FVar>[];
    // The binders between the first index and the variable that mention an
    // index (`w : Vec α n` before `v : Vec α n`), or such a binder: the
    // motive abstracts the indices, so where the goal (or a binder after
    // the variable) uses one, it goes into the motive too (reverted, as
    // Lean's `induction` does), else the motive would be ill-typed
    // (`length(w)` at the index `k`). One nothing uses stays a fact, true
    // of the indices as they are: reverting it would only weaken the
    // induction hypothesis to `∀ w, …`.
    final firstIndex = indices.isEmpty
        ? i
        : indices.map(fvars.indexOf).reduce((a, b) => a < b ? a : b);
    final candidates = <FVar>[];
    for (var j = firstIndex + 1; j < i; j++) {
      final v = fvars[j];
      if (indices.contains(v)) continue;
      final t = tc.localOf(v).type;
      if ([...indices, ...candidates].any((g) => _mentionsLocal(t, g))) {
        candidates.add(v);
      }
    }
    // Those the goal or a later binder uses, and (transitively) those
    // their types use.
    final users = [goal, for (final v in fvars.skip(i + 1)) tc.localOf(v).type];
    final kept = <FVar>{};
    for (var changed = true; changed;) {
      changed = false;
      for (final c in candidates) {
        if (kept.contains(c)) continue;
        if ([
          ...users,
          for (final k in kept) tc.localOf(k).type,
        ].any((e) => _mentionsLocal(e, c))) {
          kept.add(c);
          changed = true;
        }
      }
    }
    final reverted = [
      for (final c in candidates)
        if (kept.contains(c)) c,
    ];
    for (var j = 0; j < i; j++) {
      if (!kept.contains(fvars[j])) earlier.add(fvars[j]);
    }
    // The type's parameters stay outside the motive.
    if (params.any((p) => reverted.any((r) => _mentionsLocal(p, r)))) {
      return null;
    }
    final later = <FVar>[];
    // The binders after the variable that depend on it, its indices, or
    // (transitively) on such a binder are generalized; with
    // [generalizeAll], all of them.
    final generalized = [...indices, ...reverted, x];
    for (final v in fvars.sublist(i + 1)) {
      final t = tc.localOf(v).type;
      if (generalizeAll || generalized.any((g) => _mentionsLocal(t, g))) {
        later.add(v);
        generalized.add(v);
      } else {
        earlier.add(v);
      }
    }
    // The fixed attempt only when it differs from the full one, and has a
    // dependent binder to turn into an implication's premise.
    if (!generalizeAll &&
        (later.isEmpty || later.length == fvars.length - i - 1)) {
      return null;
    }
    final motiveBody = abstractFVars(tc.piOver([...reverted, ...later], goal), [
      ...indices,
      x,
    ]);
    // `λ k₁ … kₘ (x : T params k₁ … kₘ), body`: each binder's type is the
    // variable's own, abstracted over the indices before it.
    Expr motive = Lam(
      KName.parse('x'),
      abstractFVars(type, indices),
      motiveBody,
    );
    for (var k = indices.length - 1; k >= 0; k--) {
      motive = Lam(
        KName.parse('k'),
        abstractFVars(tc.localOf(indices[k]).type, indices.sublist(0, k)),
        motive,
      );
    }
    // The motive at a constructor's (or a field's) indices and value.
    Expr motiveAt(List<Expr> at, Expr value) =>
        instantiateRev(motiveBody, [...at, value]);
    final minors = <Expr>[];
    for (final ctorName in ind.ctors) {
      final ctor = env[ctorName];
      if (ctor is! ConstructorDecl) return null;
      // The constructor's type at these parameters: its fields remain.
      var ctorType = instantiateLevels(
        ctor.type,
        ctor.levelParams,
        head.levels,
      );
      for (final p in params) {
        final w = tc.whnf(ctorType);
        if (w is! Pi) return null;
        ctorType = instantiate1(w.body, p);
      }
      final fields = <FVar>[];
      final ihs = <FVar>[];
      for (var f = 0; f < ctor.numFields; f++) {
        final w = tc.whnf(ctorType);
        if (w is! Pi) return null;
        final field = tc.mkLocal(w.name, w.type);
        fields.add(field);
        ctorType = instantiate1(w.body, field);
      }
      for (final field in fields) {
        // Recursive fields are the type itself as the constructor states
        // it: no δ-unfolding (`h : p ∣ m` of `Exists.intro` unfolds to an
        // `∃` too, and is no recursive field). A reflexive one (`f : ℕ →
        // Ord`, since 0.49.0) is a function into it: its hypothesis is
        // `∀ a, motive (f a)`.
        var fieldType = tc.whnfCore(tc.localOf(field).type);
        final ys = <FVar>[];
        while (fieldType is Pi) {
          final y = tc.mkLocal(fieldType.name, fieldType.type);
          ys.add(y);
          fieldType = tc.whnfCore(instantiate1(fieldType.body, y));
        }
        final (fh, fargs) = appSpine(fieldType);
        if (fh is Const && identical(fh.name, head.name)) {
          ihs.add(
            tc.mkLocal(
              KName.parse('ih'),
              tc.piOver(
                ys,
                motiveAt(fargs.sublist(ind.numParams), mkApp(field, ys)),
              ),
            ),
          );
        }
      }
      // What remains is the constructor's result, `T params indices`.
      final (_, resultArgs) = appSpine(tc.whnfCore(ctorType));
      if (resultArgs.length != args.length) return null;
      final value = mkApp(Const(ctorName, head.levels), [...params, ...fields]);
      // The fields that are proofs are facts of the case too (`h : x > 0`
      // of a constructor, the sides of an `∨` being split).
      final proofFields = [
        for (final field in fields)
          if (_isProposition(tc, tc.localOf(field).type)) field,
      ];
      final caseGoal = motiveAt(resultArgs.sublist(ind.numParams), value);
      final proof = _caseProof(tc, caseGoal, [
        ...earlier,
        ...proofFields,
        ...ihs,
        // Modus ponens when the hypothesis is an implication: binders went
        // into the motive (`finite(p) → finite(double(p))`).
      ], implications: reverted.isNotEmpty || later.isNotEmpty);
      if (proof == null) return null;
      minors.add(tc.lamOver([...fields, ...ihs], proof));
    }
    // Into `Prop`: the elimination level (when the type has one) is 0.
    final levels = [
      if (rec.levelParams.length == ind.levelParams.length + 1) Level.zero,
      ...head.levels,
    ];
    final application = mkApp(Const(rec.name, levels), [
      ...params,
      motive,
      ...minors,
      ...indices,
      x,
    ]);
    return mkApp(application, [...reverted, ...later]);
  }

  /// The indices [indexArgs] of an induction variable's type as the
  /// variables [_inductionOnInductive]'s motive generalizes: each one of
  /// [earlier], distinct, and not mentioned by the type's [params] (which
  /// stay as they are, outside the motive). Null otherwise, and for an
  /// index that is not a variable (`Vec α 1`, `Even (n + 2)`).
  static List<FVar>? _generalizableIndices(
    List<Expr> indexArgs,
    List<Expr> params,
    List<FVar> earlier,
  ) {
    final indices = <FVar>[];
    for (final a in indexArgs) {
      if (a is! FVar || indices.contains(a) || !earlier.contains(a)) {
        return null;
      }
      indices.add(a);
    }
    for (final p in params) {
      if (abstractFVars(p, indices) != p) return null;
    }
    return indices;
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
  /// or congruence `succ x = succ y` from a hypothesis `x = y`; with
  /// [implications], then also modus ponens ([_byImplications]: an
  /// induction hypothesis `A → B` whose premise the case has).
  Expr? _caseProof(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps, {
    bool implications = false,
  }) {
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
    if (implications) p ??= _byImplications(tc, g, all);
    return p == null ? null : tc.lamOver(local, p);
  }

  /// The deepest nesting of constructors [_congruence] descends.
  static const _maxCongruenceDepth = 3;

  /// A proof of `c(x₁ … xₙ) = c(y₁ … yₙ)` for a constructor `c` (once both
  /// sides compute to it; a positive literal is `Nat.succ` of its
  /// predecessor), field by field: each `xᵢ = yᵢ` by [_close] (so
  /// definitionally, from a hypothesis in [hyps], by arithmetic, or by
  /// congruence again), combined with `congr`. Used by [_caseProof] for
  /// induction cases, whose goal is typically a constructor around the
  /// induction hypotheses once both sides compute (`succ`, `node(…)`).
  Expr? _congruence(
    TypeChecker tc,
    Expr goal,
    List<FVar> hyps, [
    int depth = 0,
  ]) {
    if (depth >= _maxCongruenceDepth) return null;
    final (head, args) = appSpine(tc.whnfCore(goal));
    if (head is! Const || '${head.name}' != 'Eq' || args.length != 3) {
      return null;
    }
    (Const, List<Expr>)? ctorApp(Expr e) {
      var w = tc.whnf(e);
      if (w is NatLit && w.value > BigInt.zero) {
        w = App(_c('Nat.succ'), NatLit(w.value - BigInt.one));
      }
      final (h, xs) = appSpine(w);
      if (h is! Const || env[h.name] is! ConstructorDecl) return null;
      return (h, xs);
    }

    final left = ctorApp(args[1]), right = ctorApp(args[2]);
    if (left == null || right == null) return null;
    final (c, xs) = left;
    final (c2, ys) = right;
    final ctor = env[c.name] as ConstructorDecl;
    if (!identical(c.name, c2.name) || xs.length != ys.length) return null;
    final np = ctor.numParams;
    for (var p = 0; p < np; p++) {
      if (!_defEqWithin(tc, xs[p], ys[p])) return null;
    }
    // f = c params, then congr f_x f_y field by field:
    // acc : f xs₍..ᵢ₎ = f ys₍..ᵢ₎.
    var fx = mkApp(c, xs.take(np).toList());
    var fy = fx;
    var acc = mkApp(Const(KName.parse('Eq.refl'), [_sortOf(tc, fx)]), [
      tc.infer(fx),
      fx,
    ]);
    for (var i = np; i < xs.length; i++) {
      final fieldType = tc.infer(xs[i]);
      final fieldEq = mkApp(Const(KName.parse('Eq'), [_sortOf(tc, xs[i])]), [
        fieldType,
        xs[i],
        ys[i],
      ]);
      // Bounded, as in every search: a costly "no" falls through to the
      // closers (a hypothesis, arithmetic, congruence again).
      final p = _defEqWithin(tc, xs[i], ys[i])
          ? mkApp(Const(KName.parse('Eq.refl'), [_sortOf(tc, xs[i])]), [
              fieldType,
              xs[i],
            ])
          : _close(tc, fieldEq, hyps, 1) ??
                _congruence(tc, fieldEq, hyps, depth + 1);
      if (p == null) return null;
      // `congr` takes a non-dependent function type `α → β`.
      final fnType = tc.whnf(tc.infer(fx));
      if (fnType is! Pi || fnType.body.hasLooseBVars) return null;
      final beta = fnType.body;
      acc = mkApp(
        Const(KName.parse('congr'), [
          _sortOf(tc, xs[i]),
          _levelOfType(tc, beta),
        ]),
        [fieldType, beta, fx, fy, xs[i], ys[i], acc, p],
      );
      fx = App(fx, xs[i]);
      fy = App(fy, ys[i]);
    }
    return acc;
  }

  /// The level `u` of the sort of [e]'s type (`e : α : Sort u`): the
  /// universe argument of `Eq`, `Eq.refl` and `congr` at α. For
  /// [_congruence].
  Level _sortOf(TypeChecker tc, Expr e) => _levelOfType(tc, tc.infer(e));

  /// Whether [type] is a proposition (`type : Prop`); false when it cannot
  /// be typed. For [_inductionOnInductive], to offer a constructor's proof
  /// fields as facts, and [_applyLemma], to tell a lemma's premises from
  /// its variables.
  bool _isProposition(TypeChecker tc, Expr type) {
    try {
      final s = tc.whnf(tc.infer(type));
      return s is Sort && s.level is LZero;
    } on KernelError {
      return false;
    }
  }

  /// The level `u` of the type [type] (`type : Sort u`). For [_sortOf],
  /// and for the codomain level of `congr` in [_congruence].
  Level _levelOfType(TypeChecker tc, Expr type) {
    final s = tc.whnf(tc.infer(type));
    if (s is! Sort) throw KernelError('not a type');
    return s.level;
  }
}
