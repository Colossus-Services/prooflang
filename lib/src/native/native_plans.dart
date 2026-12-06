// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart' as ir;
import '../ir/ir_printer.dart';
import '../ir/ir_term.dart';
import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_type_checker.dart';
import '../lean/lean_names.dart';
import '../proof/proof_planner.dart';
import 'native_elaborator.dart';
import 'native_prover.dart';
import 'native_tactics.dart';

/// How [NotNative.tried] starts its goal line (`goal: h: a ≤ b ⊢ b < a`),
/// the first with `--explain`; the others are attempts. For
/// [NotNative.explanation] and [NativePlanProver.prove].
const _goalLine = 'goal: ';

/// How a step's location starts when it is a structured proof's closing
/// step (`the closing step (b < a)`): an enclosing claim prefixes its own
/// name to it ([NotNative.at]), as it is that claim's.
const _closingStep = 'the closing step';

/// Why a plan (or a part of it) is not proved natively: the message
/// `build --native` reports for the obligation.
final class NotNative implements Exception {
  final String reason;

  /// Where in a structured proof it failed (since 0.37.0): the innermost
  /// claim or closing step, with its statement (`claim h₂: u(n) ≤
  /// Sup(Values(u))`). Null for a proof without steps, or at the top.
  final String? step;

  /// What was tried there, with `--explain` (since 0.37.0): the prover's
  /// strategies, the lemmas `search` applied, the rewrites. Empty without
  /// it.
  final List<String> tried;

  const NotNative(this.reason, {this.step, this.tried = const []});

  /// [reason] located at the step [label] names ([statement] its claim),
  /// once: an enclosing step leaves an inner one's location as it is (the
  /// innermost is the one to fix). Except an inner proof's closing step,
  /// which the enclosing claim names: `claim outer, the closing step (…)`.
  NotNative at(String label, String Function() statement) {
    final inner = step;
    if (inner == null) {
      return NotNative(reason, step: '$label (${statement()})', tried: tried);
    }
    if (inner.startsWith(_closingStep) && label != _closingStep) {
      return NotNative(reason, step: '$label, $inner', tried: tried);
    }
    return this;
  }

  /// [reason] at its [step]: what the manifest records, whatever
  /// `--explain` says.
  String get located => step == null ? reason : '$step: $reason';

  /// The goal and the attempts, one indented line each (`  goal: …`, `
  /// tried: …`), or empty without `--explain`.
  List<String> get explanation => [
    for (final t in tried) t.startsWith(_goalLine) ? '  $t' : '  tried: $t',
  ];

  @override
  String toString() => [located, ...explanation].join('\n');
}

/// Proves an obligation's [ProofPlan] natively, as a closed proof of its
/// statement (the context as Πs over the goal), for `build --native`:
/// - a strategy (`automatic`, `induction`, …) by the [NativeProver];
/// - a `by:` block by [NativeTactics];
/// - a citation of an earlier theorem, by the prover applying it;
/// - **claims** ([StepsPlan]): each claim proved on its own, under the
///   context and the claims before it, then the conclusion under them
///   all; assembled as `λ ctx, (λ c₁, … conclusion) (proof₁ ctx)`;
/// - **a calculation** ([CalcPlan]): each link proved on its own, then
///   chained: `=` by `Eq.subst`, `≤`/`<` by the carrier's transitivity
///   (ℕ, ℤ, ℝ).
///
/// Nothing here is trusted: the assembled proof goes to the kernel with
/// the obligation's statement, like every native proof.
final class NativePlanProver {
  final NativeElaborator elaborator;
  final NativeProver prover;
  final KernelEnv env;

  /// The obligations already proved natively (Lean names), which a
  /// citation may use.
  final List<String> proved;

  /// The obligation's Lean name: `by:` blocks resolve names in its
  /// namespaces.
  final String leanName;

  /// The proofs (or why not) of mutual groups' cases (since 0.55.0), by
  /// how they are proved, theorem and constructor: every theorem of a
  /// group is the block recursor over all the group's cases, so a module's
  /// provers share this, and each case is proved once ([_mutualBlock]).
  final Map<String, Object> mutualCasesCache;

  NativePlanProver({
    required this.elaborator,
    required this.prover,
    required this.env,
    required this.proved,
    required this.leanName,
    Map<String, Object>? mutualCasesCache,
  }) : mutualCasesCache = mutualCasesCache ?? {};

  /// The tactics runner for this obligation, every one built here: with
  /// [fallback] (as [NativeTactics.fallback]) and the project's inductive
  /// types (since 0.34.0), the only ones whose `induction … with` it runs
  /// by their recursor (Lean may use another eliminator for Mathlib's).
  NativeTactics _tactics({bool fallback = true}) => NativeTactics(
    env,
    prover,
    fallback: fallback,
    projectInductives: elaborator.inductiveNames,
  );

  /// A closed proof of `Π context, goal` by [plan]; [NotNative] when it is
  /// not found natively.
  Expr prove(ProofPlan plan, List<IrContextEntry> context, IrTerm goal) {
    switch (plan) {
      case SorryPlan():
        throw const NotNative('no proof given');
      // A mutual theorem's block, with its group (since 0.55.0).
      case TacticPlan(:final text, :final mutual):
        // A mutual theorem's block, by its group (since 0.55.0); a block
        // that is no `match x with` (or a group that is not native) is run
        // as any other, as before.
        String? mutualReason;
        if (mutual != null) {
          try {
            return _mutualTactics(mutual, context, goal);
          } on NotNative catch (e) {
            mutualReason = e.reason;
          }
        }
        final statement = _statement(context, goal);
        final tactics = _tactics();
        final proof = tactics.prove(statement, context.length, text, leanName);
        if (proof == null) {
          throw NotNative(
            'a `by:` block not run natively '
            '(${tactics.lastFailure ?? 'not closed'})'
            '${mutualReason == null ? '' : '; as a mutual group: $mutualReason'}',
          );
        }
        return proof;
      case ReferencePlan(:final theorem):
        final name = LeanNames.declaration(theorem);
        if (!proved.contains(name)) {
          throw NotNative(
            'it cites ${theorem.qualified}, which was not proved natively',
          );
        }
        return _byProver(_statement(context, goal), cite: KName.parse(name));
      case StepsPlan():
        return _steps(plan, context, goal);
      case CalcPlan():
        return _calc(plan, context);
      case CasesPlan():
        return _cases(plan, context, goal);
      case SplitPlan():
        return _split(plan, context, goal);
      case InductionCasesPlan():
        return _inductionCases(plan, context, goal);
      case StrongInductionPlan():
        return _strongInduction(plan, context, goal);
      case ShapeCasesPlan():
        return _shapeCases(plan, context, goal);
      case StructuralInductionPlan():
        return _structuralInduction(plan, context, goal);
      case MutualInductionPlan():
        return _mutualInduction(plan, context, goal);
      case LemmaPlan(:final tactic, :final lemmas) when lemmas.isNotEmpty:
        // `strategy simplify(using = [l…])` / `rewrite(…)`: the lemmas
        // through the native tactics (`simp only [l…]`, `rw [l…]`), what
        // they leave to the prover; else the prover alone.
        final statement = _statement(context, goal);
        final names = [
          for (final l in lemmas)
            l.ref != null ? LeanNames.declaration(l.ref!) : l.leanName!,
        ];
        final text = tactic == LemmaTactic.simp
            ? 'simp only [${names.join(', ')}]'
            : 'rw [${names.join(', ')}]';
        final tactics = _tactics();
        final proof = tactics.prove(statement, context.length, text, leanName);
        if (proof != null) return proof;
        final byProver = prover.prove(statement, induction: true);
        if (byProver != null) return byProver;
        throw NotNative(
          'no native proof found (`$text`: '
          '${tactics.lastFailure ?? 'not closed'})',
        );
      default:
        // `automatic`, `simplify`, `rewrite`, `search`, `induction`: the
        // native closers, and induction as a last resort; over a class (an
        // instance parameter), the class portfolio after them.
        final statement = _statement(context, goal);
        // With `--explain`, this goal's attempts (the goal first, with the
        // hypotheses it was tried under): the prover's strategies on the
        // goal itself, then one line per lemma, rewrite or portfolio. What
        // those run inside (the prover on a lemma's premises) goes to a list
        // of its own, dropped: it would bury the lines that matter.
        final outer = prover.explanation;
        final tried = prover.explaining
            ? ['$_goalLine${const IrPrinter().sequent(context, goal)}']
            : null;
        void note(String line) => tried?.add(line);
        try {
          prover.explanation = tried;
          final proof = prover.prove(statement, induction: true);
          if (proof != null) return proof;
          // Nothing more from the prover: its calls on lemma premises and
          // rewritten goals would bury the lines below.
          prover.explanation = null;
          // `search`: the lemma index's offers, each cited (what Lean's
          // search finds by them, `totient_prime` for `Totient(p) = p - 1`).
          if (plan is SearchPlan) {
            final found =
                _searchLemmas(statement, context, plan.lemmas, note) ??
                _librarySearch(statement, context, note);
            if (found != null) return found;
          }
          final byRewrite = _rewritePortfolio(statement, context, note);
          if (byRewrite != null) return byRewrite;
          if (context.any((e) => e.kind == ContextKind.instance)) {
            final byClass = _classPortfolio(statement, context);
            if (byClass != null) return byClass;
            note('the class portfolio: not closed');
          }
          throw NotNative('no native proof found', tried: tried ?? const []);
        } finally {
          prover.explanation = outer;
        }
    }
  }

  /// A proof of [statement] by one of [lemmas] (the lemma index's offers
  /// for the goal), in order: `apply L`, its conclusion unified with the
  /// goal and its premises left to the prover (the hypotheses at hand). A
  /// project theorem only once proved natively, a library one when the
  /// environment has it. Null when none closes it. For `strategy search`
  /// ([context]: the statement's parameters).
  ///
  /// [note] records each lemma tried and how it ended, for `--explain`.
  Expr? _searchLemmas(
    Expr statement,
    List<IrContextEntry> context,
    List<IrLemmaRef> lemmas,
    void Function(String line) note,
  ) {
    for (final l in lemmas) {
      final name = l.ref != null ? LeanNames.declaration(l.ref!) : l.leanName;
      if (name == null) continue;
      if (l.ref != null && !proved.contains(name)) {
        note('search: $name skipped (not proved natively)');
        continue;
      }
      if (env[KName.parse(name)] == null) {
        note('search: $name skipped (not in the native environment)');
        continue;
      }
      final proof = _tactics().prove(
        statement,
        context.length,
        'apply @_root_.$name',
        leanName,
      );
      note(
        'search: apply $name: '
        '${proof != null ? 'closed' : 'its conclusion or premises not closed'}',
      );
      if (proof != null) return proof;
    }
    if (lemmas.isEmpty) note('search: no lemma offered');
    return null;
  }

  /// The most premises [_librarySearch] closes after `apply` (each by
  /// `assumption`).
  static const _maxLibraryPremises = 3;

  /// A proof of [statement] by a library theorem (since 0.50.0), as Lean's
  /// `exact?` finds one in `strategy search`: the theorems of the
  /// prover's [NativeProver.library] whose conclusion has the goal's shape,
  /// each `apply`d, then its premises closed from the hypotheses
  /// (`assumption`, up to [_maxLibraryPremises]), no prover behind them,
  /// so the native side finds no more than `exact?` would. Null when none
  /// closes it. For `strategy search`, after the lemma index's offers.
  Expr? _librarySearch(
    Expr statement,
    List<IrContextEntry> context,
    void Function(String line) note,
  ) {
    // The goal's conclusion (the statement under its context's binders),
    // and the heads of the hypotheses' types among those binders.
    var goal = statement;
    final hypothesisHeads = <String>{};
    for (var i = 0; i < context.length && goal is Pi; i++) {
      if (context[i].kind == ContextKind.hypothesis) {
        final (h, _) = appSpine(goal.type);
        if (h is Const) hypothesisHeads.add('${h.name}');
      }
      goal = goal.body;
    }
    final candidates = prover.library.candidates(goal, hypothesisHeads);
    for (final lemma in candidates) {
      for (var premises = 0; premises <= _maxLibraryPremises; premises++) {
        final text = [
          lemma.text,
          for (var p = 0; p < premises; p++) 'assumption',
        ].join('\n');
        final proof = _tactics(fallback: false)
            .prove(statement, context.length, text, leanName);
        if (proof != null) {
          note('search: the library\'s ${lemma.text}: closed');
          return proof;
        }
      }
    }
    note(
      candidates.isEmpty
          ? 'search: no library theorem of the goal\'s shape'
          : 'search: the library\'s '
                '${candidates.map((l) => l.text).join(', ')}: not closed',
    );
    return null;
  }

  /// A proof of [statement] by rewriting with an equation among
  /// [context]'s hypotheses, then an assumption: `rwa [← h]` or `rwa [h]`
  /// for each (`Totient(p) = p - 1` turns the goal `a ^ (p - 1) ≡ 1` into
  /// the hypothesis `a ^ Totient(p) ≡ 1`). Null when none closes it. For
  /// `strategy automatic` and the other strategies, after the prover.
  ///
  /// Since 0.31.0 then all of them at once, left to right (`rwa [h₁, h₂,
  /// …]`, each rewriting what it finds): an induction's `succ` case turns
  /// `C(a ^ (j + 1), b ^ (j + 1))` into the claim `C(a ^ j * a, b ^ j * b)`
  /// by two equations, one per power.
  ///
  /// [note] records each rewrite that did not close it, for `--explain`.
  Expr? _rewritePortfolio(
    Expr statement,
    List<IrContextEntry> context, [
    void Function(String line)? note,
  ]) {
    final equations = [
      for (final e in context)
        if (e.kind == ContextKind.hypothesis &&
            e.binder.type is IrBinary &&
            (e.binder.type as IrBinary).op == IrBinaryOp.eq)
          e.binder.name,
    ];
    Expr? attempt(String rules) {
      final proof = _tactics(fallback: false)
          .prove(statement, context.length, 'rwa [$rules]', leanName);
      if (proof == null) note?.call('rwa [$rules]: not closed');
      return proof;
    }

    for (final h in equations) {
      for (final rule in ['← $h', h]) {
        final proof = attempt(rule);
        if (proof != null) return proof;
      }
    }
    if (equations.length > 1) return attempt(equations.join(', '));
    return null;
  }

  /// The unit and inverse laws the class portfolio simplifies with.
  static const _classLaws =
      'mul_one, one_mul, mul_inv_cancel, inv_mul_cancel, inv_inv, '
      'add_zero, zero_add';

  /// A proof of [statement] (over a class: [context] has an instance
  /// parameter) by a small portfolio of tactic blocks, run natively: the
  /// goal simplified by the unit and inverse laws ([_classLaws]); or a
  /// `∀` hypothesis instantiated at the unit, simplified so, closing the
  /// goal (`h : ∀ a, e * a = a` at 1 is `e * 1 = 1`, so `e = 1`: what
  /// `strategy search` finds in Lean). Null when none closes it.
  Expr? _classPortfolio(Expr statement, List<IrContextEntry> context) {
    final blocks = [
      'simp only [$_classLaws]',
      for (final e in context)
        if (e.kind == ContextKind.hypothesis && e.binder.type is IrQuant)
          for (final unit in const ['1', '0'])
            'have := ${e.binder.name} $unit\n'
                'simp only [$_classLaws] at this\nexact this',
    ];
    for (final text in blocks) {
      final proof = _tactics().prove(statement, context.length, text, leanName);
      if (proof != null) return proof;
    }
    return null;
  }

  /// The [count] parts of [whole] (a proof of `P₁ ∧ (P₂ ∧ … Pₙ)`): `And.left
  /// whole`, `And.left (And.right whole)`, …, the last `And.right` alone.
  /// For [_steps]' `obtain` in parts (since 0.28.0), whose λ over the parts
  /// takes them.
  static List<Expr> _andParts(TypeChecker tc, Expr whole, int count) {
    final out = <Expr>[];
    var rest = whole;
    for (var i = 1; i < count; i++) {
      final (and, sides) = appSpine(tc.whnf(tc.infer(rest, inferOnly: true)));
      if (and is! Const || '${and.name}' != 'And' || sides.length != 2) {
        throw const NotNative('an `obtain` fact with fewer `∧` parts');
      }
      out.add(
        mkApp(Const(KName.parse('And.left'), const []), [...sides, rest]),
      );
      rest = mkApp(Const(KName.parse('And.right'), const []), [...sides, rest]);
    }
    return [...out, rest];
  }

  /// `Π context, goal` as a kernel term; [NotNative] outside the fragment.
  Expr _statement(List<IrContextEntry> context, IrTerm goal) {
    try {
      return elaborator.statement(context, goal);
    } on NativeUnsupported catch (e) {
      throw NotNative('outside the native fragment ($e)');
    }
  }

  Expr _byProver(Expr statement, {KName? cite, bool induction = false}) {
    final proof = prover.prove(statement, cite: cite, induction: induction);
    if (proof == null) throw const NotNative('no native proof found');
    return proof;
  }

  /// [prove]'s result, or its [NotNative] located at the step [label] names,
  /// with its [statement] (since 0.37.0): `claim h₂ (u(n) ≤
  /// Sup(Values(u))): no native proof found`. The innermost step keeps its
  /// location ([NotNative.at]). For [_steps].
  static Expr _located(
    String label,
    String Function() statement,
    Expr Function() prove,
  ) {
    try {
      return prove();
    } on NotNative catch (e) {
      throw e.at(label, statement);
    }
  }

  /// [statement] as ProofLang prints it under [context]'s names (`u(n) ≤
  /// Sup(Values(u))`). For [_located]'s step descriptions.
  static String _goalIn(List<IrContextEntry> context, IrTerm statement) {
    final (_, names) = const IrPrinter().context(context);
    return const IrPrinter().term(statement, names);
  }

  /// Claims, then the conclusion with them all as hypotheses: each proved
  /// as a closed statement of its own, then put together under the
  /// context, each claim a β-redex (`(λ cᵢ, rest) (proofᵢ ctx c₁ …)`) so
  /// that no proof is repeated.
  ///
  /// Since 0.25.0 the steps also work on the goal: `intro` is a λ over the
  /// locals it introduces, `obtain` an `Exists.elim` of its claim's proof
  /// (its witness and fact the λ's binders), `use` an `Exists.intro` with
  /// the witness. The full context (the theorem's, then everything the
  /// steps add) is opened once, a local per entry; the conclusion's proof
  /// is applied to them all, then each step wraps it, innermost first.
  ///
  /// The claims are proved in source order, then the conclusion (since
  /// 0.37.0): a failure names the first step that fails, as Lean's would.
  Expr _steps(StepsPlan plan, List<IrContextEntry> context, IrTerm goal) {
    final claimProofs = <int, Expr>{};
    for (final (i, s) in plan.steps.indexed) {
      switch (s) {
        case HavePlan(
          :final name,
          :final plan,
          :final context,
          :final statement,
        ):
          claimProofs[i] = _located(
            'claim $name',
            () => _goalIn(context, statement),
            () => prove(plan, context, statement),
          );
        case ObtainPlan(:final plan, :final context, :final statement):
          claimProofs[i] = _located(
            'obtain ${s.witness}',
            () => _goalIn(context, statement),
            () => prove(plan, context, statement),
          );
        default:
          break;
      }
    }
    final full = plan.conclusionContext;
    // The goal the conclusion proves under the full context: the one the
    // steps left, or the theorem's, shifted past the claims.
    final finalGoal =
        plan.conclusionGoal ??
        ir.shiftLooseBVars(goal, full.length - context.length);
    // A citation of a theorem stating the goal itself (the planner resolves
    // the theorem's own goal against its original context) proves it over
    // that context, not the steps' (since 0.35.0: applied to every local,
    // the kernel rejected it, "expected a function type").
    final citesOriginal =
        plan.conclusion is ReferencePlan && !plan.conclusionUnderSteps;
    final conclusion = _located(
      _closingStep,
      () => _goalIn(full, finalGoal),
      () => citesOriginal
          ? prove(plan.conclusion, context, goal)
          : prove(plan.conclusion, full, finalGoal),
    );

    final tc = TypeChecker(env);
    final locals = <FVar>[];
    var type = _statement(full, finalGoal);
    // The statement's Πs as built, one per context entry.
    for (var i = 0; i < full.length; i++) {
      final pi = type as Pi;
      final x = tc.mkLocal(pi.name, pi.type);
      locals.add(x);
      type = instantiate1(pi.body, x);
    }
    // [statement] (`Π s.context, …`) at the locals its context names.
    Expr opened(Expr statement, int count) =>
        instantiateRev(_strip(statement, count), locals.sublist(0, count));

    var body = mkApp(
      conclusion,
      citesOriginal ? locals.sublist(0, context.length) : locals,
    );
    // What [body] proves: the goal at that point (each step, undone from
    // the innermost, restores the goal before it).
    var proves = type;
    for (final (i, s) in plan.steps.indexed.toList().reversed) {
      final k = s.context.length;
      final before = locals.sublist(0, k);
      switch (s) {
        case HavePlan():
          final value = mkApp(claimProofs[i]!, before);
          body = App(tc.lamOver([locals[k]], body), value);
        case IntroPlan(:final entries):
          final introduced = locals.sublist(k, k + entries.length);
          body = tc.lamOver(introduced, body);
          proves = tc.piOver(introduced, proves);
        case ObtainPlan(:final context, :final statement, :final hypotheses):
          // `@Exists.elim α p b claim (λ x h, body)`.
          final claim = mkApp(claimProofs[i]!, before);
          final exists = opened(_statement(context, statement), k);
          final (head, args) = appSpine(tc.whnf(exists));
          if (head is! Const || args.length != 2) {
            throw const NotNative('an `obtain` claim that is no `∃`');
          }
          final x = locals[k];
          final parts = locals.sublist(k + 1, k + 1 + hypotheses.length);
          // In parts (0.28.0): `λ x h, (λ h₁ … hₙ, body) h.1 h.2.1 … h.2…2`,
          // `h` the whole `∧`.
          final Expr elim;
          if (parts.length == 1) {
            elim = tc.lamOver([x, parts.single], body);
          } else {
            final whole = tc.mkLocal(
              KName.parse(hypotheses.join('_')),
              tc.whnfCore(App(args[1], x)),
            );
            elim = tc.lamOver(
              [x, whole],
              mkApp(
                tc.lamOver(parts, body),
                _andParts(tc, whole, parts.length),
              ),
            );
          }
          body = mkApp(Const(KName.parse('Exists.elim'), head.levels), [
            args[0],
            args[1],
            proves,
            claim,
            elim,
          ]);
        case SupposePlan():
          // `Classical.byContradiction (λ h, body)`: `body` proves `False`
          // from `h : ¬G`, which gives `G`.
          final h = locals[k];
          final (not, negated) = appSpine(tc.whnfCore(tc.localOf(h).type));
          if (not is! Const || '${not.name}' != 'Not' || negated.length != 1) {
            throw const NotNative('`suppose` without a negated goal');
          }
          body = mkApp(
            Const(KName.parse('Classical.byContradiction'), const []),
            [
              negated.single,
              tc.lamOver([h], body),
            ],
          );
          proves = negated.single;
        case UsePlan(:final context, :final existential, :final witness):
          // `@Exists.intro α p w body`, proving the `∃` goal.
          final exists = opened(_statement(context, existential), k);
          final (head, args) = appSpine(tc.whnf(exists));
          if (head is! Const || args.length != 2) {
            throw const NotNative('`use` at a goal that is no `∃`');
          }
          // The witness as the native elaborator writes it: the left side
          // of `w = w` under the context.
          final reflexive = opened(
            _statement(context, IrBinary(IrBinaryOp.eq, witness, witness)),
            k,
          );
          final w = appSpine(reflexive).$2[1];
          body = mkApp(Const(KName.parse('Exists.intro'), head.levels), [
            args[0],
            args[1],
            w,
            body,
          ]);
          proves = exists;
      }
    }
    return tc.lamOver(locals.sublist(0, context.length), body);
  }

  /// [statement] (`Π context, goal`, as built) opened: a local per context
  /// entry, and the goal at them. For [_cases] and [_split].
  (List<FVar>, Expr) _open(TypeChecker tc, Expr statement, int count) {
    final locals = <FVar>[];
    var type = statement;
    for (var i = 0; i < count; i++) {
      final pi = type as Pi;
      final x = tc.mkLocal(pi.name, pi.type);
      locals.add(x);
      type = instantiate1(pi.body, x);
    }
    return (locals, type);
  }

  /// `cases h: P ∨ Q` (since 0.26.0): `Or.elim d (λ h, left) (λ h, right)`,
  /// `d` the disjunction's proof, each branch's proof under the context and
  /// its case's `h`.
  Expr _cases(CasesPlan plan, List<IrContextEntry> context, IrTerm goal) {
    final disjunction = prove(plan.disjunctionPlan, context, plan.disjunction);
    Expr branch(IrTerm fact, ProofPlan p) => prove(p, [
      ...context,
      IrContextEntry(IrBinder(plan.name, fact), ContextKind.hypothesis),
    ], ir.shiftLooseBVars(goal, 1));
    final left = branch(plan.disjunction.left, plan.left);
    final right = branch(plan.disjunction.right, plan.right);
    final tc = TypeChecker(env);
    final (locals, g) = _open(tc, _statement(context, goal), context.length);
    final d = mkApp(disjunction, locals);
    final (or, sides) = appSpine(tc.whnf(tc.infer(d)));
    if (or is! Const || '${or.name}' != 'Or' || sides.length != 2) {
      throw const NotNative('`cases` on a claim that is no `∨`');
    }
    Expr arm(Expr fact, Expr proof) {
      final h = tc.mkLocal(KName.parse(plan.name), fact);
      return tc.lamOver([h], mkApp(proof, [...locals, h]));
    }

    return tc.lamOver(
      locals,
      mkApp(Const(KName.parse('Or.elim'), const []), [
        sides[0],
        sides[1],
        g,
        d,
        arm(sides[0], left),
        arm(sides[1], right),
      ]),
    );
  }

  /// `induction n` (since 0.31.0): `Nat.rec (motive := λ n, G n) zero (λ k
  /// ih, succ) n`, each case's proof under the context (`succ`'s also
  /// under `k` and `ih`). The cases state `G 0` and `G (k + 1)` with the
  /// numerals the elaborator writes; the kernel takes them as `G Nat.zero`
  /// and `G (Nat.succ k)` by unfolding.
  Expr _inductionCases(
    InductionCasesPlan plan,
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final zero = prove(plan.zero, context, plan.zeroGoal);
    final succ = prove(plan.succ, plan.succContext, plan.succGoal);
    final tc = TypeChecker(env);
    final (locals, g) = _open(tc, _statement(context, goal), context.length);
    final n = locals[plan.variable];
    final nat = Const(KName.parse('Nat'), const []);
    final motive = Lam(
      KName.parse(plan.predecessor),
      nat,
      abstractFVars(g, [n]),
    );
    final k = tc.mkLocal(KName.parse(plan.predecessor), nat);
    // `ih`'s type as the `succ` case's proof states it (the motive at `k`,
    // by unfolding).
    final atK = tc.whnf(tc.infer(mkApp(succ, [...locals, k])));
    if (atK is! Pi) {
      throw const NotNative(
        '`induction`: a `succ` case without its hypothesis',
      );
    }
    final ih = tc.mkLocal(KName.parse(plan.hypothesis), atK.type);
    var succCase = mkApp(succ, [...locals, k, ih]);
    if (plan.castsPushed) succCase = _castsAtLeaves(tc, motive, k, succCase);
    return tc.lamOver(
      locals,
      mkApp(Const(KName.parse('Nat.rec'), [Level.zero]), [
        motive,
        mkApp(zero, locals),
        tc.lamOver([k, ih], succCase),
        n,
      ]),
    );
  }

  /// `induction t` on a project inductive type `T` (since 0.34.0): `T.rec
  /// (motive := λ t, G t) minor₁ … t`, each minor `λ fields ihs, case`, its
  /// binders read off the recursor's own type (the fields, then a
  /// hypothesis per recursive field), the case's proof applied to the
  /// context, them, in order. For [prove], on a [StructuralInductionPlan].
  Expr _structuralInduction(
    StructuralInductionPlan plan,
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final proofs = [
      for (var i = 0; i < plan.cases.length; i++)
        prove(
          plan.cases[i],
          plan.shapes[i].contextAfter(context),
          plan.shapes[i].goal,
        ),
    ];
    final tc = TypeChecker(env);
    final (locals, g) = _open(tc, _statement(context, goal), context.length);
    final t = locals[plan.variable];
    final type = tc.whnf(tc.localOf(t).type);
    final (head, params) = appSpine(type);
    if (head is! Const || params.isNotEmpty) {
      throw const NotNative('`induction` on a type with parameters');
    }
    final recName = head.name.str('rec');
    final rec = env[recName];
    if (rec is! RecursorDecl) {
      throw NotNative('`induction`: no recursor ${head.name}.rec');
    }
    // Into `Prop`: the motive's level first, then the type's.
    final levels = [Level.zero, ...head.levels];
    final motive = Lam(KName.parse('t'), type, abstractFVars(g, [t]));
    var recType = instantiateLevels(rec.type, rec.levelParams, levels);
    Expr proof = Const(recName, levels);
    // The motive.
    var pi = tc.whnf(recType) as Pi;
    proof = App(proof, motive);
    recType = instantiate1(pi.body, motive);
    for (var i = 0; i < proofs.length; i++) {
      pi = tc.whnf(recType) as Pi;
      // The minor's binders: the fields, then the hypotheses.
      var minorType = pi.type;
      final binders = <FVar>[];
      while (true) {
        final w = tc.whnf(minorType);
        if (w is! Pi) break;
        final x = tc.mkLocal(w.name, w.type);
        binders.add(x);
        minorType = instantiate1(w.body, x);
      }
      final minor = tc.lamOver(
        binders,
        mkApp(proofs[i], [...locals, ...binders]),
      );
      proof = App(proof, minor);
      recType = instantiate1(pi.body, minor);
    }
    return tc.lamOver(locals, App(proof, t));
  }

  /// A mutual induction (since 0.53.0): `T.rec motives minors t` for the
  /// block of the theorem's type `T`, into `Prop`. A type of the block
  /// with a theorem of the group ([IrMutualInductionProof.members]) has
  /// that theorem's statement as its motive, and its cases, proved by the
  /// native portfolio under their fields and hypotheses, as its minor
  /// premises; any other type `λ _, True`, each minor `True.intro`. So
  /// every theorem of the group is proved here, at once: a sibling's own
  /// proof is never cited, and there is no circularity. For [prove].
  ///
  /// A case is proved under the group's shared variables (since 0.68.0:
  /// `α`, none before), then its fields and hypotheses, as [_mutualBlock]
  /// expects it closed.
  Expr _mutualInduction(
    MutualInductionPlan plan,
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final portfolio = PortfolioPlan(plan.alternatives);
    return _mutualBlock(
      plan.proof.members,
      (member, c) => prove(portfolio, [...member.shared, ...c.context], c.goal),
      context,
      goal,
      how: 'induction',
    );
  }

  /// A `mutual theorem`'s `by:` block without Lean (since 0.55.0): the
  /// group by the block recursor ([_mutualBlock]), each constructor case
  /// by the arm for it of its theorem's block, `match x with | .c names =>
  /// tactics` ([_mutualArm]). A theorem of the group without such a block
  /// leaves the whole group to Lean.
  Expr _mutualTactics(
    IrMutualTactics mutual,
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final self = mutual.members.where((m) => m.theorem == mutual.theorem);
    if (self.isEmpty) throw const NotNative('a mutual block not native');
    return _mutualBlock(
      mutual.members,
      (member, c) => _mutualArm(mutual, member, c),
      context,
      goal,
      how: 'tactics',
    );
  }

  /// An identifier of the tactic language, as the tactic parser reads one
  /// (primes and subscript digits included). For [_mutualArm].
  static const _name = "[\\w'₀-₉]+";

  /// [line] without its `--` comment. For [_mutualArm], which reads a block
  /// as the tactic parser does.
  static String _withoutComment(String line) {
    final at = line.indexOf('--');
    return at < 0 ? line : line.substring(0, at).trimRight();
  }

  /// The proof of the case [c] of [member] (a theorem of [mutual]'s group)
  /// by its block's arm for [c]'s constructor: the arm's tactics run on
  /// `Π shared fields hypotheses, goal` (the group's shared variables,
  /// since 0.66.0, as the theorem names them; the fields as the arm names
  /// them), each call `t shared… f` of a theorem `t` of the group, passing
  /// the shared variables on unchanged, on a field `f` that has a
  /// hypothesis being that hypothesis. Any other mention of a theorem of
  /// the group is [NotNative]: it would cite what is being proved. So is an
  /// arm that rebinds a shared variable's name (a field `x` beside a shared
  /// `x`), where a call's `x` would not be the shared one. For
  /// [_mutualTactics].
  Expr _mutualArm(
    IrMutualTactics mutual,
    IrMutualMember member,
    IrMutualCase c,
  ) {
    final text = mutual.texts[member.theorem];
    if (text == null) {
      throw NotNative('${member.theorem.qualified} has no `by:` block');
    }
    // The lines without their `--` comments, blank ones dropped (as the
    // tactic parser reads them).
    int indentOf(String l) => l.length - l.trimLeft().length;
    final lines = [
      for (final l in text.split('\n'))
        if (_withoutComment(l).trim().isNotEmpty) _withoutComment(l),
    ];
    final variable = member.context.single.binder.name;
    final header = RegExp("^match\\s+${RegExp.escape(variable)}\\s+with\$");
    if (lines.isEmpty || !header.hasMatch(lines.first.trim())) {
      throw const NotNative('a mutual block other than `match x with`');
    }
    // The top-level arms: the `|` lines at the first one's indentation
    // (not a nested `match`'s).
    final armIndent = lines.length > 1 && lines[1].trim().startsWith('|')
        ? indentOf(lines[1])
        : -1;
    final constructor = c.constructor.name.split('.').last;
    // The arm: `| .c names => …`, its body continuing deeper.
    final armHead = RegExp(
      "^\\|\\s*\\.${RegExp.escape(constructor)}((?:\\s+$_name)*)\\s*=>(.*)\$",
    );
    List<String>? names;
    final body = <String>[];
    for (var i = 1; i < lines.length; i++) {
      if (indentOf(lines[i]) != armIndent) continue;
      final m = armHead.firstMatch(lines[i].trim());
      if (m == null) continue;
      final vars = m[1]!.trim();
      names = vars.isEmpty ? [] : vars.split(RegExp(r'\s+'));
      // An inline first tactic stands where the following lines would, as
      // the tactic parser places it.
      if (m[2]!.trim().isNotEmpty) {
        body.add('${' ' * (armIndent + 2)}${m[2]!.trim()}');
      }
      for (var j = i + 1; j < lines.length; j++) {
        if (indentOf(lines[j]) <= armIndent) break;
        body.add(lines[j]);
      }
      break;
    }
    if (names == null || names.length != c.fieldNames.length) {
      throw NotNative('no arm `| .$constructor` naming every field');
    }
    // A shared variable's name rebound in the arm (as a field, or by a
    // binder of its tactics: `fun x =>`, `intro x`, a nested arm's `| .c x
    // =>`) would make a call's `x` another variable than the shared one
    // the call is read as passing on. (A call `t x f`, as in `have ih := t
    // x f`, binds nothing: the binders are read before `=>` or `:=`.)
    for (final e in member.shared) {
      final shared = RegExp.escape(e.binder.name);
      final rebinding = RegExp(
        "(?:(?<![\\w'₀-₉.])(?:fun|λ|intro|intros|rintro|obtain)\\s|^\\s*\\|)"
        "[^=:]*(?<![\\w'₀-₉.])$shared(?![\\w'₀-₉])",
      );
      if (names.contains(e.binder.name) || body.any(rebinding.hasMatch)) {
        throw NotNative(
          'a mutual block rebinding the shared variable ${e.binder.name}',
        );
      }
    }
    // The hypotheses' names, which the calls they replace become.
    String hypothesisName(int h) => 'mutual_ih_${h + 1}';
    // The arm's body dedented as a whole, each call `t f` replaced.
    final cut = body.isEmpty
        ? 0
        : body.map(indentOf).reduce((a, b) => a < b ? a : b);
    var armText = [for (final l in body) l.substring(cut)].join('\n');
    // A call passes the group's shared variables on unchanged, as the
    // theorem names them (since 0.66.0: `counts_copies α ks`); any other
    // call is no hypothesis, and is refused below.
    final sharedArgs = [
      for (final e in member.shared) '${RegExp.escape(e.binder.name)}\\s+',
    ].join();
    for (var h = 0; h < c.hypothesisFields.length; h++) {
      final theorem = c.hypothesisTheorems[h].name;
      final field = names[c.hypothesisFields[h]];
      armText = armText.replaceAll(
        RegExp(
          "(?<![\\w'₀-₉.])${RegExp.escape(theorem)}\\s+$sharedArgs"
          "${RegExp.escape(field)}(?![\\w'₀-₉])",
        ),
        hypothesisName(h),
      );
    }
    for (final t in mutual.members) {
      final name = RegExp.escape(t.theorem.name);
      if (RegExp("(?<![\\w'₀-₉.])$name(?![\\w'₀-₉])").hasMatch(armText)) {
        throw NotNative(
          'a mutual block citing ${t.theorem.name} other than on a field',
        );
      }
    }
    // The case's context, named as the arm names its fields, after the
    // group's shared variables (as the theorem names them).
    final caseContext = [
      ...member.shared,
      for (var i = 0; i < names.length; i++)
        IrContextEntry(
          IrBinder(names[i], c.fieldTypes[i]),
          ContextKind.variable,
        ),
      for (var h = 0; h < c.hypothesisTypes.length; h++)
        IrContextEntry(
          IrBinder(hypothesisName(h), c.hypothesisTypes[h]),
          ContextKind.hypothesis,
        ),
    ];
    final statement = _statement(caseContext, c.goal);
    final tactics = _tactics();
    final proof = tactics.prove(
      statement,
      caseContext.length,
      armText,
      leanName,
    );
    if (proof == null) {
      throw NotNative(
        'the `.$constructor` arm of ${member.theorem.name} not run natively '
        '(${tactics.lastFailure ?? 'not closed'})',
      );
    }
    return proof;
  }

  /// The recursor for a mutual group's theorem stated by [context] and
  /// [goal] (since 0.53.0, [_mutualInduction]; and [_mutualTactics]), at
  /// its type's motive (a type of the block, or since 0.56.0 a nested
  /// occurrence, by `T₀.rec_k`): motives the [members]' statements (`λ _,
  /// True` for a domain no theorem is about), minors their cases, each
  /// proved by [proveCase] (closed: `Π shared fields hypotheses, goal`,
  /// with the group's shared variables since 0.66.0, none before), once
  /// per [how] and case ([mutualCasesCache]). The recursion runs under the
  /// shared variables, opened as locals, and is abstracted over them.
  Expr _mutualBlock(
    List<IrMutualMember> members,
    Expr Function(IrMutualMember member, IrMutualCase c) proveCase,
    List<IrContextEntry> context,
    IrTerm goal, {
    required String how,
  }) {
    final tc = TypeChecker(env);
    // The group's shared variables (since 0.66.0: `α: Type`), the same in
    // every member: opened once as locals, the recursion under them (its
    // parameters may be them, `Rose α`), and abstracted at the end.
    final shared = members.isEmpty ? 0 : members.first.shared.length;
    if (members.any((m) => m.shared.length != shared) ||
        context.length != shared + 1) {
      throw const NotNative('a mutual group not over its shared variables');
    }
    final (opened, _) = _open(tc, _statement(context, goal), context.length);
    final sharedLocals = opened.sublist(0, shared);
    // [statement] with its shared variables' binders instantiated by
    // [sharedLocals].
    Expr underShared(Expr statement) {
      var s = statement;
      for (final x in sharedLocals) {
        if (s is! Pi) {
          throw const NotNative('a mutual statement not over its type');
        }
        s = instantiate1(s.body, x);
      }
      return s;
    }

    // Each member's statement as `Π (t : D), P t`: its domain `D` (a type
    // of the block, or since 0.56.0 a nested occurrence, `Seq Rose`).
    final statements = [
      for (final x in members)
        underShared(_statement([...x.shared, ...x.context], x.statement)),
    ];
    final selfStatement = underShared(_statement(context, goal));
    if (statements.any((s) => s is! Pi) || selfStatement is! Pi) {
      throw const NotNative('a mutual statement not over its type');
    }
    final memberDomains = [for (final s in statements) (s as Pi).type];
    // The block (its first type, a member's domain that is a type itself)
    // and its recursor's motives' domains: the block's types, then its
    // nested occurrences.
    // (Since 0.59.0 with parameters: `Rose(ℕ)`, the recursor at `ℕ`.)
    final block = NativeElaborator.mutualBlockOf(env, memberDomains);
    if (block == null) {
      throw const NotNative('a mutual block not compiled natively');
    }
    final (:root, rec: rec0, :params, :typeLevels, :motiveDomains) = block;
    final memberAt = <int, IrMutualMember>{
      for (var k = 0; k < motiveDomains.length; k++)
        if (memberDomains.indexOf(motiveDomains[k]) case final i when i >= 0)
          k: members[i],
    };
    final selfK = motiveDomains.indexOf(selfStatement.type);
    if (selfK < 0) throw const NotNative('a mutual statement not in the block');
    final trueProp = Const(KName.parse('True'), const []);
    final motives = <Expr>[
      for (var k = 0; k < motiveDomains.length; k++)
        if (memberAt[k] != null)
          () {
            final s = statements[members.indexOf(memberAt[k]!)] as Pi;
            return Lam(s.name, s.type, s.body);
          }()
        else
          Lam(KName.parse('t'), motiveDomains[k], trueProp),
    ];
    // The recursor at the theorem's own type: the block's k-th type's, or
    // a nested occurrence's (`T₀.rec_1`, …).
    final types = root.all;
    final recName = selfK < types.length
        ? types[selfK].str('rec')
        : types.first.str('rec_${selfK - types.length + 1}');
    if (env[recName] is! RecursorDecl) {
      throw NotNative('mutual induction: no recursor $recName');
    }
    // Into `Prop`: the motive's level (if the recursor has one), then the
    // block type's own (`List.{0}`'s; none for a project type).
    final levels = rec0.levelParams.length == typeLevels.length
        ? typeLevels
        : [Level.zero, ...typeLevels];
    var recType = instantiateLevels(rec0.type, rec0.levelParams, levels);
    Expr proof = Const(recName, levels);
    for (final p in params) {
      final pi = tc.whnf(recType) as Pi;
      proof = App(proof, p);
      recType = instantiate1(pi.body, p);
    }
    for (final motive in motives) {
      final pi = tc.whnf(recType) as Pi;
      proof = App(proof, motive);
      recType = instantiate1(pi.body, motive);
    }
    for (var k = 0; k < motiveDomains.length; k++) {
      final member = memberAt[k];
      final head = appHead(motiveDomains[k]);
      final ind = head is Const ? env[head.name] : null;
      if (ind is! InductiveDecl) {
        throw const NotNative('a mutual block not compiled natively');
      }
      if (member != null && member.cases.length != ind.ctors.length) {
        throw const NotNative(
          'mutual induction: cases and constructors differ',
        );
      }
      for (var ci = 0; ci < ind.ctors.length; ci++) {
        final pi = tc.whnf(recType) as Pi;
        // The minor's binders: the fields, then a hypothesis per field of
        // a type of the block.
        final ctor = env[ind.ctors[ci]];
        if (ctor is! ConstructorDecl) {
          throw const NotNative('a mutual block not compiled natively');
        }
        final nf = ctor.numFields;
        var minorType = pi.type;
        final binders = <FVar>[];
        final recursiveFields = <int>[];
        while (true) {
          final w = tc.whnf(minorType);
          if (w is! Pi) break;
          final x = tc.mkLocal(w.name, w.type);
          final fieldType = tc.whnf(w.type);
          if (binders.length < nf && motiveDomains.contains(fieldType)) {
            recursiveFields.add(binders.length);
          }
          // A function into a block type (a reflexive field) has a
          // hypothesis too, of another shape: not handled here (it would
          // shift the ones after it).
          if (binders.length < nf && fieldType is Pi) {
            var codomain = fieldType.body;
            while (codomain is Pi) {
              codomain = codomain.body;
            }
            if (motiveDomains.contains(codomain)) {
              throw const NotNative(
                'mutual induction over a reflexive field (a function into '
                'a type of the block)',
              );
            }
          }
          binders.add(x);
          minorType = instantiate1(w.body, x);
        }
        final Expr body;
        if (member == null) {
          body = Const(KName.parse('True.intro'), const []);
        } else {
          final c = member.cases[ci];
          // Once per group and case: every theorem of the group needs it.
          final key =
              '$how|${member.theorem.qualified}|${c.constructor.qualified}';
          final cached = mutualCasesCache[key];
          if (cached is NotNative) throw cached;
          final Expr caseProof;
          if (cached is Expr) {
            caseProof = cached;
          } else {
            try {
              caseProof = proveCase(member, c);
            } on NotNative catch (e) {
              mutualCasesCache[key] = e;
              rethrow;
            }
            mutualCasesCache[key] = caseProof;
          }
          // The case's hypotheses are the recursor's for the fields a
          // theorem of the group is about, in order.
          final hypotheses = <Expr>[];
          for (final q in c.hypothesisFields) {
            final k = recursiveFields.indexOf(q);
            if (k < 0) {
              throw const NotNative(
                'mutual induction: a hypothesis on a field outside the block',
              );
            }
            hypotheses.add(binders[nf + k]);
          }
          // A case's proof is closed over the shared variables too
          // (`Π shared fields hypotheses, goal`).
          body = mkApp(caseProof, [
            ...sharedLocals,
            ...binders.sublist(0, nf),
            ...hypotheses,
          ]);
        }
        final minor = tc.lamOver(binders, body);
        proof = App(proof, minor);
        recType = instantiate1(pi.body, minor);
      }
    }
    return tc.lamOver(opened, App(proof, opened.last));
  }

  /// `cases n:` (since 0.33.0): `Nat.rec` nested `c` deep, each with its
  /// hypothesis unused: at level `i` the motive is `λ y, M(y + i)`, `M = λ
  /// n, Π H₁(n) …, G(n)` (the generalized hypotheses, then the goal), its
  /// zero case the numeral `i`'s, its successor case the next level; level
  /// `c` is the case `k + c`. Each case is its proof applied to the
  /// context, `k`, and the hypotheses at the case. The kernel takes `M(0 +
  /// i)` as `M(i)` and `M(succ m + i)` as `M(m + (i + 1))` by unfolding.
  /// For [prove], on a [ShapeCasesPlan].
  Expr _shapeCases(
    ShapeCasesPlan plan,
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final proofs = [
      for (var i = 0; i < plan.cases.length; i++)
        prove(plan.cases[i], plan.caseContext(i), plan.shapes[i].goal),
    ];
    final tc = TypeChecker(env);
    final (locals, g) = _open(tc, _statement(context, goal), context.length);
    final n = locals[plan.variable];
    final hypotheses = [for (final i in plan.generalized) locals[i]];
    final nat = Const(KName.parse('Nat'), const []);
    Expr numeral(int v) =>
        mkApp(Const(KName.parse('OfNat.ofNat'), [Level.zero]), [
          nat,
          NatLit(BigInt.from(v)),
          App(
            Const(KName.parse('instOfNatNat'), const []),
            NatLit(BigInt.from(v)),
          ),
        ]);
    Expr plus(Expr x, int v) => v == 0
        ? x
        : mkApp(
            Const(KName.parse('HAdd.hAdd'), [
              Level.zero,
              Level.zero,
              Level.zero,
            ]),
            [
              nat,
              nat,
              nat,
              mkApp(Const(KName.parse('instHAdd'), [Level.zero]), [
                nat,
                Const(KName.parse('instAddNat'), const []),
              ]),
              x,
              numeral(v),
            ],
          );
    // `M`'s body: `Π H(n), G(n)` with `n` abstracted.
    final body = abstractFVars(tc.piOver(hypotheses, g), [n]);
    Expr motiveAt(Expr x) => instantiate1(body, x);
    // Case [i] at `n := value` (`k` given in the last case): `λ H(value),
    // proof(context, k, H(value))`.
    Expr caseTerm(int i, Expr value, Expr? k) {
      final fresh = <FVar>[];
      for (final (j, h) in hypotheses.indexed) {
        fresh.add(
          tc.mkLocal(
            KName.parse(context[plan.generalized[j]].binder.name),
            instantiate1(abstractFVars(tc.localOf(h).type, [n]), value),
          ),
        );
      }
      return tc.lamOver(fresh, mkApp(proofs[i], [...locals, ?k, ...fresh]));
    }

    // A proof of `M(x + i)`.
    Expr level(int i, Expr x) {
      if (i == plan.offset) return caseTerm(i, plus(x, i), x);
      final y = tc.mkLocal(KName.parse('y'), nat);
      final motive = tc.lamOver([y], motiveAt(plus(y, i)));
      final m = tc.mkLocal(KName.parse('m'), nat);
      final unused = tc.mkLocal(KName.parse('ih'), motiveAt(plus(m, i)));
      return mkApp(Const(KName.parse('Nat.rec'), [Level.zero]), [
        motive,
        caseTerm(i, numeral(i), null),
        tc.lamOver([m, unused], level(i + 1, m)),
        x,
      ]);
    }

    return tc.lamOver(locals, mkApp(level(0, n), hypotheses));
  }

  /// Whether [e] mentions the free variable [v]. For [_strongInduction], to
  /// find a later entry on the variable that is not generalized.
  static bool _mentionsFVar(Expr e, FVar v) {
    final seen = <Expr>{};
    bool go(Expr x) {
      if (!x.hasFVar || !seen.add(x)) return false;
      return switch (x) {
        FVar(:final id) => id == v.id,
        App(:final fn, :final arg) => go(fn) || go(arg),
        Lam(:final type, :final body) ||
        Pi(:final type, :final body) => go(type) || go(body),
        Let(:final type, :final value, :final body) =>
          go(type) || go(value) || go(body),
        Proj(:final of) => go(of),
        _ => false,
      };
    }

    return go(e);
  }

  /// `induction n strong, ih:` (since 0.32.0): `Nat.strongRecOn (motive :=
  /// λ n, H₁ n → … → G n) n (λ n' ih h₁' …, step) h₁ …`, the step's proof
  /// under the context with `n'` in `n`'s place, each generalized
  /// hypothesis `hᵢ : Hᵢ n` a new `hᵢ' : Hᵢ n'` (the other entries do not
  /// mention `n`, so they stay), and `ih`. For [prove], on a
  /// [StrongInductionPlan].
  Expr _strongInduction(
    StrongInductionPlan plan,
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final step = prove(
      plan.body,
      plan.bodyContext,
      ir.shiftLooseBVars(goal, 1),
    );
    final tc = TypeChecker(env);
    final (locals, g) = _open(tc, _statement(context, goal), context.length);
    final n = locals[plan.variable];
    // A later entry that mentions `n` but is not generalized: one an
    // enclosing `cases` replaced (Lean reverted it, so its `ih` does not
    // ask it). The step takes it at `n'`, which nothing here proves.
    for (var i = plan.variable + 1; i < locals.length; i++) {
      if (!plan.generalized.contains(i) &&
          _mentionsFVar(tc.localOf(locals[i]).type, n)) {
        throw const NotNative(
          '`induction … strong` inside a case analysis that replaced a '
          'hypothesis on its variable',
        );
      }
    }
    final nat = Const(KName.parse('Nat'), const []);
    final name = KName.parse(context[plan.variable].binder.name);
    final hypotheses = [for (final i in plan.generalized) locals[i]];
    final motive = Lam(name, nat, abstractFVars(tc.piOver(hypotheses, g), [n]));
    final m = tc.mkLocal(name, nat);
    final args = [...locals]..[plan.variable] = m;
    // The generalized hypotheses at `m`, after `ih` (as the motive takes
    // them).
    final atM = <FVar>[];
    for (final i in plan.generalized) {
      final h = tc.mkLocal(
        KName.parse(context[i].binder.name),
        instantiate1(abstractFVars(tc.localOf(locals[i]).type, [n]), m),
      );
      atM.add(h);
      args[i] = h;
    }
    // `ih`'s type as the step's proof states it (`∀ k, k < m → H k → G k`,
    // the recursor's `∀ k, k < m → motive k` by unfolding).
    final premise = tc.whnf(tc.infer(mkApp(step, args)));
    if (premise is! Pi) {
      throw const NotNative(
        '`induction … strong`: a step without its hypothesis',
      );
    }
    final ih = tc.mkLocal(KName.parse(plan.hypothesis), premise.type);
    return tc.lamOver(
      locals,
      mkApp(
        mkApp(Const(KName.parse('Nat.strongRecOn'), [Level.zero]), [
          motive,
          n,
          tc.lamOver([m, ih, ...atM], mkApp(step, [...args, ih])),
        ]),
        hypotheses,
      ),
    );
  }

  /// [proof] of the `succ` case as ProofLang states it, `↑k + 1` for each
  /// `↑n` at ℝ (`IrInductionProof.castsPushed`), as a proof of [motive] at
  /// `k + 1` (`↑(k + 1)`): `Eq.mpr (congrArg (λ z, G[z]) (natCast_succ k))
  /// proof`, by the ℝ helper of `NativeReal.lean`. At ℤ the two are
  /// definitionally equal (`Int.ofNat` adds), so a goal without an ℝ cast
  /// of `k + 1` is [proof] as it is. For [_inductionCases].
  Expr _castsAtLeaves(TypeChecker tc, Lam motive, FVar k, Expr proof) {
    // Only a cast of the variable to ℝ needs the rewrite (and the helper,
    // in the Mathlib snapshot): a module over ℤ needs neither.
    var castToReal = false;
    void visit(Expr e) {
      final (h, xs) = appSpine(e);
      if (h is Const &&
          '${h.name}' == 'Nat.cast' &&
          xs.length == 3 &&
          xs[0] is Const &&
          '${(xs[0] as Const).name}' == 'Real') {
        castToReal = true;
      }
      if (castToReal) return;
      switch (h) {
        case Lam(:final type, :final body) || Pi(:final type, :final body):
          visit(type);
          visit(body);
        default:
          break;
      }
      xs.forEach(visit);
    }

    visit(motive.body);
    if (!castToReal) return proof;
    final helper = KName.parse('ProofLang.Native.Real.natCast_succ');
    if (env[helper] == null) {
      throw const NotNative(
        '`induction`: a cast of `k + 1` to ℝ needs the Mathlib snapshot',
      );
    }
    final eq = App(Const(helper, const []), k);
    // `↑(k + 1) = ↑k + 1`, its sides as Lean elaborated them: the left
    // side's `k + 1` is the motive's argument, so the cast in the motive's
    // body is the left side, syntactically.
    final (_, sides) = appSpine(tc.whnfCore(tc.infer(eq)));
    final lhs = sides[1], rhs = sides[2];
    final (_, castArgs) = appSpine(lhs);
    final target = instantiate1(motive.body, castArgs.last);
    final body = abstractOccurrences(target, lhs);
    if (body == liftLooseBVars(target, 1)) return proof;
    final real = Const(KName.parse('Real'), const []);
    final one = [Level.zero.succ()];
    final rewrite = mkApp(Const(KName.parse('congrArg'), [one[0], one[0]]), [
      real,
      Sort(Level.zero),
      lhs,
      rhs,
      Lam(KName.parse('z'), real, body),
      eq,
    ]);
    return mkApp(Const(KName.parse('Eq.mpr'), [Level.zero]), [
      target,
      instantiate1(body, rhs),
      rewrite,
      proof,
    ]);
  }

  /// `split` (since 0.26.0): `And.intro left right` for `A ∧ B`, `Iff.intro
  /// mp mpr` for `A ↔ B` (the parts `A → B`, `B → A`), each part's proof
  /// under the context.
  Expr _split(SplitPlan plan, List<IrContextEntry> context, IrTerm goal) {
    final left = prove(plan.left, context, plan.leftGoal);
    final right = prove(plan.right, context, plan.rightGoal);
    final tc = TypeChecker(env);
    final (locals, _) = _open(tc, _statement(context, goal), context.length);
    final l = mkApp(left, locals), r = mkApp(right, locals);
    final Expr body;
    if (plan.iff) {
      // `mp : A → B` gives `A` and `B`.
      final mp = tc.whnf(tc.infer(l));
      if (mp is! Pi || mp.body.hasLooseBVars) {
        throw const NotNative('`split` of an `↔` without its implications');
      }
      body = mkApp(Const(KName.parse('Iff.intro'), const []), [
        mp.type,
        mp.body,
        l,
        r,
      ]);
    } else {
      body = mkApp(Const(KName.parse('And.intro'), const []), [
        tc.infer(l),
        tc.infer(r),
        l,
        r,
      ]);
    }
    return tc.lamOver(locals, body);
  }

  /// A calculation: each link `tᵢ opᵢ tᵢ₊₁` proved under its context, then
  /// chained from the left (see [_chain]).
  Expr _calc(CalcPlan plan, List<IrContextEntry> context) {
    if (plan.context.length != context.length) {
      throw const NotNative('a calculation under another context');
    }
    final links = [
      for (var i = 0; i < plan.links.length; i++)
        (
          prove(
            plan.links[i],
            plan.context,
            IrBinary(plan.ops[i], plan.terms[i], plan.terms[i + 1]),
          ),
          _statement(
            plan.context,
            IrBinary(plan.ops[i], plan.terms[i], plan.terms[i + 1]),
          ),
        ),
    ];
    if (links.isEmpty) throw const NotNative('an empty calculation');
    final tc = TypeChecker(env);
    final ctx = <FVar>[];
    var first = links.first.$2;
    for (var i = 0; i < context.length; i++) {
      final pi = first as Pi;
      final x = tc.mkLocal(pi.name, pi.type);
      ctx.add(x);
      first = instantiate1(pi.body, x);
    }
    // Each link's statement at the context's locals.
    Expr at(Expr statement) =>
        instantiateRev(_strip(statement, context.length), ctx);
    var acc = mkApp(links.first.$1, ctx);
    var accType = at(links.first.$2);
    for (final (proof, statement) in links.skip(1)) {
      final (p, t) = _chain(acc, accType, mkApp(proof, ctx), at(statement));
      acc = p;
      accType = t;
    }
    return tc.lamOver(ctx, acc);
  }

  /// [statement] without its first [n] Πs (their variables loose, for
  /// `instantiateRev`). For [_calc].
  static Expr _strip(Expr statement, int n) {
    var s = statement;
    for (var i = 0; i < n; i++) {
      s = (s as Pi).body;
    }
    return s;
  }

  /// `a R b` ([p] : [pType]) and `b S c` ([q] : [qType]) as `a T c`, with
  /// its type: by `Eq.subst` when either is `=` (along the other's
  /// relation, built from its own head and arguments), else by the
  /// carrier's transitivity lemma (`≤`/`<`, on ℕ, ℤ and ℝ).
  (Expr, Expr) _chain(Expr p, Expr pType, Expr q, Expr qType) {
    final (rh, rxs) = appSpine(pType);
    final (sh, sxs) = appSpine(qType);
    if (rh is! Const || sh is! Const) {
      throw const NotNative('a calculation step that is no relation');
    }
    final a = rxs[rxs.length - 2], c = sxs.last;
    final r = '${rh.name}', s = '${sh.name}';
    if (s == 'Eq') {
      // a R b, b = c: (λ x, a R x) along b = c.
      final (alpha, b) = (sxs[0], sxs[1]);
      final motive = Lam(
        KName.parse('x'),
        alpha,
        mkApp(rh, [
          for (final x in rxs.sublist(0, rxs.length - 1)) liftLooseBVars(x, 1),
          BVar(0),
        ]),
      );
      final result = mkApp(rh, [...rxs.sublist(0, rxs.length - 1), c]);
      return (
        mkApp(Const(KName.parse('Eq.subst'), sh.levels), [
          alpha,
          motive,
          b,
          c,
          q,
          p,
        ]),
        result,
      );
    }
    if (r == 'Eq') {
      // a = b, b S c: (λ x, x S c) along b = a (the symmetric of p).
      final (alpha, b) = (rxs[0], rxs[2]);
      final motive = Lam(
        KName.parse('x'),
        alpha,
        mkApp(sh, [
          for (final x in sxs.sublist(0, sxs.length - 2)) liftLooseBVars(x, 1),
          BVar(0),
          liftLooseBVars(c, 1),
        ]),
      );
      final symm = mkApp(Const(KName.parse('Eq.symm'), rh.levels), [
        alpha,
        a,
        b,
        p,
      ]);
      final result = mkApp(sh, [...sxs.sublist(0, sxs.length - 2), a, c]);
      return (
        mkApp(Const(KName.parse('Eq.subst'), rh.levels), [
          alpha,
          motive,
          b,
          a,
          symm,
          q,
        ]),
        result,
      );
    }
    // Order relations: `LE.le`/`LT.lt` at one carrier.
    final carrier = TypeChecker(env).whnf(rxs[0]);
    final lemma = _transitivity[(_carrierName(carrier), r, s)];
    if (lemma == null || env[KName.parse(lemma)] == null) {
      throw NotNative('a calculation chaining $r and $s here');
    }
    final b = rxs.last;
    // The result's relation is the strict one when either is: built from
    // that link's own head *and* its type and instance arguments (`LT.lt`
    // takes `instLTNat`, not the `≤` link's `instLENat`).
    final strict = r == 'LT.lt' || s == 'LT.lt';
    final (head, prefix) = !strict || r == 'LT.lt'
        ? (rh, rxs.sublist(0, rxs.length - 2))
        : (sh, sxs.sublist(0, sxs.length - 2));
    final result = mkApp(head, [...prefix, a, c]);
    return (
      mkApp(Const(KName.parse(lemma), const []), [a, b, c, p, q]),
      result,
    );
  }

  static String? _carrierName(Expr e) => e is Const ? '${e.name}' : null;

  /// The transitivity lemma for (carrier, first relation, second), each
  /// taking its three terms implicitly, then the two proofs. For [_chain].
  static const _transitivity = {
    ('Nat', 'LE.le', 'LE.le'): 'Nat.le_trans',
    ('Nat', 'LE.le', 'LT.lt'): 'Nat.lt_of_le_of_lt',
    ('Nat', 'LT.lt', 'LE.le'): 'Nat.lt_of_lt_of_le',
    ('Nat', 'LT.lt', 'LT.lt'): 'Nat.lt_trans',
    ('Int', 'LE.le', 'LE.le'): 'Int.le_trans',
    ('Int', 'LE.le', 'LT.lt'): 'Int.lt_of_le_of_lt',
    ('Int', 'LT.lt', 'LE.le'): 'Int.lt_of_lt_of_le',
    ('Int', 'LT.lt', 'LT.lt'): 'Int.lt_trans',
    ('Real', 'LE.le', 'LE.le'): 'ProofLang.Native.Real.le_trans',
    ('Real', 'LE.le', 'LT.lt'): 'ProofLang.Native.Real.lt_of_le_of_lt',
    ('Real', 'LT.lt', 'LE.le'): 'ProofLang.Native.Real.lt_of_lt_of_le',
    ('Real', 'LT.lt', 'LT.lt'): 'ProofLang.Native.Real.lt_trans',
  };
}
