// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../diagnostics/diagnostic.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';
import '../source/source_file.dart';

/// How an obligation will be proved in the generated Lean
/// (`doc/proof_engine.md` §3). A plan is a *candidate*: nothing here is
/// trusted, and only the Lean kernel audit can make it verified.
@immutable
sealed class ProofPlan {
  const ProofPlan();
}

/// The author's `by:` block, passed through verbatim.
final class TacticPlan extends ProofPlan {
  final String text;

  /// Where [text] came from, so Lean errors inside it map to exact lines.
  final SourceSpan? span;

  /// A `mutual theorem`'s group (since 0.55.0), for a proof without Lean;
  /// Lean's code is [text] alone.
  final IrMutualTactics? mutual;

  const TacticPlan(this.text, this.span, {this.mutual});
}

/// Direct resolution: an earlier theorem states exactly this obligation
/// (same semantic hash, hence the same context), so it is applied to the
/// obligation's own context variables.
final class ReferencePlan extends ProofPlan {
  final ConstRef theorem;

  const ReferencePlan(this.theorem);
}

/// Try each tactic in turn; the first that closes the goal wins.
final class PortfolioPlan extends ProofPlan {
  final List<String> alternatives;

  /// The `t` of each `|t|` the goal or a hypothesis mentions (under the
  /// obligation's context; none under a binder of its own), for the
  /// alternative that gives `linarith` what `|·|` hides (since 0.27.0).
  final List<IrTerm> absoluteValues;

  /// The goal (under the obligation's context), when the planner knows it
  /// (since 0.38.0): code generation looks into it and the context for the
  /// supremum's alternative (`le_csSup`, `csSup_le`).
  final IrTerm? goal;

  const PortfolioPlan(
    this.alternatives, {
    this.absoluteValues = const [],
    this.goal,
  });
}

/// No proof was given: the declaration is emitted with `sorry` and stays
/// open (never verified).
final class SorryPlan extends ProofPlan {
  const SorryPlan();
}

/// `strategy induction(on = n)`: induction on [variable], each case closed
/// by the [alternatives] portfolio (with the induction hypothesis in
/// scope). [intro] are the leading `∀` variables to introduce first, by
/// name, when [variable] is one of them rather than a parameter.
final class InductionPlan extends ProofPlan {
  final String variable;
  final List<String> intro;
  final List<String> alternatives;

  /// User definitions occurring in the goal: each case is first tried with
  /// them unfolded (`simp_all [defs]`), which is what makes a recursive
  /// definition's equations available to close the cases.
  final List<ConstRef> unfold;

  const InductionPlan(
    this.variable,
    this.intro,
    this.alternatives, {
    this.unfold = const [],
  });
}

/// `strategy simplify(…)` / `strategy rewrite(…)`: `simp [lemmas]` or
/// `rw [lemmas]`, then whatever goals remain closed by [alternatives].
final class LemmaPlan extends ProofPlan {
  final LemmaTactic tactic;
  final List<IrLemmaRef> lemmas;
  final List<String> alternatives;

  const LemmaPlan(this.tactic, this.lemmas, this.alternatives);
}

/// `strategy search(depth, timeout)`: Lean-side best-first search
/// (`lib/src/lean/ProofLangSearch.lean`) over a tactic alphabet plus
/// steps built from [lemmas] (the lemma index's offer for the goal, and
/// the definitions it mentions, to unfold).
final class SearchPlan extends ProofPlan {
  final int depth;
  final Duration timeout;
  final List<IrLemmaRef> lemmas;

  /// The obligation's id (the semantic hash of its sequent): the key under
  /// which a found script is stored and replayed on later builds.
  final String obligationId;

  const SearchPlan(
    this.depth,
    this.timeout,
    this.lemmas, {
    this.obligationId = '',
  });

  static const defaultDepth = 3;
  static const defaultTimeout = Duration(seconds: 30);
}

enum LemmaTactic {
  simp('simp'),
  rewrite('rw');

  final String lean;

  const LemmaTactic(this.lean);
}

/// A structured proof: its steps in order (each claim proved by its own
/// plan, in the context the earlier steps leave), then [conclusion] closes
/// the goal with everything they added available.
final class StepsPlan extends ProofPlan {
  final List<StepPlan> steps;
  final ProofPlan conclusion;

  /// Whether [conclusion] is under the context the steps leave (a
  /// calculation, whose terms were elaborated with the claims in scope, or
  /// a goal the steps changed: `intro`, `obtain`, `use`) rather than under
  /// the theorem's context alone.
  final bool conclusionUnderSteps;

  /// The context the steps leave (the theorem's, then everything the steps
  /// added), which [conclusion] is planned under when
  /// [conclusionUnderSteps].
  final List<IrContextEntry> conclusionContext;

  /// The goal [conclusion] proves under [conclusionContext] when the steps
  /// changed it (`intro`, `obtain`, `use`); null when it is the theorem's.
  final IrTerm? conclusionGoal;

  const StepsPlan(
    this.steps,
    this.conclusion, {
    this.conclusionUnderSteps = false,
    this.conclusionContext = const [],
    this.conclusionGoal,
  });

  /// The claims among [steps].
  Iterable<HavePlan> get haves => steps.whereType<HavePlan>();
}

/// One step of a [StepsPlan].
sealed class StepPlan {
  /// The context the step runs in (the theorem's, then what the earlier
  /// steps added).
  List<IrContextEntry> get context;
}

/// `intro`: [entries] join [context].
final class IntroPlan extends StepPlan {
  final List<IrContextEntry> entries;
  @override
  final List<IrContextEntry> context;

  IntroPlan(this.entries, this.context);
}

/// `obtain`: the claim [statement] (`∃ x : T, P`) proved by [plan] under
/// [context]; then the witness [witness] and the fact join it, under the
/// one name of [hypotheses] or (since 0.28.0) in parts, one per name
/// ([IrObtain.parts]).
final class ObtainPlan extends StepPlan {
  final String witness;
  final List<String> hypotheses;
  final IrQuant statement;
  @override
  final List<IrContextEntry> context;
  final ProofPlan plan;

  /// The step's source (since 0.37.0), as [HavePlan.span].
  final SourceSpan? span;

  ObtainPlan(
    this.witness,
    this.hypotheses,
    this.statement,
    this.context,
    this.plan, {
    this.span,
  });
}

/// `suppose`: [entry] (`h : ¬G`) joins [context]; the goal becomes `False`.
final class SupposePlan extends StepPlan {
  final IrContextEntry entry;
  @override
  final List<IrContextEntry> context;

  SupposePlan(this.entry, this.context);
}

/// `cases h: P ∨ Q`: [disjunction] proved by [disjunctionPlan] under
/// [context], then the goal by [left] (with `h : P`) and [right] (`h : Q`).
final class CasesPlan extends ProofPlan {
  final String name;
  final IrBinary disjunction;
  final ProofPlan disjunctionPlan;
  final ProofPlan left;
  final ProofPlan right;
  final List<IrContextEntry> context;

  const CasesPlan(
    this.name,
    this.disjunction,
    this.disjunctionPlan,
    this.left,
    this.right,
    this.context,
  );
}

/// `induction n` (since 0.31.0): the goal at `n = 0`, [zeroGoal], by [zero]
/// under [context]; at `n = k + 1`, [succGoal], by [succ] under [context],
/// `k` ([predecessor]) and `ih : G(k)` ([hypothesis], of
/// [hypothesisType]). [variable]: `n`'s position in [context]; [natType]
/// the type ℕ (the predecessor's). Not [InductionPlan], `strategy
/// induction`'s, where Lean finds the cases' proofs.
final class InductionCasesPlan extends ProofPlan {
  /// [succGoal]'s casts of `n` pushed to the leaves (see
  /// [IrInductionProof.castsPushed]).
  final bool castsPushed;
  final int variable;
  final String predecessor;
  final String hypothesis;
  final IrTerm natType;
  final IrTerm zeroGoal;
  final IrTerm hypothesisType;
  final IrTerm succGoal;
  final ProofPlan zero;
  final ProofPlan succ;
  final List<IrContextEntry> context;

  const InductionCasesPlan(
    this.variable,
    this.predecessor,
    this.hypothesis,
    this.natType,
    this.zeroGoal,
    this.hypothesisType,
    this.succGoal,
    this.zero,
    this.succ,
    this.context, {
    required this.castsPushed,
  });

  /// The context of the `succ` case: [context], then `k : ℕ` and `ih`.
  List<IrContextEntry> get succContext => inductionSuccContext(
    context,
    predecessor,
    natType,
    hypothesis,
    hypothesisType,
  );
}

/// A mutual induction ([IrMutualInductionProof], since 0.53.0): in Lean,
/// `match t with`, one arm per constructor, each stating its hypotheses as
/// calls of the sibling theorems on the fields (a structural recursion
/// Lean checks), then [alternatives] with [unfold]'s equations, as
/// [InductionPlan]'s cases.
final class MutualInductionPlan extends ProofPlan {
  final IrMutualInductionProof proof;
  final List<ConstRef> unfold;
  final List<String> alternatives;

  const MutualInductionPlan(this.proof, this.unfold, this.alternatives);
}

/// `induction t` on a project inductive type (since 0.34.0): one plan per
/// constructor ([cases], in order), each under its case's context
/// ([IrStructuralCase.contextAfter]). [variable]: `t`'s position in
/// [context].
final class StructuralInductionPlan extends ProofPlan {
  final int variable;
  final ConstRef inductive;
  final List<IrStructuralCase> shapes;
  final List<ProofPlan> cases;
  final List<IrContextEntry> context;

  const StructuralInductionPlan(
    this.variable,
    this.inductive,
    this.shapes,
    this.cases,
    this.context,
  );
}

/// `cases n:` (since 0.33.0): one plan per case ([cases], the numerals'
/// then the last's), each under [caseContext]. The other fields as
/// [IrShapeCasesProof]'s.
final class ShapeCasesPlan extends ProofPlan {
  final int variable;
  final List<int> generalized;
  final String predecessor;
  final IrTerm natType;
  final List<IrShapeCase> shapes;
  final List<ProofPlan> cases;
  final List<IrContextEntry> context;

  const ShapeCasesPlan(
    this.variable,
    this.generalized,
    this.predecessor,
    this.natType,
    this.shapes,
    this.cases,
    this.context,
  );

  /// The number of numeral cases (`c` of `k + c`).
  int get offset => shapes.length - 1;

  /// The context case [i] proves its goal in.
  List<IrContextEntry> caseContext(int i) => shapeCaseContext(
    context,
    generalized,
    i == offset ? predecessor : null,
    natType,
    [for (final g in generalized) context[g].binder.name],
    shapes[i].hypotheses,
  );
}

/// [context], then (the last case of a `cases n:`) the predecessor
/// [predecessor] of [natType], then the generalized hypotheses again, under
/// [names], at [types] (`n` replaced). For [ShapeCasesPlan.caseContext]
/// and the planner's case obligations.
///
/// The originals at the positions [generalized] stay, so the entries keep
/// their positions, but as variables, not hypotheses: Lean has reverted
/// them, so nothing may name them (the portfolio's applied hypotheses, its
/// equations to rewrite by). The case's own copies are the hypotheses.
List<IrContextEntry> shapeCaseContext(
  List<IrContextEntry> context,
  List<int> generalized,
  String? predecessor,
  IrTerm natType,
  List<String> names,
  List<IrTerm> types,
) => [
  for (final (i, e) in context.indexed)
    generalized.contains(i)
        ? IrContextEntry(e.binder, ContextKind.variable)
        : e,
  if (predecessor != null)
    IrContextEntry(IrBinder(predecessor, natType), ContextKind.variable),
  for (var i = 0; i < names.length; i++)
    IrContextEntry(IrBinder(names[i], types[i]), ContextKind.hypothesis),
];

/// `induction n strong, ih:` (since 0.32.0): the goal by [body] under
/// [context] and `ih` ([hypothesis], of [hypothesisType], the goal at every
/// smaller number). [variable]: `n`'s position in [context]; [generalized]
/// the positions of the hypotheses that mention it
/// ([IrStrongInductionProof.generalized]).
final class StrongInductionPlan extends ProofPlan {
  final int variable;
  final String hypothesis;
  final IrTerm hypothesisType;
  final ProofPlan body;
  final List<IrContextEntry> context;
  final List<int> generalized;

  const StrongInductionPlan(
    this.variable,
    this.hypothesis,
    this.hypothesisType,
    this.body,
    this.context, {
    this.generalized = const [],
  });

  /// The context [body] proves the goal in: [context], then `ih`.
  List<IrContextEntry> get bodyContext => [
    ...context,
    IrContextEntry(
      IrBinder(hypothesis, hypothesisType),
      ContextKind.hypothesis,
    ),
  ];
}

/// [context], then the `succ` case's `k : ℕ` ([natType]) and its induction
/// hypothesis: the context [InductionCasesPlan.succ] is planned in, and the
/// codegen and the native build prove it in.
List<IrContextEntry> inductionSuccContext(
  List<IrContextEntry> context,
  String predecessor,
  IrTerm natType,
  String hypothesis,
  IrTerm hypothesisType,
) => [
  ...context,
  IrContextEntry(IrBinder(predecessor, natType), ContextKind.variable),
  IrContextEntry(IrBinder(hypothesis, hypothesisType), ContextKind.hypothesis),
];

/// `split`: the goal's parts, [leftGoal] by [left] and [rightGoal] by
/// [right], under [context]; `A ↔ B` ([iff]) as `A → B` and `B → A`.
final class SplitPlan extends ProofPlan {
  final bool iff;
  final IrTerm leftGoal;
  final IrTerm rightGoal;
  final ProofPlan left;
  final ProofPlan right;
  final List<IrContextEntry> context;

  const SplitPlan(
    this.leftGoal,
    this.rightGoal,
    this.left,
    this.right,
    this.context, {
    required this.iff,
  });
}

/// `use`: [witness] for the goal [existential] (`∃ x, P`), which becomes
/// [goal] (all under [context]).
final class UsePlan extends StepPlan {
  final IrTerm witness;
  final IrQuant existential;
  final IrTerm goal;
  @override
  final List<IrContextEntry> context;

  UsePlan(this.witness, this.existential, this.goal, this.context);
}

/// A calculation: each link `terms[i] ops[i] terms[i+1]` proved by its own
/// plan, all under [context].
final class CalcPlan extends ProofPlan {
  final List<IrTerm> terms;
  final List<IrBinaryOp> ops;
  final List<ProofPlan> links;
  final List<IrContextEntry> context;

  const CalcPlan(this.terms, this.ops, this.links, this.context);
}

/// One claim of a [StepsPlan].
final class HavePlan extends StepPlan {
  final String name;

  /// Under [context].
  final IrTerm statement;

  /// The theorem's context followed by what the earlier steps added.
  @override
  final List<IrContextEntry> context;
  final ProofPlan plan;

  /// The claim's source (since 0.37.0): its generated Lean lines map back to
  /// it, so a Lean error in its proof is reported at the claim.
  final SourceSpan? span;

  HavePlan(this.name, this.statement, this.context, this.plan, {this.span});
}

/// The `strategy automatic` portfolio, in order (cheap and specific first,
/// general search last). Every alternative must *close* the goal: the
/// generator wraps each as `(intros; tac; done)`, so a tactic that merely
/// makes progress cannot win and leave goals behind.
///
/// Versioned with the Mathlib pin: changing it changes which obligations
/// close, so it is part of the toolchain identity of verification records.
const List<String> automaticPortfolio = [
  'rfl',
  'assumption',
  'simp_all',
  'omega',
  'norm_num',
  'linarith',
  'nlinarith',
  'positivity',
  'ring',
  'aesop',
  // `field_simp` comes after all of these and the applied hypotheses: the
  // Lean generator emits it last (since 0.27.0).
];

/// Plans proofs for one build. Feed it each module's theorems in dependency
/// order with [recordTheorem], so direct resolution can find them.
final class ProofPlanner {
  /// Obligation id → the theorems that already state it, in recording
  /// order (the first visible one is cited).
  final Map<String, List<ConstRef>> _theoremsByObligation = {};

  final DiagnosticSink _sink = DiagnosticSink();

  List<Diagnostic> get diagnostics => _sink.toList();

  /// The lemma index: for each constant, the earlier theorems whose
  /// conclusion (after their leading `∀`) is an equation or `↔` whose left
  /// side is headed by that constant — the rewrite rules `simplify` can
  /// use when no `using` list is given.
  final Map<ConstRef, List<ConstRef>> _lemmasByHeadCache = {};

  /// The shape index: every earlier theorem with a specific enough
  /// conclusion, split into hypotheses and conclusion (see [_ShapeLemma]),
  /// so `search` can be offered the lemmas that *conclude* the goal — the
  /// ones `apply` can use — and not only rewrite rules.
  final List<_ShapeLemma> _shapeLemmasCache = [];

  /// User definitions generated so far (see [recordDefinition]).
  final Set<ConstRef> _definitions = {};

  /// Module → its direct imports, for the modules entered so far.
  final Map<String, List<String>> _importsCache = {};

  /// The modules whose theorems the current module can cite: itself and
  /// its transitive imports. Null before [enterModule]: everything (unit
  /// tests that plan without modules).
  Set<String>? _visibleResolved;

  /// Starts planning [module], which imports [imports]. Earlier theorems
  /// are offered (direct resolution, the lemma index) only from modules it
  /// can see, since the generated Lean can name nothing else.
  void enterModule(String module, List<String> imports) {
    _importsCache[module] = imports;
    final visible = <String>{};
    void visit(String m) {
      if (!visible.add(m)) return;
      for (final i in _importsCache[m] ?? const <String>[]) {
        visit(i);
      }
    }

    visit(module);
    _visibleResolved = visible;
  }

  bool _isVisible(ConstRef theorem) =>
      _visibleResolved?.contains(theorem.module) ?? true;

  /// Registers a user definition, so strategies may unfold it.
  void recordDefinition(ConstRef definition) => _definitions.add(definition);

  /// The constants of [term], in first-occurrence order.
  static List<ConstRef> _constantsOf(IrTerm term) {
    final found = <ConstRef>[];
    transformTerm(term, (t, _) {
      if (t is IrConst && !found.contains(t.ref)) found.add(t.ref);
      return null;
    });
    return found;
  }

  /// Registers [theorem] as stating [obligationId] (the earliest visible
  /// one is cited, so a theorem is never resolved against a later
  /// duplicate). With its [statement], it also joins the lemma index if it
  /// is a rewrite rule.
  void recordTheorem(
    String obligationId,
    ConstRef theorem, {
    IrTerm? statement,
    List<IrContextEntry> context = const [],
  }) {
    final stating = _theoremsByObligation.putIfAbsent(obligationId, () => []);
    if (!stating.contains(theorem)) stating.add(theorem);
    if (statement == null) return;
    final shape = _ShapeLemma.of(theorem, context, statement);
    if (shape != null && !_shapeLemmasCache.any((l) => l.theorem == theorem)) {
      _shapeLemmasCache.add(shape);
    }
    var s = statement;
    while (s is IrQuant && s.kind == IrQuantKind.forall) {
      s = s.body;
    }
    if (s is IrBinary && (s.op == IrBinaryOp.eq || s.op == IrBinaryOp.iff)) {
      final (head, _) = appSpine(s.left);
      if (head is IrConst) {
        final list = _lemmasByHeadCache.putIfAbsent(head.ref, () => []);
        if (!list.contains(theorem)) list.add(theorem);
      }
    }
  }

  /// Indexed lemmas whose head constant occurs in [goal] (excluding
  /// [self]), in the order they were recorded.
  List<IrLemmaRef> _indexedLemmasFor(IrTerm goal, ConstRef? self) {
    return [
      for (final c in _constantsOf(goal))
        for (final l in _lemmasByHeadCache[c] ?? const <ConstRef>[])
          if (l != self && _isVisible(l)) IrLemmaRef.proofLang(l),
    ];
  }

  /// At most this many lemmas are offered by shape: each adds `rw`,
  /// `simp only` and `apply` steps at every search node.
  static const maxShapeLemmas = 6;

  /// Lemmas whose conclusion matches [goal]'s (under [context]), best
  /// first: those whose hypotheses all match one of the goal's (so `apply`
  /// then `assumption` closes it), then by how many match, then the more
  /// specific conclusion. Excludes [self] and invisible theorems.
  List<IrLemmaRef> _shapeLemmasFor(
    IrTerm goal,
    List<IrContextEntry> context,
    ConstRef? self,
  ) {
    final target = _ShapeLemma.split(context, goal);
    final ranked = <(_ShapeLemma, int)>[];
    for (final l in _shapeLemmasCache) {
      if (l.theorem == self || !_isVisible(l.theorem)) continue;
      if (!_ShapeLemma.matches(l.conclusion, target.conclusion)) continue;
      final matched = l.hypotheses
          .where((h) => target.hypotheses.any((g) => _ShapeLemma.matches(h, g)))
          .length;
      // A variables-only conclusion says nothing by itself.
      if (l.generalConclusion && matched < l.hypotheses.length) continue;
      ranked.add((l, matched));
    }
    int rank((_ShapeLemma, int) e) =>
        (e.$2 == e.$1.hypotheses.length ? 1 << 20 : 0) +
        (e.$2 << 10) +
        e.$1.specificity;
    // Stable: equal ranks keep recording order.
    final indexed = ranked.indexed.toList()
      ..sort((a, b) {
        final c = rank(b.$2).compareTo(rank(a.$2));
        return c != 0 ? c : a.$1.compareTo(b.$1);
      });
    return [
      for (final (_, (l, _)) in indexed.take(maxShapeLemmas))
        IrLemmaRef.proofLang(l.theorem),
    ];
  }

  /// The leading `∀` variables of [goal] up to and including [variable]
  /// (empty if it is not among them — then it is a parameter).
  static List<String> _introsUpTo(IrTerm goal, String variable) {
    final names = <String>[];
    var s = goal;
    while (s is IrQuant && s.kind == IrQuantKind.forall) {
      names.add(s.binder.name);
      if (s.binder.name == variable) return names;
      s = s.body;
    }
    return const [];
  }

  /// Each link of [c] as an obligation of its own under [context], so
  /// direct resolution and every strategy apply per link.
  CalcPlan _calcPlan(
    IrCalcProof c,
    List<IrContextEntry> context,
    IrOrigin origin,
  ) => CalcPlan(c.terms, c.ops, [
    for (var i = 0; i < c.ops.length; i++)
      plan(
        IrObligation(
          id: c.ids[i],
          origin: origin,
          context: context,
          goal: IrBinary(c.ops[i], c.terms[i], c.terms[i + 1]),
          proof: c.proofs[i],
          span: c.span,
        ),
      ),
  ], List.unmodifiable(context));

  ProofPlan plan(IrObligation o) {
    switch (o.proof) {
      case null:
        return const SorryPlan();
      case final IrMutualInductionProof m:
        // The definitions the goal and the hypotheses mention: a case
        // unfolds the group's other definitions too (`size` and `sizeF`).
        final unfold = <ConstRef>[];
        for (final t in [
          o.goal,
          for (final c in m.cases) ...c.hypothesisTypes,
        ]) {
          for (final c in _constantsOf(t)) {
            if (_definitions.contains(c) && !unfold.contains(c)) unfold.add(c);
          }
        }
        return MutualInductionPlan(m, unfold, automaticPortfolio);
      case IrTacticProof(:final text, :final span, :final mutual):
        return TacticPlan(text, span, mutual: mutual);
      case IrStructuredProof(
        :final steps,
        :final conclusion,
        :final goal,
        :final goalId,
      ):
        // Each claim is planned as an obligation of its own, so direct
        // resolution and the strategies apply to it unchanged; `intro`,
        // `obtain` and `use` extend the context (or change the goal) for
        // the steps after them.
        final context = [...o.context];
        final planned = <StepPlan>[];
        for (final s in steps) {
          switch (s) {
            case IrHave h:
              final sub = IrObligation(
                id: h.id,
                origin: o.origin,
                context: List.of(context),
                goal: h.statement,
                proof: h.proof,
                span: h.span,
              );
              planned.add(
                HavePlan(
                  h.name,
                  h.statement,
                  sub.context,
                  plan(sub),
                  span: h.span,
                ),
              );
              context.add(
                IrContextEntry(
                  IrBinder(h.name, h.statement),
                  ContextKind.hypothesis,
                ),
              );
            case IrIntro(:final entries):
              planned.add(IntroPlan(entries, List.unmodifiable(context)));
              context.addAll(entries);
            case IrObtain ob:
              final sub = IrObligation(
                id: ob.id,
                origin: o.origin,
                context: List.of(context),
                goal: ob.statement,
                proof: ob.proof,
                span: ob.span,
              );
              planned.add(
                ObtainPlan(
                  ob.witness,
                  ob.hypotheses,
                  ob.statement,
                  sub.context,
                  plan(sub),
                  span: ob.span,
                ),
              );
              context.add(
                IrContextEntry(
                  IrBinder(ob.witness, ob.statement.binder.type),
                  ContextKind.variable,
                ),
              );
              // The fact, or each of its parts under its name (0.28.0).
              for (final (i, part) in ob.parts.indexed) {
                context.add(
                  IrContextEntry(
                    IrBinder(ob.hypotheses[i], part),
                    ContextKind.hypothesis,
                  ),
                );
              }
            case IrSuppose(:final entry):
              planned.add(SupposePlan(entry, List.unmodifiable(context)));
              context.add(entry);
            case IrUse(:final witness, :final existential, goal: final after):
              planned.add(
                UsePlan(
                  witness,
                  existential,
                  after,
                  List.unmodifiable(context),
                ),
              );
          }
        }
        // A goal the steps changed: the closing step proves it, as an
        // obligation of its own, in the context they leave.
        if (goal != null) {
          final closing = IrObligation(
            id: goalId!,
            origin: o.origin,
            context: List.unmodifiable(context),
            goal: goal,
            proof: conclusion,
            span: o.span,
          );
          return StepsPlan(
            planned,
            plan(closing),
            conclusionUnderSteps: true,
            conclusionContext: closing.context,
            conclusionGoal: goal,
          );
        }
        // A closing calculation was elaborated with the claims in scope, so
        // it is planned there.
        if (conclusion is IrCalcProof) {
          return StepsPlan(
            planned,
            _calcPlan(conclusion, context, o.origin),
            conclusionUnderSteps: true,
            conclusionContext: List.unmodifiable(context),
          );
        }
        // The goal itself is the theorem's: resolve it against the
        // original context (a theorem stating it has those parameters).
        final closing = IrObligation(
          id: o.id,
          origin: o.origin,
          context: o.context,
          goal: o.goal,
          proof: conclusion,
          span: o.span,
        );
        return StepsPlan(
          planned,
          plan(closing),
          conclusionContext: List.unmodifiable(context),
        );
      case final IrCalcProof c:
        return _calcPlan(c, o.context, o.origin);
      case final IrCasesProof c:
        // The disjunction an obligation of its own; each branch the goal
        // under the context and its case's hypothesis.
        final disjunction = plan(
          IrObligation(
            id: c.disjunctionId,
            origin: o.origin,
            context: o.context,
            goal: c.disjunction,
            proof: c.disjunctionProof,
            span: c.span,
          ),
        );
        ProofPlan branch(IrTerm fact, IrStructuredProof body, String side) =>
            plan(
              IrObligation(
                id: '${c.disjunctionId}:$side',
                origin: o.origin,
                context: [
                  ...o.context,
                  IrContextEntry(
                    IrBinder(c.name, fact),
                    ContextKind.hypothesis,
                  ),
                ],
                goal: shiftLooseBVars(o.goal, 1),
                proof: body,
                span: c.span,
              ),
            );
        return CasesPlan(
          c.name,
          c.disjunction,
          disjunction,
          branch(c.disjunction.left, c.left, 'left'),
          branch(c.disjunction.right, c.right, 'right'),
          List.unmodifiable(o.context),
        );
      case final IrStructuralInductionProof s:
        return StructuralInductionPlan(s.variable, s.inductive, s.cases, [
          for (final (i, c) in s.cases.indexed)
            plan(
              IrObligation(
                id: '${o.id}:${c.constructor.name}#$i',
                origin: o.origin,
                context: c.contextAfter(o.context),
                goal: c.goal,
                proof: c.proof,
                span: s.span,
              ),
            ),
        ], List.unmodifiable(o.context));
      case final IrShapeCasesProof s:
        // Each case an obligation of its own, under its context.
        final names = [for (final g in s.generalized) o.context[g].binder.name];
        return ShapeCasesPlan(
          s.variable,
          s.generalized,
          s.predecessor,
          s.natType,
          s.cases,
          [
            for (var i = 0; i < s.cases.length; i++)
              plan(
                IrObligation(
                  id: '${o.id}:case$i',
                  origin: o.origin,
                  context: shapeCaseContext(
                    o.context,
                    s.generalized,
                    i == s.offset ? s.predecessor : null,
                    s.natType,
                    names,
                    s.cases[i].hypotheses,
                  ),
                  goal: s.cases[i].goal,
                  proof: s.cases[i].proof,
                  span: s.span,
                ),
              ),
          ],
          List.unmodifiable(o.context),
        );
      case final IrStrongInductionProof s:
        // One case: the goal itself (under `ih`), as an obligation of its
        // own.
        final ih = IrContextEntry(
          IrBinder(s.hypothesis, s.hypothesisType),
          ContextKind.hypothesis,
        );
        return StrongInductionPlan(
          s.variable,
          s.hypothesis,
          s.hypothesisType,
          plan(
            IrObligation(
              id: '${o.id}:step',
              origin: o.origin,
              context: [...o.context, ih],
              goal: shiftLooseBVars(o.goal, 1),
              proof: s.body,
              span: s.span,
            ),
          ),
          List.unmodifiable(o.context),
          generalized: s.generalized,
        );
      case final IrInductionProof i:
        // Each case an obligation of its own: `zero` under the context,
        // `succ` under it, `k` and `ih`.
        final zero = plan(
          IrObligation(
            id: '${o.id}:zero',
            origin: o.origin,
            context: o.context,
            goal: i.zeroGoal,
            proof: i.zero,
            span: i.span,
          ),
        );
        final succ = plan(
          IrObligation(
            id: '${o.id}:succ',
            origin: o.origin,
            context: inductionSuccContext(
              o.context,
              i.predecessor,
              i.natType,
              i.hypothesis,
              i.hypothesisType,
            ),
            goal: i.succGoal,
            proof: i.succ,
            span: i.span,
          ),
        );
        return InductionCasesPlan(
          i.variable,
          i.predecessor,
          i.hypothesis,
          i.natType,
          i.zeroGoal,
          i.hypothesisType,
          i.succGoal,
          zero,
          succ,
          List.unmodifiable(o.context),
          castsPushed: i.castsPushed,
        );
      case final IrSplitProof s:
        ProofPlan part(IrTerm goal, IrStructuredProof body, String side) =>
            plan(
              IrObligation(
                id: '${o.id}:$side',
                origin: o.origin,
                context: o.context,
                goal: goal,
                proof: body,
                span: s.span,
              ),
            );
        return SplitPlan(
          s.leftGoal,
          s.rightGoal,
          part(s.leftGoal, s.left, 'left'),
          part(s.rightGoal, s.right, 'right'),
          List.unmodifiable(o.context),
          iff: s.iff,
        );
      case IrStrategyProof(:final name, :final args):
        final self = switch (o.origin) {
          TheoremOrigin(:final theorem) => theorem,
          InstanceLawOrigin() => null,
        };
        final earlier = _theoremsByObligation[o.id]
            ?.where(_isVisible)
            .firstOrNull;
        if (earlier != null && earlier != self) return ReferencePlan(earlier);
        switch (name) {
          case 'induction':
            final variable = (args['on']! as IrNameArg).value;
            return InductionPlan(
              variable,
              _introsUpTo(o.goal, variable),
              automaticPortfolio,
              unfold: [
                for (final c in _constantsOf(o.goal))
                  if (_definitions.contains(c)) c,
              ],
            );
          case 'simplify':
            final using = args['using'];
            return LemmaPlan(
              LemmaTactic.simp,
              using is IrLemmasArg
                  ? using.lemmas
                  : _indexedLemmasFor(o.goal, self),
              automaticPortfolio,
            );
          case 'rewrite':
            return LemmaPlan(
              LemmaTactic.rewrite,
              (args['using']! as IrLemmasArg).lemmas,
              automaticPortfolio,
            );
          case 'search':
            return SearchPlan(
              switch (args['depth']) {
                IrNatArg(:final value) => value.toInt(),
                _ => SearchPlan.defaultDepth,
              },
              switch (args['timeout']) {
                IrDurationArg(:final value) => value,
                _ => SearchPlan.defaultTimeout,
              },
              {
                // Lemmas that conclude the goal's shape, for `apply`, first
                // (since 0.40.0): ranked by how many of their premises the
                // hypotheses give, and the search tries them in this order.
                ..._shapeLemmasFor(o.goal, o.context, self),
                ..._indexedLemmasFor(o.goal, self),
                for (final c in _constantsOf(o.goal))
                  if (_definitions.contains(c)) IrLemmaRef.proofLang(c),
              }.toList(),
              obligationId: o.id,
            );
          case 'automatic':
            return PortfolioPlan(
              [
                // `P ∨ ¬P`, excluded middle (since 0.32.0: a `cases`
                // step's `Prime(m) ∨ ¬Prime(m)`), which no other alternative
                // proves for a defined `P`. Only for that goal, so other
                // portfolios stay as they were.
                if (o.goal
                    case IrBinary(
                      op: IrBinaryOp.or,
                      :final left,
                      right: IrUnary(op: IrUnaryOp.not, operand: final negated),
                    )
                    when negated == left)
                  'exact Classical.em _',
                ...automaticPortfolio,
                // A goal that mentions no variable (since 0.33.0: a `cases
                // n:` case `fib(1) < 2^1`), by evaluation, which nothing
                // above does for a defined function. Last: evaluating a large
                // number can run out of heartbeats, which `first` does not
                // catch. The Lean codegen emits it after its own additions
                // too (the applied hypotheses, `field_simp`, `subst_vars`).
                if (!hasLooseBVars(o.goal)) 'decide',
              ],
              absoluteValues: _absoluteValues(o.context, o.goal),
              goal: o.goal,
            );
        }
        // Strategy names are validated at elaboration, so this is a bug.
        throw StateError('no plan for strategy $name');
    }
  }

  /// The most `|t|` terms [_absoluteValues] collects for one obligation:
  /// each adds three facts to a `linarith` call (12 since 0.35.0, 8
  /// before: the product rule's last step has a dozen).
  static const _maxAbsoluteValues = 12;

  /// The `t` of each `|t|` in [goal] and in [context]'s hypotheses, as
  /// terms under the whole context (a hypothesis's own, shifted past the
  /// entries after it), distinct; those under a binder of their own (`∀ x,
  /// |x - a| < δ`) are left out, as they name no term of the context. The
  /// goal's first, then the hypotheses' from the latest (since 0.35.0;
  /// in the context's order before, so a long context's earliest filled
  /// [_maxAbsoluteValues] and the goal's own were left out: the steps just
  /// before a claim are those it builds on). For the automatic portfolio's
  /// `|·|` alternative.
  static List<IrTerm> _absoluteValues(
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final found = <IrTerm>[];
    void collect(IrTerm term, int shift) {
      visitTerm(term, (t, depth) {
        if (t is IrUnary && t.op == IrUnaryOp.abs && depth == 0) {
          final operand = shiftLooseBVars(t.operand, shift);
          if (!found.contains(operand)) found.add(operand);
        }
      });
    }

    collect(goal, 0);
    for (var i = context.length - 1; i >= 0; i--) {
      if (context[i].kind != ContextKind.hypothesis) continue;
      collect(context[i].binder.type, context.length - i);
    }
    return found.take(_maxAbsoluteValues).toList();
  }
}

/// A theorem as the shape index sees it: what it concludes, and what it
/// assumes. Both are patterns in which every *free* bound variable (a
/// parameter, a stripped `∀`) is a wildcard; only variables bound inside
/// the pattern (a `λ`, an inner quantifier) must correspond exactly. That
/// over-approximates (`f(x, x)` matches `f(a, b)`), which is fine: the
/// lemmas are candidates Lean tries, not facts.
///
/// Used by [ProofPlanner._shapeLemmasFor] to offer `search` the lemmas that
/// `apply` can use on a goal.
final class _ShapeLemma {
  final ConstRef theorem;
  final List<IrTerm> hypotheses;
  final IrTerm conclusion;

  /// The non-variable structure in [conclusion] (constants, literals,
  /// operators): a tie-breaker that prefers the more specific of two
  /// matching lemmas.
  final int specificity;

  _ShapeLemma(
    this.theorem,
    this.hypotheses,
    this.conclusion, {
    this.generalConclusion = false,
  }) : specificity = _specificity(conclusion);

  /// A conclusion of variables only (`a ≥ b`): it matches every goal of its
  /// relation, so the lemma is offered only when the goal supplies *all*
  /// its hypotheses (`p ≥ n` from `Prime(p)` and `p ∣ n! + 1`).
  final bool generalConclusion;

  /// The lemma for [theorem], or null when it is too general to be worth
  /// offering: a variables-only conclusion (`a = b`, a bare `p`; the root
  /// relation does not count, only its sides) with no specific hypothesis
  /// to narrow it down.
  static _ShapeLemma? of(
    ConstRef theorem,
    List<IrContextEntry> context,
    IrTerm statement,
  ) {
    final (:hypotheses, :conclusion) = split(context, statement);
    int sides(IrTerm t) => switch (t) {
      IrBinary(:final left, :final right) =>
        _specificity(left) + _specificity(right),
      _ => _specificity(t),
    };
    final general = sides(conclusion) == 0;
    if (general && !hypotheses.any((h) => sides(h) > 0)) return null;
    return _ShapeLemma(
      theorem,
      hypotheses,
      conclusion,
      generalConclusion: general,
    );
  }

  /// [goal]'s hypotheses (the context's, then the premises of its leading
  /// `∀`s and `→`s, and the bounds of bounded `∀`s) and its conclusion.
  static ({List<IrTerm> hypotheses, IrTerm conclusion}) split(
    List<IrContextEntry> context,
    IrTerm goal,
  ) {
    final hypotheses = [
      for (final e in context)
        if (e.kind == ContextKind.hypothesis) e.binder.type,
    ];
    var s = goal;
    while (true) {
      switch (s) {
        case IrQuant(kind: IrQuantKind.forall, :final bound, :final body):
          if (bound != null) hypotheses.add(bound);
          s = body;
        case IrBinary(op: IrBinaryOp.implies, :final left, :final right):
          hypotheses.add(left);
          s = right;
        default:
          return (hypotheses: hypotheses, conclusion: s);
      }
    }
  }

  /// Whether [pattern] matches [term]; [depth] counts the binders entered
  /// inside the pattern (bound variables below it are not wildcards).
  static bool matches(IrTerm pattern, IrTerm term, [int depth = 0]) {
    bool binder(IrBinder p, IrBinder t) => matches(p.type, t.type, depth);
    bool under(IrTerm p, IrTerm t) => matches(p, t, depth + 1);
    return switch ((pattern, term)) {
      (IrBVar(:final index), _) when index >= depth => true,
      (IrBVar(index: final a), IrBVar(index: final b)) => a == b,
      (IrConst(ref: final a), IrConst(ref: final b)) => a == b,
      (
        IrApp(fn: final pf, arg: final pa),
        IrApp(fn: final tf, arg: final ta),
      ) =>
        matches(pf, tf, depth) && matches(pa, ta, depth),
      (
        IrBinary(op: final po, left: final pl, right: final pr),
        IrBinary(op: final to, left: final tl, right: final tr),
      ) =>
        po == to && matches(pl, tl, depth) && matches(pr, tr, depth),
      (
        IrUnary(op: final po, operand: final p),
        IrUnary(op: final to, operand: final t),
      ) =>
        po == to && matches(p, t, depth),
      (IrCoe(term: final p), IrCoe(term: final t)) => matches(p, t, depth),
      (
        IrLam(binder: final pb, body: final p),
        IrLam(binder: final tb, body: final t),
      ) =>
        binder(pb, tb) && under(p, t),
      (
        IrPi(binder: final pb, body: final p),
        IrPi(binder: final tb, body: final t),
      ) =>
        binder(pb, tb) && under(p, t),
      (
        IrQuant(kind: final pk, binder: final pb, bound: null, body: final p),
        IrQuant(kind: final tk, binder: final tb, bound: null, body: final t),
      ) =>
        pk == tk && binder(pb, tb) && under(p, t),
      // Literals, sorts and the rest: exact (an over-strict answer only
      // offers fewer lemmas).
      _ => pattern == term,
    };
  }

  /// Counts the subterms that are neither variables nor application nodes
  /// (a call counts once, by its head): `?a ∣ ?b * ?c` has 2 (`∣`, `*`),
  /// `?a = ?b` has 1, of which [of] discounts the root relation.
  static int _specificity(IrTerm t) {
    var n = 0;
    transformTerm(t, (s, _) {
      if (s is! IrBVar && s is! IrApp) n++;
      return null;
    });
    return n;
  }
}
