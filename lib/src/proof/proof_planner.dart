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

  const TacticPlan(this.text, this.span);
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

  const PortfolioPlan(this.alternatives);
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

/// A structured proof: each claim proved by its own plan (in the theorem's
/// context extended with the earlier claims), then [conclusion] closes the
/// goal with every claim available.
final class StepsPlan extends ProofPlan {
  final List<HavePlan> haves;
  final ProofPlan conclusion;

  /// Whether [conclusion] is under the context *and the claims* (a
  /// calculation, whose terms were elaborated with the claims in scope)
  /// rather than under the theorem's context alone.
  final bool conclusionUnderClaims;

  const StepsPlan(
    this.haves,
    this.conclusion, {
    this.conclusionUnderClaims = false,
  });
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
final class HavePlan {
  final String name;

  /// Under [context].
  final IrTerm statement;

  /// The theorem's context followed by the earlier claims.
  final List<IrContextEntry> context;
  final ProofPlan plan;

  const HavePlan(this.name, this.statement, this.context, this.plan);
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
  }) {
    final stating = _theoremsByObligation.putIfAbsent(obligationId, () => []);
    if (!stating.contains(theorem)) stating.add(theorem);
    if (statement == null) return;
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
      case IrTacticProof(:final text, :final span):
        return TacticPlan(text, span);
      case IrStructuredProof(:final haves, :final conclusion):
        // Each claim is planned as an obligation of its own, so direct
        // resolution and the strategies apply to it unchanged.
        final context = [...o.context];
        final planned = <HavePlan>[];
        for (final h in haves) {
          final sub = IrObligation(
            id: h.id,
            origin: o.origin,
            context: List.of(context),
            goal: h.statement,
            proof: h.proof,
            span: h.span,
          );
          planned.add(HavePlan(h.name, h.statement, sub.context, plan(sub)));
          context.add(
            IrContextEntry(
              IrBinder(h.name, h.statement),
              ContextKind.hypothesis,
            ),
          );
        }
        // A closing calculation was elaborated with the claims in scope, so
        // it is planned there.
        if (conclusion is IrCalcProof) {
          return StepsPlan(
            planned,
            _calcPlan(conclusion, context, o.origin),
            conclusionUnderClaims: true,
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
        return StepsPlan(planned, plan(closing));
      case final IrCalcProof c:
        return _calcPlan(c, o.context, o.origin);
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
              [
                ..._indexedLemmasFor(o.goal, self),
                for (final c in _constantsOf(o.goal))
                  if (_definitions.contains(c)) IrLemmaRef.proofLang(c),
              ],
              obligationId: o.id,
            );
          case 'automatic':
            return const PortfolioPlan(automaticPortfolio);
        }
        // Strategy names are validated at elaboration, so this is a bug.
        throw StateError('no plan for strategy $name');
    }
  }
}
