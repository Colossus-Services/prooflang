// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../ir/ir_decl.dart';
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

/// A structured proof: each claim proved by its own plan (in the theorem's
/// context extended with the earlier claims), then [conclusion] closes the
/// goal with every claim available.
final class StepsPlan extends ProofPlan {
  final List<HavePlan> haves;
  final ProofPlan conclusion;

  const StepsPlan(this.haves, this.conclusion);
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
  /// Obligation id → the theorem that already states it.
  final Map<String, ConstRef> _theoremsByObligation = {};

  final DiagnosticSink _sink = DiagnosticSink();

  List<Diagnostic> get diagnostics => _sink.toList();

  /// Registers [theorem] as stating [obligationId] (the first one wins, so
  /// a theorem is never resolved against a later duplicate).
  void recordTheorem(String obligationId, ConstRef theorem) =>
      _theoremsByObligation.putIfAbsent(obligationId, () => theorem);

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
      case IrStrategyProof(:final name, :final span):
        final self = switch (o.origin) {
          TheoremOrigin(:final theorem) => theorem,
          InstanceLawOrigin() => null,
        };
        final earlier = _theoremsByObligation[o.id];
        if (earlier != null && earlier != self) return ReferencePlan(earlier);
        if (name != 'automatic' && span != null) {
          _sink.add(
            Diagnostic(
              ProofCodes.strategyFallback,
              span,
              "strategy '$name' is not implemented yet (Phase 5); the "
              'automatic portfolio is used instead',
            ),
          );
        }
        return const PortfolioPlan(automaticPortfolio);
    }
  }
}
