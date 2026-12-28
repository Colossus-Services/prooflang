// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// IR declarations, proofs and obligations (`doc/ir_spec.md` §2.4–§3).
///
/// Telescopes: a declaration's parameters / context are a list of entries in
/// which entry `i` may refer to entries `0..i-1` as bound variables (the
/// nearest earlier entry is BVar 0). Everything after the telescope (a
/// statement, a field list, a value) is under all of its entries.
library;

import 'package:meta/meta.dart';

import '../source/source_file.dart';
import 'ir_ops.dart';
import 'ir_term.dart';

/// Whether a telescope entry is data, an assumption, or a class instance.
enum ContextKind {
  /// `x : T` where `T` is a type.
  variable,

  /// `h : P` where `P` is a proposition — an assumption.
  hypothesis,

  /// `[inst : Group G]` — found by Lean's typeclass search.
  instance,
}

@immutable
final class IrContextEntry {
  final IrBinder binder;
  final ContextKind kind;
  final SourceSpan? span;

  const IrContextEntry(this.binder, this.kind, {this.span});

  @override
  bool operator ==(Object other) =>
      other is IrContextEntry && other.kind == kind && other.binder == binder;

  @override
  int get hashCode => Object.hash(kind, binder);
}

/// How a proof was requested. Phase 2 only records it; running it is the
/// proof engine's job (Phase 3).
@immutable
sealed class IrProofSpec {
  final SourceSpan? span;

  const IrProofSpec({this.span});
}

/// `strategy name(arg = value, …)`.
final class IrStrategyProof extends IrProofSpec {
  final String name;
  final Map<String, IrStrategyArg> args;

  IrStrategyProof(this.name, Map<String, IrStrategyArg> args, {super.span})
    : args = Map.unmodifiable(args);
}

/// A structured proof: steps one by one, then the goal. Each step's terms
/// are under the obligation's context followed by what the earlier steps
/// added to it (a claim's hypothesis, introduced variables, an obtained
/// witness and fact), like a telescope.
final class IrStructuredProof extends IrProofSpec {
  final List<IrProofStep> steps;
  final IrProofSpec conclusion;

  /// The goal [conclusion] closes, under the context the steps leave, with
  /// its obligation id; null when only claims ([IrHave]) precede it, which
  /// leave the theorem's own goal (planned against the theorem's context,
  /// for direct resolution).
  final IrTerm? goal;
  final String? goalId;

  IrStructuredProof(
    List<IrProofStep> steps,
    this.conclusion, {
    this.goal,
    this.goalId,
    super.span,
  }) : steps = List.unmodifiable(steps);

  /// The claims among [steps].
  Iterable<IrHave> get haves => steps.whereType<IrHave>();
}

/// A step of an [IrStructuredProof].
@immutable
sealed class IrProofStep {
  const IrProofStep();
}

/// `intro x, h, …`: the goal's leading binders as [entries] (each under the
/// context before the step and the entries before it).
final class IrIntro extends IrProofStep {
  final List<IrContextEntry> entries;

  IrIntro(List<IrContextEntry> entries) : entries = List.unmodifiable(entries);
}

/// `obtain x ∈ T, h: P`: the claim [statement] (`∃ x : T, P`, under the
/// context), proved by [proof] (its obligation [id]); then the witness
/// [witness] `: T` and the fact `: P` join the context, under the one name
/// of [hypotheses].
///
/// In parts (since 0.28.0), `obtain x ∈ T, h₁: P₁, …, hₙ: Pₙ`: `P` is
/// `P₁ ∧ (P₂ ∧ … Pₙ)`, and each part joins under its name ([parts]).
final class IrObtain extends IrProofStep {
  final String witness;
  final List<String> hypotheses;
  final IrQuant statement;
  final IrProofSpec proof;
  final String id;
  final SourceSpan? span;

  IrObtain(
    this.witness,
    List<String> hypotheses,
    this.statement,
    this.proof, {
    required this.id,
    this.span,
  }) : hypotheses = List.unmodifiable(hypotheses);

  /// The fact's parts, one per name of [hypotheses], each as a context
  /// entry's type: [statement]'s body split at its `∧`s, `n − 1` of them
  /// (a last part that is an `∧` itself stays whole), part `i` under the
  /// context, the witness and the `i` parts before it.
  List<IrTerm> get parts => [
    for (final (i, p) in obtainedParts(
      statement.body,
      hypotheses.length,
    ).indexed)
      shiftLooseBVars(p, i),
  ];
}

/// [fact] split into [count] parts at its right-nested `∧`s (`P₁ ∧ (P₂ ∧
/// P₃)` into three), all under [fact]'s own context: what an `obtain` names
/// ([IrObtain.parts]).
List<IrTerm> obtainedParts(IrTerm fact, int count) {
  final parts = <IrTerm>[];
  var rest = fact;
  for (var i = 1; i < count; i++) {
    if (rest case IrBinary(op: IrBinaryOp.and, :final left, :final right)) {
      parts.add(left);
      rest = right;
    } else {
      throw StateError('an obtained fact with fewer than $count parts');
    }
  }
  return [...parts, rest];
}

/// `suppose h`: [entry] (`h : ¬G`, `G` the goal, under the context) joins
/// the context; the goal becomes `False`.
final class IrSuppose extends IrProofStep {
  final IrContextEntry entry;

  const IrSuppose(this.entry);
}

/// `cases h: P ∨ Q` (a closing step): [disjunction] (under the context)
/// proved by [disjunctionProof] (its obligation [disjunctionId]), then the
/// goal proved twice, by [left] with `h : P` and by [right] with `h : Q`
/// (each a structured proof under the context and `h`, its goal set).
final class IrCasesProof extends IrProofSpec {
  final String name;
  final IrBinary disjunction;
  final IrProofSpec disjunctionProof;
  final String disjunctionId;
  final IrStructuredProof left;
  final IrStructuredProof right;

  const IrCasesProof(
    this.name,
    this.disjunction,
    this.disjunctionProof,
    this.left,
    this.right, {
    required this.disjunctionId,
    super.span,
  });
}

/// `induction n` (a closing step, since 0.31.0): the goal proved for `n =
/// 0` by [zero] (of [zeroGoal], under the context) and for `n = k + 1` by
/// [succ] (of [succGoal], under the context, `k` named [predecessor] and
/// `ih : G(k)` named [hypothesis], its type [hypothesisType] under the
/// context and `k`). [variable] is `n`'s position in the context (0 the
/// first entry); no later entry mentions it. [natType] is ℕ, `n`'s type
/// and `k`'s.
///
/// [succGoal] has its casts of `n` at the leaves, `↑k + 1` for `↑n`
/// ([castsPushed] when there were any), where Lean's `induction` states
/// `↑(k + 1)`: Lean's `simp only [Nat.cast_succ]` turns the one into the
/// other (those casts only, as here), and the
/// native build proves it with `Nat.cast_succ`.
final class IrInductionProof extends IrProofSpec {
  final bool castsPushed;
  final int variable;
  final String predecessor;
  final String hypothesis;
  final IrTerm natType;
  final IrTerm zeroGoal;
  final IrTerm hypothesisType;
  final IrTerm succGoal;
  final IrStructuredProof zero;
  final IrStructuredProof succ;

  const IrInductionProof(
    this.variable,
    this.predecessor,
    this.hypothesis,
    this.natType,
    this.zeroGoal,
    this.hypothesisType,
    this.succGoal,
    this.zero,
    this.succ, {
    required this.castsPushed,
    super.span,
  });
}

/// `strategy induction(on = t)` on a `mutual theorem` (since 0.53.0): a
/// mutual induction over the block of [inductive], whose theorem's context
/// is `t`, last, after the group's shared variables (since 0.68.0; none
/// before, see [IrMutualMember.shared]). The goal is proved once per constructor of [inductive]
/// ([cases], in the type's order), each case given, for every field that is
/// a value of a type of the block, the sibling theorem about that type at
/// the field (the induction hypotheses: a recursive call Lean checks is
/// structural, or the block recursor's minor premises without Lean).
final class IrMutualInductionProof extends IrProofSpec {
  final ConstRef inductive;
  final List<IrMutualCase> cases;

  /// Every theorem of the group a mutual induction can use (about one
  /// variable of a type of the block), this one included: their
  /// statements are the block recursor's motives, their cases its minor
  /// premises (a proof without Lean proves them all).
  final List<IrMutualMember> members;

  IrMutualInductionProof(
    this.inductive,
    List<IrMutualCase> cases,
    List<IrMutualMember> members, {
    super.span,
  }) : cases = List.unmodifiable(cases),
       members = List.unmodifiable(members);
}

/// A theorem of a mutual induction's group
/// ([IrMutualInductionProof.members]): [theorem], about [inductive], its
/// context [context] (the one variable), [statement] under it, and its
/// [cases].
///
/// Since 0.66.0, the variable may follow [shared] parameters, the same in
/// every member of the group (`mutual theorem count_copy(α: Type, r:
/// Rose(α))`): [context], [statement] and [cases] are then under them,
/// which stay the outermost binders (the variable's type may mention
/// them). Empty otherwise, as before.
final class IrMutualMember {
  final ConstRef theorem;
  final ConstRef inductive;
  final List<IrContextEntry> shared;
  final List<IrContextEntry> context;
  final IrTerm statement;
  final List<IrMutualCase> cases;

  IrMutualMember(
    this.theorem,
    this.inductive,
    List<IrContextEntry> context,
    this.statement,
    List<IrMutualCase> cases, {
    List<IrContextEntry> shared = const [],
  }) : shared = List.unmodifiable(shared),
       context = List.unmodifiable(context),
       cases = List.unmodifiable(cases);
}

/// One case of an [IrMutualInductionProof]: the constructor [constructor],
/// its fields under [fieldNames] at [fieldTypes] (each under the fields
/// before it), the hypotheses (one per field of a type of the block that a
/// sibling theorem is about: [hypothesisFields] the field's index,
/// [hypothesisTheorems] the sibling, [hypothesisTypes] its statement at
/// the field, under the fields and the hypotheses before it), and [goal],
/// the theorem's statement at the constructor applied to the fields (under
/// the fields and all the hypotheses).
final class IrMutualCase {
  final ConstRef constructor;
  final List<String> fieldNames;
  final List<IrTerm> fieldTypes;
  final List<int> hypothesisFields;
  final List<ConstRef> hypothesisTheorems;
  final List<IrTerm> hypothesisTypes;
  final IrTerm goal;

  IrMutualCase(
    this.constructor,
    List<String> fieldNames,
    List<IrTerm> fieldTypes,
    List<int> hypothesisFields,
    List<ConstRef> hypothesisTheorems,
    List<IrTerm> hypothesisTypes,
    this.goal,
  ) : fieldNames = List.unmodifiable(fieldNames),
      fieldTypes = List.unmodifiable(fieldTypes),
      hypothesisFields = List.unmodifiable(hypothesisFields),
      hypothesisTheorems = List.unmodifiable(hypothesisTheorems),
      hypothesisTypes = List.unmodifiable(hypothesisTypes);

  /// The context of this case's goal: the fields (variables), then the
  /// hypotheses, named `ih₁`, `ih₂`, … ([hypothesisName]).
  List<IrContextEntry> get context => [
    for (var i = 0; i < fieldNames.length; i++)
      IrContextEntry(
        IrBinder(fieldNames[i], fieldTypes[i]),
        ContextKind.variable,
      ),
    for (var i = 0; i < hypothesisTypes.length; i++)
      IrContextEntry(
        IrBinder(hypothesisName(i), hypothesisTypes[i]),
        ContextKind.hypothesis,
      ),
  ];

  /// The name of hypothesis [i] (from 0): `ih₁`, `ih₂`, …
  static String hypothesisName(int i) {
    const digits = '₀₁₂₃₄₅₆₇₈₉';
    final n = '${i + 1}';
    return 'ih${[for (final c in n.split('')) digits[int.parse(c)]].join()}';
  }
}

/// `induction t` on a project inductive type (a closing step, since
/// 0.34.0): the goal proved once per constructor ([cases], in the type's
/// order). [variable] is `t`'s position in the context; no later entry
/// mentions it. [inductive] is the type.
final class IrStructuralInductionProof extends IrProofSpec {
  final int variable;
  final ConstRef inductive;
  final List<IrStructuralCase> cases;

  IrStructuralInductionProof(
    this.variable,
    this.inductive,
    List<IrStructuralCase> cases, {
    super.span,
  }) : cases = List.unmodifiable(cases);
}

/// One case of an [IrStructuralInductionProof]: the constructor
/// [constructor], its fields under [fieldNames] at [fieldTypes] (each under
/// the context and the fields before it), the induction hypotheses under
/// [hypothesisNames] at [hypothesisTypes] (the goal at each recursive
/// field, under the context, the fields and the hypotheses before it),
/// [goal] at the constructor applied to the fields (under all of them),
/// and [proof] of it.
final class IrStructuralCase {
  final ConstRef constructor;
  final List<String> fieldNames;
  final List<IrTerm> fieldTypes;
  final List<String> hypothesisNames;
  final List<IrTerm> hypothesisTypes;
  final IrTerm goal;
  final IrStructuredProof proof;

  IrStructuralCase(
    this.constructor,
    List<String> fieldNames,
    List<IrTerm> fieldTypes,
    List<String> hypothesisNames,
    List<IrTerm> hypothesisTypes,
    this.goal,
    this.proof,
  ) : fieldNames = List.unmodifiable(fieldNames),
      fieldTypes = List.unmodifiable(fieldTypes),
      hypothesisNames = List.unmodifiable(hypothesisNames),
      hypothesisTypes = List.unmodifiable(hypothesisTypes);

  /// The context of this case: [context], then the fields (variables),
  /// then the induction hypotheses.
  List<IrContextEntry> contextAfter(List<IrContextEntry> context) => [
    ...context,
    for (var i = 0; i < fieldNames.length; i++)
      IrContextEntry(
        IrBinder(fieldNames[i], fieldTypes[i]),
        ContextKind.variable,
      ),
    for (var i = 0; i < hypothesisNames.length; i++)
      IrContextEntry(
        IrBinder(hypothesisNames[i], hypothesisTypes[i]),
        ContextKind.hypothesis,
      ),
  ];
}

/// `cases n:` (a closing step, since 0.33.0): the goal proved once per
/// shape of `n` ([cases]: `0`, …, `c − 1`, then `k + c` with `k` named
/// [predecessor], of [natType]). [variable] is `n`'s position in the
/// context (0 the first entry); no later variable mentions it, and the
/// hypotheses that do, at the positions [generalized], come again in each
/// case with `n` replaced (as Lean's `match` after `revert`).
final class IrShapeCasesProof extends IrProofSpec {
  final int variable;
  final List<int> generalized;
  final String predecessor;
  final IrTerm natType;

  /// The numerals' cases in order, then the last (`k + c`), `c` the
  /// numerals' number.
  final List<IrShapeCase> cases;

  IrShapeCasesProof(
    this.variable,
    List<int> generalized,
    this.predecessor,
    this.natType,
    List<IrShapeCase> cases, {
    super.span,
  }) : generalized = List.unmodifiable(generalized),
       cases = List.unmodifiable(cases);

  /// The number of numeral cases (`c` of `k + c`).
  int get offset => cases.length - 1;
}

/// One case of an [IrShapeCasesProof]: [hypotheses], the generalized
/// hypotheses' types with `n` replaced (each under the context, `k` in the
/// last case, and the ones before it), [goal] under all of them, and
/// [proof] of it.
final class IrShapeCase {
  final List<IrTerm> hypotheses;
  final IrTerm goal;
  final IrStructuredProof proof;

  IrShapeCase(List<IrTerm> hypotheses, this.goal, this.proof)
    : hypotheses = List.unmodifiable(hypotheses);
}

/// `induction n strong, ih:` (a closing step, since 0.32.0): the goal
/// proved by [body] under the context and `ih` (named [hypothesis], of
/// [hypothesisType]: `∀ k : ℕ, k < n → G(k)` under the context), the goal
/// itself unchanged. [variable] is `n`'s position in the context (0 the
/// first entry); no later variable mentions it. [generalized]: the
/// positions of the hypotheses that do, `Hᵢ(n)`, premises of `ih` at each
/// smaller `k` (`∀ k, k < n → H₁(k) → … → G(k)`), as Lean's `induction`
/// generalizes them.
final class IrStrongInductionProof extends IrProofSpec {
  final int variable;
  final String hypothesis;
  final IrTerm hypothesisType;
  final IrStructuredProof body;
  final List<int> generalized;

  IrStrongInductionProof(
    this.variable,
    this.hypothesis,
    this.hypothesisType,
    this.body, {
    List<int> generalized = const [],
    super.span,
  }) : generalized = List.unmodifiable(generalized);
}

/// `split` (a closing step): the goal `A ∧ B` proved by [left] (of `A`)
/// and [right] (of `B`), or `A ↔ B` by [left] (of `A → B`) and [right] (of
/// `B → A`, [iff]); each a structured proof under the context, its goal
/// set.
final class IrSplitProof extends IrProofSpec {
  final bool iff;

  /// The parts (`A` and `B`, or `A → B` and `B → A`), under the context:
  /// what [left] and [right] start from.
  final IrTerm leftGoal;
  final IrTerm rightGoal;
  final IrStructuredProof left;
  final IrStructuredProof right;

  const IrSplitProof(
    this.leftGoal,
    this.rightGoal,
    this.left,
    this.right, {
    required this.iff,
    super.span,
  });
}

/// `use e`: [witness] (under the context) for the goal [existential] (`∃ x,
/// P`, as the goal unfolds to it), which becomes [goal] (`P` of it, under
/// the same context).
final class IrUse extends IrProofStep {
  final IrTerm witness;
  final IrQuant existential;
  final IrTerm goal;

  const IrUse(this.witness, this.existential, this.goal);
}

/// A calculation: `terms[0] ops[0] terms[1] ops[1] … terms[n]`, each link
/// proved by [proofs] (its obligation id in [ids]). Terms are under the
/// context the calculation proves its goal in.
final class IrCalcProof extends IrProofSpec {
  final List<IrTerm> terms;
  final List<IrBinaryOp> ops;
  final List<IrProofSpec> proofs;
  final List<String> ids;

  IrCalcProof(
    List<IrTerm> terms,
    List<IrBinaryOp> ops,
    List<IrProofSpec> proofs,
    List<String> ids, {
    super.span,
  }) : terms = List.unmodifiable(terms),
       ops = List.unmodifiable(ops),
       proofs = List.unmodifiable(proofs),
       ids = List.unmodifiable(ids),
       assert(terms.length == ops.length + 1),
       assert(ops.length == proofs.length && ops.length == ids.length);
}

/// `have name: statement`, proved by [proof].
final class IrHave extends IrProofStep {
  final String name;
  final IrTerm statement;
  final IrProofSpec proof;

  /// The claim's obligation id: the semantic hash of its sequent (the
  /// theorem's context, the earlier claims, ⊢ [statement]), so the planner
  /// can resolve it directly against a theorem that states it.
  final String id;
  final SourceSpan? span;

  const IrHave(
    this.name,
    this.statement,
    this.proof, {
    required this.id,
    this.span,
  });
}

/// A strategy argument value (`language_spec.md` §6: naturals, durations,
/// identifiers).
@immutable
sealed class IrStrategyArg {
  const IrStrategyArg();
}

final class IrNatArg extends IrStrategyArg {
  final BigInt value;

  const IrNatArg(this.value);
}

/// `using = [l₁, l₂]`: the lemmas a `simplify`/`rewrite` strategy uses.
final class IrLemmasArg extends IrStrategyArg {
  final List<IrLemmaRef> lemmas;

  IrLemmasArg(List<IrLemmaRef> lemmas) : lemmas = List.unmodifiable(lemmas);
}

/// A lemma named in a strategy: a ProofLang declaration ([ref]), or a Lean
/// constant written by its Lean name ([leanName], e.g. `Nat.add_comm`),
/// which Lean checks.
@immutable
final class IrLemmaRef {
  final ConstRef? ref;
  final String? leanName;

  const IrLemmaRef.proofLang(ConstRef this.ref) : leanName = null;

  const IrLemmaRef.lean(String this.leanName) : ref = null;

  // Value equality, so lemma lists from several indexes can be deduplicated.
  @override
  bool operator ==(Object other) =>
      other is IrLemmaRef && other.ref == ref && other.leanName == leanName;

  @override
  int get hashCode => Object.hash(ref, leanName);
}

final class IrDurationArg extends IrStrategyArg {
  final Duration value;

  const IrDurationArg(this.value);
}

final class IrNameArg extends IrStrategyArg {
  final String value;

  const IrNameArg(this.value);
}

/// `by:` — opaque Lean tactic text (the `LeanRaw` of `ir_spec.md` §3.3).
final class IrTacticProof extends IrProofSpec {
  final String text;

  /// For a `mutual theorem`'s block (since 0.55.0), its group: what a
  /// proof without Lean needs to run the blocks of the whole group at once
  /// (Lean gets [text] alone, as for any other block).
  final IrMutualTactics? mutual;

  const IrTacticProof(this.text, {this.mutual, super.span});
}

/// The group of a `mutual theorem` proved by a `by:` block (since 0.55.0,
/// [IrTacticProof.mutual]): its theorems ([members], as a mutual
/// induction's: statement and cases each) and each one's block ([texts],
/// by theorem; one without a block is missing). Without Lean the group is
/// proved by the block recursor, the group's statements its motives, each
/// constructor case by the arm of its theorem's `match` for it: a call of
/// a theorem of the group on a field is that field's hypothesis.
final class IrMutualTactics {
  final ConstRef theorem;
  final List<IrMutualMember> members;
  final Map<ConstRef, String> texts;

  IrMutualTactics(
    this.theorem,
    List<IrMutualMember> members,
    Map<ConstRef, String> texts,
  ) : members = List.unmodifiable(members),
      texts = Map.unmodifiable(texts);
}

/// Where an obligation comes from.
@immutable
sealed class IrOrigin {
  const IrOrigin();
}

final class TheoremOrigin extends IrOrigin {
  final ConstRef theorem;

  const TheoremOrigin(this.theorem);
}

final class InstanceLawOrigin extends IrOrigin {
  final ConstRef instance;
  final String law;

  const InstanceLawOrigin(this.instance, this.law);
}

enum ObligationStatus {
  /// No proof was given.
  open,

  /// A proof spec is attached but has not been checked by Lean.
  candidate,
}

/// `context ⊢ goal`. [id] is the semantic hash of the closed goal, so equal
/// goals share an id (and, later, a proof).
@immutable
final class IrObligation {
  final String id;
  final IrOrigin origin;
  final List<IrContextEntry> context;
  final IrTerm goal;
  final IrProofSpec? proof;
  final SourceSpan? span;

  IrObligation({
    required this.id,
    required this.origin,
    required List<IrContextEntry> context,
    required this.goal,
    this.proof,
    this.span,
  }) : context = List.unmodifiable(context);

  ObligationStatus get status =>
      proof == null ? ObligationStatus.open : ObligationStatus.candidate;
}

@immutable
sealed class IrDecl {
  final ConstRef ref;
  final SourceSpan? span;

  const IrDecl(this.ref, {this.span});
}

/// `definition`: `value : type` under [params].
final class IrDefinition extends IrDecl {
  final List<IrContextEntry> params;
  final IrTerm type;
  final IrTerm value;

  /// Whether [value] refers to the definition itself.
  final bool recursive;

  /// `termination_by` measure (under [params]) and `decreasing_by` tactics,
  /// for recursion Lean cannot see is structural. Not part of the hash:
  /// they say how Lean accepts the definition, not what it means.
  final IrTerm? terminationBy;
  final IrTacticProof? decreasingBy;

  /// The `mutual definition` group this definition belongs to (since
  /// 0.53.0), numbered in its module, or null when it is not mutual: a run
  /// of consecutive `mutual definition`s in the source, emitted together,
  /// whose members may call each other. Not part of the hash, like
  /// [recursive]: the calls themselves are.
  final int? mutualGroup;

  /// Whether this definition is part of a [mutualGroup].
  bool get mutual => mutualGroup != null;

  IrDefinition(
    super.ref, {
    required List<IrContextEntry> params,
    required this.type,
    required this.value,
    this.recursive = false,
    this.terminationBy,
    this.decreasingBy,
    this.mutualGroup,
    super.span,
  }) : params = List.unmodifiable(params);
}

final class IrTheorem extends IrDecl {
  final List<IrContextEntry> context;
  final IrTerm statement;
  final IrProofSpec? proof;

  /// The `mutual theorem` group this theorem belongs to (since 0.53.0),
  /// numbered in its module, or null when it is not mutual: a run of
  /// consecutive `mutual theorem`s in the source (a `proof` or any other
  /// declaration ends it), proved together, each proof citing the others
  /// on the parts (a mutual induction). Not part of the hash: it says how
  /// the proofs are checked, not what is stated.
  final int? mutualGroup;

  /// Whether this theorem is part of a [mutualGroup].
  bool get mutual => mutualGroup != null;

  IrTheorem(
    super.ref, {
    required List<IrContextEntry> context,
    required this.statement,
    this.proof,
    this.mutualGroup,
    super.span,
  }) : context = List.unmodifiable(context);

  IrTheorem withProof(IrProofSpec proof) => IrTheorem(
    ref,
    context: context,
    statement: statement,
    proof: proof,
    mutualGroup: mutualGroup,
    span: span,
  );
}

final class IrAxiom extends IrDecl {
  final List<IrContextEntry> context;
  final IrTerm statement;

  IrAxiom(
    super.ref, {
    required List<IrContextEntry> context,
    required this.statement,
    super.span,
  }) : context = List.unmodifiable(context);
}

/// A Lean/Mathlib constant given a ProofLang name and type: [leanName]
/// applied to [params] has type [type]. The Lean backend checks that claim,
/// so an extern can never assume anything Lean does not provide.
final class IrExtern extends IrDecl {
  final List<IrContextEntry> params;
  final IrTerm type;

  /// Fully qualified Lean name, e.g. `Nat.Prime`.
  final String leanName;

  /// The Lean module defining it, imported by generated code (optional:
  /// without it, the constant must come from the default imports).
  final String? leanModule;

  /// `extern class`: a Lean typeclass, whose binders are instance binders.
  final bool isClass;

  /// What the Lean constant applied to [params] unfolds to (`extern …
  /// unfolds to body`, since 0.65.0), under [params]; null for an opaque
  /// extern. ProofLang's unifier unfolds it where Lean's would
  /// (`Function.RightInverse g f` is `LeftInverse f g`), only once
  /// structural unification fails; the Lean backend checks the claim
  /// (`rfl`). It is a checked fact about the constant, not part of its
  /// identity: the semantic hash leaves it out.
  final IrTerm? value;

  /// The structure field this extern projects (`extern … projects field N
  /// of Ctor`, since 0.85.0), when the Lean constant is a structure's
  /// projection function (`PLift.down`); null otherwise. ProofLang's
  /// unifier reduces it at its constructor, as Lean's does (`PLiftDown(
  /// PLiftUp(x))` is `x`), only once structural unification fails; the
  /// Lean backend checks the claim (`rfl`). As [value], a checked fact
  /// about the constant, not part of its identity: the semantic hash
  /// leaves it out.
  final IrExternProjection? projection;

  /// The Lean constant's universe parameters, in Lean's order, when the
  /// extern declares them (`extern Small.{w, v}(α: Type(v)) → Prop`, since
  /// 0.142.0), so that a use may state its levels (`Small.{w, v}(α)`,
  /// [IrConst.levels]); empty for any other extern, whose levels Lean
  /// infers at each use.
  final List<String> levelParams;

  IrExtern(
    super.ref, {
    required List<IrContextEntry> params,
    required this.type,
    required this.leanName,
    this.leanModule,
    this.isClass = false,
    this.value,
    this.projection,
    List<String> levelParams = const [],
    super.span,
  }) : params = List.unmodifiable(params),
       levelParams = List.unmodifiable(levelParams);

  /// This extern without its [value] (opaque): what a bulk import keeps
  /// when the value does not read back (`ImportedModule.withoutUnfoldings`).
  /// Its [projection] stays: a claim about the constant Lean itself makes,
  /// whose reading back needs only the constructor's name.
  IrExtern get opaque => withValue(null);

  /// This extern unfolding to [value], or opaque without one (since 0.148.0:
  /// `ImportedModule.leavingProofs`).
  IrExtern withValue(IrTerm? value) => IrExtern(
    ref,
    params: params,
    type: type,
    leanName: leanName,
    leanModule: leanModule,
    isClass: isClass,
    value: value,
    projection: projection,
    levelParams: levelParams,
    span: span,
  );

  /// This extern, without its [projection] when that names a constructor
  /// in [removed]; else itself. What a bulk import keeps when it drops the
  /// constructor (`ImportedModule.without`): the clause is no dependency,
  /// as an unfolding is not, and any term holding the redex mentions the
  /// constructor, so it is dropped too.
  IrExtern withoutProjectionAt(Set<ConstRef> removed) {
    final p = projection;
    if (p == null || !removed.contains(p.constructor)) return this;
    return IrExtern(
      ref,
      params: params,
      type: type,
      leanName: leanName,
      leanModule: leanModule,
      isClass: isClass,
      value: value,
      levelParams: levelParams,
      span: span,
    );
  }
}

/// What a projection extern projects ([IrExtern.projection], since
/// 0.85.0): the field at index [field] (from 0) of [constructor]'s fields,
/// which are its parameters after the structure's. The extern's own
/// parameters are the structure's, the structure value (`self`), then (since
/// 0.144.0) the field's own [arguments], when it is a function.
@immutable
final class IrExternProjection {
  /// The structure's constructor (an extern too: `PLiftUp`).
  final ConstRef constructor;

  /// The field's index among the constructor's fields, from 0.
  final int field;

  /// How many of the extern's parameters come after the structure value
  /// (since 0.144.0): the arguments of a field that is a function, which its
  /// extern takes as parameters (`F.obj X`: one, `X`). 0 for a field that is
  /// none.
  final int arguments;

  const IrExternProjection(this.constructor, this.field, {this.arguments = 0});

  /// The structure's parameter count, of an extern that takes [paramCount]
  /// parameters: all but the structure value and the [arguments].
  int structureParams(int paramCount) => paramCount - 1 - arguments;

  @override
  bool operator ==(Object other) =>
      other is IrExternProjection &&
      other.constructor == constructor &&
      other.field == field &&
      other.arguments == arguments;

  @override
  int get hashCode => Object.hash(constructor, field, arguments);
}

/// A reusable proposition template.
final class IrLaw extends IrDecl {
  final List<IrContextEntry> params;
  final IrTerm statement;

  IrLaw(
    super.ref, {
    required List<IrContextEntry> params,
    required this.statement,
    super.span,
  }) : params = List.unmodifiable(params);

  /// The law as Lean declares it: the definition `λ params, statement` of
  /// type `Prop`. The one form native compilation (`build --native`) and
  /// offline linking both use, so a native law certificate links.
  IrDefinition get asDefinition =>
      IrDefinition(ref, params: params, type: IrSort.prop, value: statement);
}

enum FieldKind { data, law }

/// A structure field. Its [type] is under the structure's parameters and all
/// earlier fields (the nearest earlier field is BVar 0).
@immutable
final class IrField {
  final String name;
  final IrTerm type;
  final FieldKind kind;

  const IrField(this.name, this.type, this.kind);
}

final class IrStructure extends IrDecl {
  final List<IrContextEntry> params;

  /// Parent structures (closed under [params]); their fields come first in
  /// [fields], already instantiated.
  final List<IrTerm> parents;
  final List<IrField> fields;

  /// The universe the structure lives in.
  final IrSort sort;

  /// A typeclass (`class Name: …`): Lean `class`, instances found by
  /// instance search, fields usable as global functions.
  final bool isClass;

  IrStructure(
    super.ref, {
    required List<IrContextEntry> params,
    required List<IrTerm> parents,
    required List<IrField> fields,
    required this.sort,
    this.isClass = false,
    super.span,
  }) : params = List.unmodifiable(params),
       parents = List.unmodifiable(parents),
       fields = List.unmodifiable(fields);

  IrField? field(String name) {
    for (final f in fields) {
      if (f.name == name) return f;
    }
    return null;
  }
}

/// An inductive type (Lean's `inductive`): values are built only by
/// [constructors]. Constructor fields are under [params] and the earlier
/// fields of the same constructor; the type may occur in them (recursion),
/// which Lean checks is strictly positive.
final class IrInductive extends IrDecl {
  final List<IrContextEntry> params;
  final List<IrConstructor> constructors;

  /// The type after the parameters (under them): `Type`, or for an indexed
  /// family a Π over the indices (`ℕ → Type`).
  final IrTerm type;

  /// Part of a `mutual` group (consecutive members are emitted together).
  final bool mutual;

  IrInductive(
    super.ref, {
    required List<IrContextEntry> params,
    required List<IrConstructor> constructors,
    this.type = IrSort.type,
    this.mutual = false,
    super.span,
  }) : params = List.unmodifiable(params),
       constructors = List.unmodifiable(constructors);

  /// Whether the type has indices (a Π after the parameters).
  bool get indexed => type is IrPi;
}

/// One constructor: `name(fields) : result`.
@immutable
final class IrConstructor {
  final String name;
  final List<IrContextEntry> fields;

  /// Under the inductive's parameters and [fields]; null means the type
  /// applied to its parameters (no indices to fix).
  final IrTerm? result;

  IrConstructor(this.name, List<IrContextEntry> fields, {this.result})
    : fields = List.unmodifiable(fields);
}

/// `coercion f`: [function] (a constant of type [source] → [target], both
/// closed) is inserted where a [target] is expected and a [source] given.
final class IrCoercion extends IrDecl {
  final ConstRef function;
  final IrTerm source;
  final IrTerm target;

  IrCoercion(
    super.ref, {
    required this.function,
    required this.source,
    required this.target,
    super.span,
  });
}

/// An instance: closed field values for [target], whose laws are proved by
/// the obligations of [IrModule.obligations] with an [InstanceLawOrigin].
final class IrInstance extends IrDecl {
  final IrTerm target;

  /// Data field values, in field order.
  final List<(String, IrTerm)> fieldValues;

  /// Law name → proof, as written.
  final Map<String, IrProofSpec> lawProofs;

  IrInstance(
    super.ref, {
    required this.target,
    required List<(String, IrTerm)> fieldValues,
    required Map<String, IrProofSpec> lawProofs,
    super.span,
  }) : fieldValues = List.unmodifiable(fieldValues),
       lawProofs = Map.unmodifiable(lawProofs);
}

/// One elaborated module.
@immutable
final class IrModule {
  final String name;
  final List<String> imports;
  final List<IrDecl> decls;
  final List<IrObligation> obligations;

  /// Semantic hash of each declaration (`semantic_model.md` §5).
  final Map<ConstRef, String> hashes;

  /// Lean modules from `import lean …`, imported by the generated Lean.
  final List<String> leanImports;

  IrModule({
    required this.name,
    required List<String> imports,
    required List<IrDecl> decls,
    required List<IrObligation> obligations,
    required Map<ConstRef, String> hashes,
    List<String> leanImports = const [],
  }) : imports = List.unmodifiable(imports),
       decls = List.unmodifiable(decls),
       obligations = List.unmodifiable(obligations),
       hashes = Map.unmodifiable(hashes),
       leanImports = List.unmodifiable(leanImports);
}
