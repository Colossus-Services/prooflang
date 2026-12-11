// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'ast.dart';

/// How a proof is given (`doc/language_spec.md` §6).
sealed class ProofStep extends AstNode {
  const ProofStep(super.span);
}

/// `strategy name` or `strategy name(arg = value, …)`.
///
/// [args] is `null` when no argument list was written.
final class StrategyStep extends ProofStep {
  final Identifier name;
  final List<NamedArgument>? args;

  StrategyStep(super.span, this.name, {List<NamedArgument>? args})
    : args = args == null ? null : _frozen(args);

  @override
  Map<String, Object?> get fields => {'name': name, 'args': args};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitStrategyStep(this);
}

final class NamedArgument extends AstNode {
  final Identifier name;
  final Expr value;

  const NamedArgument(super.span, this.name, this.value);

  @override
  Map<String, Object?> get fields => {'name': name, 'value': value};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitNamedArgument(this);
}

/// `by:` followed by Lean tactic text, kept verbatim (language spec §3.7).
///
/// [text] has the block's common indentation removed. [inline] records
/// whether it was written on the `by:` line, so the printer keeps the form.
final class TacticStep extends ProofStep {
  final String text;
  final bool inline;

  /// Span of the tactic text itself. [span] starts at the `by` keyword,
  /// but for a block the text starts on the next line: Lean errors inside
  /// the text are mapped back line-for-line from here. Like every span it
  /// is excluded from equality.
  final SourceSpan textSpan;

  const TacticStep(
    super.span,
    this.text, {
    required this.inline,
    required this.textSpan,
  });

  @override
  Map<String, Object?> get fields => {'text': text, 'inline': inline};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitTacticStep(this);
}

/// A structured proof: intermediate claims in ProofLang, each justified on
/// its own, then the goal (language spec §6.1):
///
/// ```
/// proof t:
///     have h1: P            -- justified by `strategy automatic`
///     have h2: Q
///         by: …             -- or an explicit step
///     strategy automatic    -- closes the goal (optional: automatic)
/// ```
///
/// Each claim is elaborated and type-checked like any statement, and may
/// use the theorem's parameters and the earlier claims. Since 0.25.0 the
/// steps may also work on the goal ([IntroStep], [ObtainStep], [UseStep]):
/// each later step, and the closing one, sees the context and the goal
/// they leave.
final class StructuredProof extends ProofStep {
  final List<StructuredStep> steps;

  /// How the goal is closed once every claim is proved; `null` means
  /// `strategy automatic`.
  final ProofStep? conclusion;

  StructuredProof(super.span, List<StructuredStep> steps, this.conclusion)
    : steps = _frozen(steps);

  @override
  Map<String, Object?> get fields => {'steps': steps, 'conclusion': conclusion};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitStructuredProof(this);
}

/// A step of a [StructuredProof] before its closing step.
sealed class StructuredStep extends AstNode {
  const StructuredStep(super.span);
}

/// `have name: statement`, optionally followed by an indented step that
/// proves it (`null` means `strategy automatic`).
final class HaveStep extends StructuredStep {
  final Identifier name;
  final Expr statement;
  final ProofStep? justification;

  const HaveStep(super.span, this.name, this.statement, this.justification);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'statement': statement,
    'justification': justification,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitHaveStep(this);
}

/// `intro x, h, …` (since 0.25.0): names for the goal's leading `∀`
/// variables and `→` premises, introduced in order (Lean's `intro`). A
/// bounded `∀ x ∈ S` introduces `x`, then its membership as the next name.
final class IntroStep extends StructuredStep {
  final List<Identifier> names;

  IntroStep(super.span, List<Identifier> names) : names = _frozen(names);

  @override
  Map<String, Object?> get fields => {'names': names};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitIntroStep(this);
}

/// `obtain x ∈ T, h: P` (since 0.25.0), optionally followed by an indented
/// step: the claim `∃ x ∈ T: P` proved by that step (`null` means
/// `strategy automatic`), then its witness [witness] and the fact (`P` of
/// it, [statements]' one proposition) in context for what follows, under
/// [hypotheses]' one name (Lean's `obtain ⟨x, h⟩ : ∃ x : T, P := …`).
///
/// Since 0.28.0 the fact may come in parts, `obtain x ∈ T, h₁: P₁, h₂: P₂`:
/// the claim is `∃ x ∈ T: P₁ ∧ P₂` (the parts' `∧`, nested to the right),
/// and each part joins the context under its own name (Lean's `obtain ⟨x,
/// h₁, h₂⟩`). [hypotheses] and [statements] are the parts' names and
/// propositions, in order, one or more.
final class ObtainStep extends StructuredStep {
  final Identifier witness;
  final Expr type;
  final List<Identifier> hypotheses;
  final List<Expr> statements;
  final ProofStep? justification;

  ObtainStep(
    super.span,
    this.witness,
    this.type,
    List<Identifier> hypotheses,
    List<Expr> statements,
    this.justification,
  ) : hypotheses = _frozen(hypotheses),
      statements = _frozen(statements),
      assert(hypotheses.isNotEmpty && hypotheses.length == statements.length);

  @override
  Map<String, Object?> get fields => {
    'witness': witness,
    'type': type,
    'hypotheses': hypotheses,
    'statements': statements,
    'justification': justification,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitObtainStep(this);
}

/// `suppose h` (since 0.26.0): a proof by contradiction, `h` the negation
/// of the goal, which becomes `False` (Lean's `by_contra h`).
final class SupposeStep extends StructuredStep {
  final Identifier name;

  const SupposeStep(super.span, this.name);

  @override
  Map<String, Object?> get fields => {'name': name};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitSupposeStep(this);
}

/// `cases h: P ∨ Q` (since 0.26.0), then a `left:` and a `right:` block: the
/// disjunction proved by `strategy automatic`, each block a structured
/// proof of the goal with `h` (`: P`, then `: Q`) in context. A closing
/// step: the blocks finish the proof (Lean's `rcases … with h | h`).
final class CasesStep extends ProofStep {
  final Identifier name;
  final Expr disjunction;
  final StructuredProof left;
  final StructuredProof right;

  const CasesStep(
    super.span,
    this.name,
    this.disjunction,
    this.left,
    this.right,
  );

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'disjunction': disjunction,
    'left': left,
    'right': right,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitCasesStep(this);
}

/// `induction n` (since 0.31.0), then a `zero:` and a `succ k, ih:` block:
/// the goal proved for `n = 0` by the first, and for `n = k + 1` by the
/// second with `ih`, the goal at `k`, in context. `n` is a variable of ℕ
/// in context that no hypothesis mentions. A closing step (Lean's
/// `induction n with | zero => … | succ k ih => …`).
final class InductionStep extends ProofStep {
  final Identifier variable;
  final StructuredProof zero;
  final Identifier predecessor;
  final Identifier hypothesis;
  final StructuredProof succ;

  const InductionStep(
    super.span,
    this.variable,
    this.zero,
    this.predecessor,
    this.hypothesis,
    this.succ,
  );

  @override
  Map<String, Object?> get fields => {
    'variable': variable,
    'zero': zero,
    'predecessor': predecessor,
    'hypothesis': hypothesis,
    'succ': succ,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitInductionStep(this);
}

/// One block of a [StructuralInductionStep] (since 0.34.0): `node(l, r),
/// ihl, ihr:`, the constructor, names for its fields ([bindings]), one name
/// per induction hypothesis (one per recursive field, in order), and the
/// proof.
final class InductionCase extends AstNode {
  final Identifier constructor;

  /// The names of the constructor's fields (`l`, `r`).
  final List<Identifier> bindings;
  final List<Identifier> hypotheses;
  final StructuredProof body;

  InductionCase(
    super.span,
    this.constructor,
    List<Identifier> bindings,
    List<Identifier> hypotheses,
    this.body,
  ) : bindings = List.unmodifiable(bindings),
      hypotheses = List.unmodifiable(hypotheses);

  @override
  Map<String, Object?> get fields => {
    'constructor': constructor,
    'bindings': bindings,
    'hypotheses': hypotheses,
    'body': body,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitInductionCase(this);
}

/// `induction t` (since 0.34.0) on a value of a project inductive type,
/// then one block per constructor in order ([cases]): each proves the goal
/// at `ctor(fields)`, with an induction hypothesis (the goal at the field)
/// per recursive field. A closing step (Lean's `induction t with | leaf =>
/// … | node l r ihl ihr => …`). On ℕ, `induction n` with `zero:` and
/// `succ k, ih:` is [InductionStep].
final class StructuralInductionStep extends ProofStep {
  final Identifier variable;
  final List<InductionCase> cases;

  StructuralInductionStep(super.span, this.variable, List<InductionCase> cases)
    : cases = List.unmodifiable(cases);

  @override
  Map<String, Object?> get fields => {'variable': variable, 'cases': cases};

  @override
  R accept<R>(AstVisitor<R> visitor) =>
      visitor.visitStructuralInductionStep(this);
}

/// `cases n:` (since 0.33.0), then one block per shape of the natural
/// number `n`: the numerals `0:`, …, `c − 1:`, then `k + c:`. Each block is
/// a structured proof of the goal with `n` replaced (and the hypotheses
/// that mention `n` with it). A closing step (Lean's `match n with | 0 =>
/// … | k + c => …`).
final class ShapeCasesStep extends ProofStep {
  final Identifier variable;

  /// The blocks of `0:`, `1:`, …, in order.
  final List<StructuredProof> numerals;

  /// The last block's predecessor name (`k` of `k + c:`), its offset `c`
  /// (the number of [numerals]), and its proof.
  final Identifier predecessor;
  final StructuredProof rest;

  ShapeCasesStep(
    super.span,
    this.variable,
    List<StructuredProof> numerals,
    this.predecessor,
    this.rest,
  ) : numerals = List.unmodifiable(numerals);

  @override
  Map<String, Object?> get fields => {
    'variable': variable,
    'numerals': numerals,
    'predecessor': predecessor,
    'rest': rest,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitShapeCasesStep(this);
}

/// `induction n strong, ih:` (since 0.32.0), then one block: the goal
/// proved for `n` with `ih: ∀ k ∈ ℕ: k < n → G(k)` in context, the goal at
/// every smaller number. `n` is a variable of ℕ in context that no later
/// variable mentions; the hypotheses that mention it are generalized (they
/// stay, and `ih` asks them of each smaller number). `n` stays nameable
/// (Lean's case names it again).
/// A closing step (Lean's `induction n using Nat.strongRecOn with | ind n
/// ih => …`).
final class StrongInductionStep extends ProofStep {
  final Identifier variable;
  final Identifier hypothesis;
  final StructuredProof body;

  const StrongInductionStep(
    super.span,
    this.variable,
    this.hypothesis,
    this.body,
  );

  @override
  Map<String, Object?> get fields => {
    'variable': variable,
    'hypothesis': hypothesis,
    'body': body,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitStrongInductionStep(this);
}

/// `split` (since 0.26.0), then a `left:` and a `right:` block: a goal `A ∧
/// B` (or `A ↔ B`) proved part by part, `A` (`A → B`) by the left block and
/// `B` (`B → A`) by the right. A closing step (Lean's `constructor`).
final class SplitStep extends ProofStep {
  final StructuredProof left;
  final StructuredProof right;

  const SplitStep(super.span, this.left, this.right);

  @override
  Map<String, Object?> get fields => {'left': left, 'right': right};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitSplitStep(this);
}

/// `use e` (since 0.25.0): [witness] for the goal `∃ x: P`, which becomes
/// `P` of it (Lean's `refine ⟨e, ?_⟩`).
final class UseStep extends StructuredStep {
  final Expr witness;

  const UseStep(super.span, this.witness);

  @override
  Map<String, Object?> get fields => {'witness': witness};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitUseStep(this);
}

/// A calculation (language spec §6.2): a starting term, then links
/// `op term`, each justified on its own; it proves `first R last` where R
/// composes the links' relations (`=` with anything, `<`/`≤` together, …).
///
/// ```
/// calc:
///     (a + b) ^ 2
///     = a ^ 2 + 2 * a * b + b ^ 2
///     ≤ 2 * (a ^ 2 + b ^ 2)
///         by: nlinarith [sq_nonneg (a - b)]
/// ```
final class CalcStep extends ProofStep {
  final Expr first;
  final List<CalcLink> links;

  CalcStep(super.span, this.first, List<CalcLink> links)
    : links = _frozen(links);

  @override
  Map<String, Object?> get fields => {'first': first, 'links': links};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitCalcStep(this);
}

/// One link of a [CalcStep]: `op term`, proved by [justification]
/// (`null` means `strategy automatic`).
final class CalcLink extends AstNode {
  final BinaryOperator op;
  final Expr term;
  final ProofStep? justification;

  const CalcLink(super.span, this.op, this.term, this.justification);

  @override
  Map<String, Object?> get fields => {
    'op': op,
    'term': term,
    'justification': justification,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitCalcLink(this);
}

/// How a binder's domain was written (language spec §4.1).
enum BinderKind {
  /// `x ∈ D` — D may be a type or a set; semantic analysis decides.
  membership,

  /// `x: T` — T is a type (possibly a proposition, naming a hypothesis).
  typed,

  /// `x` — the type is inferred.
  untyped,

  /// `x > e` (quantifiers only) — `x` ranges over the values related to `e`
  /// by [Binder.relation]; its type is `e`'s. Lean's binder predicates.
  relation,
}

/// One binder group: `a, b ∈ ℝ`, `h: a > 0`, `x`, or `ε > 0`.
final class Binder extends AstNode {
  final List<Identifier> names;
  final BinderKind kind;

  /// `null` exactly when [kind] is [BinderKind.untyped]. For
  /// [BinderKind.relation] it is the right-hand side (`0` in `ε > 0`).
  final Expr? domain;

  /// The relation of a [BinderKind.relation] binder, else null.
  final BinaryOperator? relation;

  /// `{α: Type}` in a parameter list, or (since 0.77.0) `∀ {x: α}:`: an
  /// implicit binder, which callers never pass (it is inferred, as in
  /// Lean). Always [BinderKind.typed].
  final bool implicit;

  /// `∀ ⦃x: α⦄:` (since 0.77.0): a strict-implicit binder, Lean's `⦃x :
  /// α⦄`. Only with [implicit].
  final bool strict;

  /// `(s: Setoid(α))` in a parameter list (since 0.77.0): passed by the
  /// caller even where its type is a class (without the parentheses, an
  /// instance). Always [BinderKind.typed], never [implicit].
  final bool explicit;

  /// `[i: C] → β` (since 0.109.0): an instance binder of a Π type, Lean's
  /// `[i : C] → β`, which a caller never passes (instance search fills
  /// it). Always [BinderKind.typed], neither [implicit] nor [explicit].
  final bool instance;

  Binder(
    super.span,
    List<Identifier> names,
    this.kind,
    this.domain, {
    this.relation,
    this.implicit = false,
    this.strict = false,
    this.explicit = false,
    this.instance = false,
  }) : names = _frozen(names),
       assert((kind == BinderKind.untyped) == (domain == null)),
       assert((kind == BinderKind.relation) == (relation != null)),
       assert(!implicit || kind == BinderKind.typed),
       assert(!strict || implicit),
       assert(!explicit || (kind == BinderKind.typed && !implicit)),
       assert(
         !instance || (kind == BinderKind.typed && !implicit && !explicit),
       );

  /// The relations a binder may use (`∀ x > 0`), as Lean's binder
  /// predicates allow; `=` is excluded, as in Lean.
  static const relations = {
    BinaryOperator.lt,
    BinaryOperator.le,
    BinaryOperator.gt,
    BinaryOperator.ge,
    BinaryOperator.neq,
    BinaryOperator.notMem,
    BinaryOperator.subset,
  };

  @override
  Map<String, Object?> get fields => {
    'names': names,
    'kind': kind,
    'domain': domain,
    // Only present for relation binders, so other binders' dumps (and the
    // goldens pinning them) are unchanged.
    'relation': ?relation,
    // Likewise only present when set.
    if (implicit) 'implicit': true,
    if (strict) 'strict': true,
    if (explicit) 'explicit': true,
    if (instance) 'instance': true,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitBinder(this);
}

/// One line of a `given:` block.
sealed class GivenItem extends AstNode {
  const GivenItem(super.span);
}

/// A line that introduces names: `a, b ∈ ℝ` or `h: a > 0`.
final class GivenBinder extends GivenItem {
  final Binder binder;

  const GivenBinder(super.span, this.binder);

  @override
  Map<String, Object?> get fields => {'binder': binder};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitGivenBinder(this);
}

/// An anonymous hypothesis line: `a > 0`.
final class GivenHypothesis extends GivenItem {
  final Expr proposition;

  const GivenHypothesis(super.span, this.proposition);

  @override
  Map<String, Object?> get fields => {'proposition': proposition};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitGivenHypothesis(this);
}
