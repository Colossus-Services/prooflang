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

/// How a binder's domain was written (language spec §4.1).
enum BinderKind {
  /// `x ∈ D` — D may be a type or a set; semantic analysis decides.
  membership,

  /// `x: T` — T is a type (possibly a proposition, naming a hypothesis).
  typed,

  /// `x` — the type is inferred.
  untyped,
}

/// One binder group: `a, b ∈ ℝ`, `h: a > 0` or `x`.
final class Binder extends AstNode {
  final List<Identifier> names;
  final BinderKind kind;

  /// `null` exactly when [kind] is [BinderKind.untyped].
  final Expr? domain;

  Binder(super.span, List<Identifier> names, this.kind, this.domain)
    : names = _frozen(names),
      assert((kind == BinderKind.untyped) == (domain == null));

  @override
  Map<String, Object?> get fields => {
    'names': names,
    'kind': kind,
    'domain': domain,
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
