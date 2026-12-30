// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'ast.dart';

/// An expression: terms, propositions and types share one syntax, because
/// in dependent type theory they are the same kind of thing.
sealed class Expr extends AstNode {
  const Expr(super.span);
}

/// A reference by name. Dotted references (`Nat.add_comm`) are parsed as
/// [FieldAccessExpr] chains; semantic analysis decides whether they are
/// qualified names or projections.
final class NameExpr extends Expr {
  final String name;

  const NameExpr(super.span, this.name);

  @override
  Map<String, Object?> get fields => {'name': name};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitName(this);
}

final class NatLiteral extends Expr {
  final BigInt value;

  const NatLiteral(super.span, this.value);

  @override
  Map<String, Object?> get fields => {'value': value};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitNatLiteral(this);
}

/// A decimal literal, kept as its exact text (`3.14`) so no precision is
/// lost before elaboration decides its type.
final class DecimalLiteral extends Expr {
  final String text;

  const DecimalLiteral(super.span, this.text);

  @override
  Map<String, Object?> get fields => {'text': text};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitDecimalLiteral(this);
}

final class StringLiteral extends Expr {
  final String value;

  const StringLiteral(super.span, this.value);

  @override
  Map<String, Object?> get fields => {'value': value};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitStringLiteral(this);
}

/// `30s`, `500ms` — only meaningful as strategy arguments.
final class DurationLiteral extends Expr {
  final BigInt amount;
  final DurationUnit unit;

  const DurationLiteral(super.span, this.amount, this.unit);

  @override
  Map<String, Object?> get fields => {'amount': amount, 'unit': unit};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitDurationLiteral(this);
}

final class BoolLiteral extends Expr {
  final bool value;

  const BoolLiteral(super.span, this.value);

  @override
  Map<String, Object?> get fields => {'value': value};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitBoolLiteral(this);
}

final class BinaryExpr extends Expr {
  final BinaryOperator op;
  final Expr left;
  final Expr right;

  const BinaryExpr(super.span, this.op, this.left, this.right);

  @override
  Map<String, Object?> get fields => {'op': op, 'left': left, 'right': right};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitBinary(this);
}

/// `a < b ≤ c`: a chain of relations all pointing the same way (`< ≤ =` or
/// `> ≥ =`), meaning `a < b ∧ b ≤ c`. [operands] has one more element than
/// [ops].
final class RelationChainExpr extends Expr {
  final List<Expr> operands;
  final List<BinaryOperator> ops;

  RelationChainExpr(super.span, List<Expr> operands, List<BinaryOperator> ops)
    : operands = _frozen(operands),
      ops = _frozen(ops);

  @override
  Map<String, Object?> get fields => {'operands': operands, 'ops': ops};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitRelationChain(this);
}

/// `a ≡ b (mod n)`: congruence of naturals, the prelude's `ModEq(n, a, b)`.
final class CongruenceExpr extends Expr {
  final Expr left;
  final Expr right;
  final Expr modulus;

  const CongruenceExpr(super.span, this.left, this.right, this.modulus);

  @override
  Map<String, Object?> get fields => {
    'left': left,
    'right': right,
    'modulus': modulus,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitCongruence(this);
}

/// `n!`: the prelude's `factorial(n)`.
final class FactorialExpr extends Expr {
  final Expr operand;

  const FactorialExpr(super.span, this.operand);

  @override
  Map<String, Object?> get fields => {'operand': operand};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitFactorial(this);
}

final class UnaryExpr extends Expr {
  final UnaryOperator op;
  final Expr operand;

  const UnaryExpr(super.span, this.op, this.operand);

  @override
  Map<String, Object?> get fields => {'op': op, 'operand': operand};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitUnary(this);
}

/// `f(a, b)` — curried application `f a b` after elaboration.
final class CallExpr extends Expr {
  final Expr callee;
  final List<Expr> args;

  CallExpr(super.span, this.callee, List<Expr> args) : args = _frozen(args);

  @override
  Map<String, Object?> get fields => {'callee': callee, 'args': args};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitCall(this);
}

/// `f{i₁, i₂}` — [target] at the explicit instance arguments [instances]
/// (since 0.75.0), which fill its leading instance parameters in order
/// instead of instance search (`doc/language_spec.md` §5.3). Applied,
/// `max{i}(a, b)`, it is the callee of a [CallExpr].
///
/// Since 0.82.0 the braces may also give implicit parameters by name,
/// after the instances: `EqRec{motive := λ b, h ↦ C(b)}(c, h)` ([named]),
/// for an implicit argument unification cannot infer (an eliminator's
/// motive).
final class InstanceArgsExpr extends Expr {
  final Expr target;
  final List<Expr> instances;
  final List<NamedArgument> named;

  InstanceArgsExpr(
    super.span,
    this.target,
    List<Expr> instances, {
    List<NamedArgument> named = const [],
  }) : instances = _frozen(instances),
       named = _frozen(named);

  /// [named] only when there is one, so the dumps (and goldens) of the
  /// forms before 0.82.0 are unchanged.
  @override
  Map<String, Object?> get fields => {
    'target': target,
    'instances': instances,
    if (named.isNotEmpty) 'named': named,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitInstanceArgs(this);
}

/// `@h` (since 0.152.0): the variable or hypothesis [target] with no argument
/// filled in, in Lean's spelling. Of `h: ∀ {x: α}: P(x)`, a bare `h` is `h` at
/// some `x`, and `@h` is `h` itself; as the callee of a [CallExpr], `@h(a)`
/// takes every argument by position, the implicit and the instance ones too.
final class AllArgumentsExpr extends Expr {
  final NameExpr target;

  const AllArgumentsExpr(super.span, this.target);

  @override
  Map<String, Object?> get fields => {'target': target};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitAllArguments(this);
}

/// `Cardinal.{u}` (since 0.142.0): a constant at stated universe levels, in
/// Lean's spelling. Each of [levels] is a level as `Type(…)` takes one: `u`,
/// `0`, `u + 1` or `max(u, v)`.
final class UniverseLevelsExpr extends Expr {
  final Expr target;
  final List<Expr> levels;

  UniverseLevelsExpr(super.span, this.target, List<Expr> levels)
    : levels = _frozen(levels);

  @override
  Map<String, Object?> get fields => {'target': target, 'levels': levels};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitUniverseLevels(this);
}

/// `a[i]`.
final class IndexExpr extends Expr {
  final Expr target;
  final Expr index;

  const IndexExpr(super.span, this.target, this.index);

  @override
  Map<String, Object?> get fields => {'target': target, 'index': index};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitIndex(this);
}

/// `a.x`.
final class FieldAccessExpr extends Expr {
  final Expr target;
  final Identifier field;

  const FieldAccessExpr(super.span, this.target, this.field);

  @override
  Map<String, Object?> get fields => {'target': target, 'field': field};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitFieldAccess(this);
}

/// `(a, b, …)` with at least two elements.
final class TupleExpr extends Expr {
  final List<Expr> elements;

  TupleExpr(super.span, List<Expr> elements) : elements = _frozen(elements);

  @override
  Map<String, Object?> get fields => {'elements': elements};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitTuple(this);
}

/// `[a, b, …]`: a list — only meaningful as a strategy argument
/// (`strategy simplify(using = [add_zero, mul_comm])`).
final class ListExpr extends Expr {
  final List<Expr> elements;

  ListExpr(super.span, List<Expr> elements) : elements = _frozen(elements);

  @override
  Map<String, Object?> get fields => {'elements': elements};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitList(this);
}

/// `{a, b, …}` (possibly empty).
final class SetLiteralExpr extends Expr {
  final List<Expr> elements;

  SetLiteralExpr(super.span, List<Expr> elements)
    : elements = _frozen(elements);

  @override
  Map<String, Object?> get fields => {'elements': elements};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitSetLiteral(this);
}

/// `{x ∈ S | P}`.
final class SetBuilderExpr extends Expr {
  final Binder binder;
  final Expr predicate;

  const SetBuilderExpr(super.span, this.binder, this.predicate);

  @override
  Map<String, Object?> get fields => {'binder': binder, 'predicate': predicate};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitSetBuilder(this);
}

/// `{f(x) | x ∈ S}`: the image of S under `x ↦ f(x)` (Mathlib's
/// `Finset.image` for a finite S, `Set.image` for a set).
final class SetImageExpr extends Expr {
  final Expr value;

  /// A membership binder `x ∈ S` (one name).
  final Binder binder;

  const SetImageExpr(super.span, this.value, this.binder);

  @override
  Map<String, Object?> get fields => {'value': value, 'binder': binder};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitSetImage(this);
}

/// `|x|`.
final class AbsExpr extends Expr {
  final Expr operand;

  const AbsExpr(super.span, this.operand);

  @override
  Map<String, Object?> get fields => {'operand': operand};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitAbs(this);
}

enum Quantifier {
  forall('∀'),
  exists('∃'),
  existsUnique('∃!');

  final String symbol;

  const Quantifier(this.symbol);
}

/// `∀ a, b ∈ ℕ: body` (one or more binder groups).
final class QuantifierExpr extends Expr {
  final Quantifier quantifier;
  final List<Binder> binders;
  final Expr body;

  QuantifierExpr(super.span, this.quantifier, List<Binder> binders, this.body)
    : binders = _frozen(binders);

  @override
  Map<String, Object?> get fields => {
    'quantifier': quantifier,
    'binders': binders,
    'body': body,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitQuantifier(this);
}

enum BigOperator {
  prod('∏'),
  sum('∑');

  final String symbol;

  const BigOperator(this.symbol);
}

/// `∏ x ∈ S: body` / `∑ x ∈ S: body` over a finite set S (ASCII: `prod`,
/// `sum`). The body extends as far right as possible, as for `∀`.
final class BigOperatorExpr extends Expr {
  final BigOperator op;

  /// A membership binder `x ∈ S` (one name).
  final Binder binder;
  final Expr body;

  const BigOperatorExpr(super.span, this.op, this.binder, this.body);

  @override
  Map<String, Object?> get fields => {'op': op, 'binder': binder, 'body': body};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitBigOperator(this);
}

/// `let x := value: body` (or `let x: T := value: body`): a local
/// definition. It means `body` with `value` substituted for `x` (Lean's
/// zeta-reduction), so it has the same meaning and hash as that. The body
/// extends as far right as possible, as for `∀`.
final class LetExpr extends Expr {
  final Identifier name;
  final Expr? type;
  final Expr value;
  final Expr body;

  const LetExpr(super.span, this.name, this.type, this.value, this.body);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'type': type,
    'value': value,
    'body': body,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitLet(this);
}

/// `λ x ∈ S ↦ body`.
final class LambdaExpr extends Expr {
  final List<Binder> binders;
  final Expr body;

  LambdaExpr(super.span, List<Binder> binders, this.body)
    : binders = _frozen(binders);

  @override
  Map<String, Object?> get fields => {'binders': binders, 'body': body};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitLambda(this);
}

final class IfExpr extends Expr {
  final Expr condition;
  final Expr thenBranch;
  final Expr elseBranch;

  const IfExpr(super.span, this.condition, this.thenBranch, this.elseBranch);

  @override
  Map<String, Object?> get fields => {
    'condition': condition,
    'then': thenBranch,
    'else': elseBranch,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitIf(this);
}

/// `match n: arms`, where each arm is `pattern ↦ body`. Patterns are parsed
/// as expressions; semantic analysis checks that they are valid patterns.
final class MatchExpr extends Expr {
  final List<Expr> scrutinees;
  final List<MatchArm> arms;

  MatchExpr(super.span, List<Expr> scrutinees, List<MatchArm> arms)
    : scrutinees = _frozen(scrutinees),
      arms = _frozen(arms);

  @override
  Map<String, Object?> get fields => {'scrutinees': scrutinees, 'arms': arms};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitMatch(this);
}

final class MatchArm extends AstNode {
  final Expr pattern;
  final Expr body;

  const MatchArm(super.span, this.pattern, this.body);

  @override
  Map<String, Object?> get fields => {'pattern': pattern, 'body': body};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitMatchArm(this);
}

/// `(e : T)`.
final class AscriptionExpr extends Expr {
  final Expr expr;
  final Expr type;

  const AscriptionExpr(super.span, this.expr, this.type);

  @override
  Map<String, Object?> get fields => {'expr': expr, 'type': type};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitAscription(this);
}

enum DependentKind {
  /// `(x: A) → B` — dependent function type.
  pi('→'),

  /// `(x: A) × B` — dependent pair type.
  sigma('×');

  final String symbol;

  const DependentKind(this.symbol);
}

final class DependentTypeExpr extends Expr {
  final DependentKind kind;

  /// Always a [BinderKind.typed] binder.
  final Binder binder;
  final Expr body;

  const DependentTypeExpr(super.span, this.kind, this.binder, this.body);

  @override
  Map<String, Object?> get fields => {
    'kind': kind,
    'binder': binder,
    'body': body,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitDependentType(this);
}

/// Placeholder produced by error recovery. A module containing one always
/// has an error diagnostic, so later phases never see it.
final class ErrorExpr extends Expr {
  const ErrorExpr(super.span);

  @override
  Map<String, Object?> get fields => const {};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitError(this);
}
