// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'ast.dart';

/// A top-level declaration (`doc/language_spec.md` §4).
sealed class Declaration extends AstNode {
  final Identifier name;

  const Declaration(super.span, this.name);
}

/// `definition Name(params) → T: body`.
///
/// [params] is `null` when no parameter list was written (a constant), and
/// empty for `Name()`. The two are kept apart so the printer reproduces the
/// author's form.
final class DefinitionDecl extends Declaration {
  final List<Binder>? params;
  final Expr? resultType;
  final Expr body;

  /// `termination_by measure` (a block body's trailing line): what
  /// decreases in a recursion Lean cannot see is structural.
  final Expr? terminationBy;

  /// `decreasing by: tactics`: proves the measure decreases (Lean's
  /// `decreasing_by`), when Lean's default does not.
  final TacticStep? decreasingBy;

  /// Declared `mutual definition` (since 0.53.0): consecutive mutual
  /// definitions form one group, whose members may call each other.
  final bool mutual;

  DefinitionDecl(
    super.span,
    super.name, {
    List<Binder>? params,
    this.resultType,
    required this.body,
    this.terminationBy,
    this.decreasingBy,
    this.mutual = false,
  }) : params = params == null ? null : _frozen(params);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'resultType': resultType,
    'body': body,
    // Only present when given, so other definitions' dumps are unchanged.
    'terminationBy': ?terminationBy,
    'decreasingBy': ?decreasingBy,
    if (mutual) 'mutual': true,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitDefinition(this);
}

/// `theorem name(params): statement` or the `given:` / `prove:` form.
///
/// [given] is `null` for the inline form; in the given/prove form it holds
/// at least one item.
final class TheoremDecl extends Declaration {
  final List<Binder>? params;
  final List<GivenItem>? given;
  final Expr statement;

  /// Declared `mutual theorem` (since 0.53.0): consecutive mutual theorems
  /// form one group, proved together (each may use the others, on smaller
  /// values, as a mutual induction does).
  final bool mutual;

  TheoremDecl(
    super.span,
    super.name, {
    List<Binder>? params,
    List<GivenItem>? given,
    required this.statement,
    this.mutual = false,
  }) : params = params == null ? null : _frozen(params),
       given = given == null ? null : _frozen(given);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'given': given,
    'statement': statement,
    if (mutual) 'mutual': true,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitTheorem(this);
}

/// `axiom name(params): statement` — the only way to assume something
/// globally; always reported in dependants' verification records.
final class AxiomDecl extends Declaration {
  final List<Binder>? params;
  final Expr statement;

  AxiomDecl(
    super.span,
    super.name, {
    List<Binder>? params,
    required this.statement,
  }) : params = params == null ? null : _frozen(params);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'statement': statement,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitAxiom(this);
}

/// `law name(params): statement` — a reusable proposition template that
/// structures reference from `laws:`.
final class LawDecl extends Declaration {
  final List<Binder>? params;
  final Expr statement;

  LawDecl(
    super.span,
    super.name, {
    List<Binder>? params,
    required this.statement,
  }) : params = params == null ? null : _frozen(params);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'statement': statement,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitLaw(this);
}

/// `extern Name(params) → Type = Lean.Name [from Lean.Module]` — gives a
/// ProofLang name and type to an existing Lean/Mathlib constant, so
/// statements can mention it (e.g. imported Mathlib theorems).
///
/// Nothing is assumed: the generated Lean checks that [leanName], applied to
/// the parameters, has exactly the declared type.
final class ExternDecl extends Declaration {
  final List<Binder>? params;
  final Expr type;
  final QualifiedName leanName;

  /// The Lean module that defines [leanName], imported by generated code.
  final QualifiedName? leanModule;

  /// `extern class …`: the Lean constant is a typeclass, so a binder of its
  /// type is an instance binder (found by Lean's instance search).
  final bool isClass;

  /// `… unfolds to body` (since 0.65.0): what the Lean constant applied to
  /// [params] unfolds to, so ProofLang's checker may unfold it where Lean
  /// does; Lean checks the claim. Null for an opaque extern.
  final Expr? unfolding;

  /// `… projects field N of Ctor` (since 0.85.0): the Lean constant is the
  /// projection of the [projectedField]th field (from 1, as `p.1`) of the
  /// structure built by the extern [projectedConstructor], so ProofLang's
  /// checker reduces it at that constructor where Lean does; Lean checks
  /// the claim. Both null for any other extern.
  final int? projectedField;
  final Identifier? projectedConstructor;

  /// `extern Small.{w, v}(…)` (since 0.142.0): the Lean constant's universe
  /// parameters, in Lean's order, so that a use may state its levels
  /// ([UniverseLevelsExpr]). Null where none is declared.
  final List<Identifier>? levelParams;

  ExternDecl(
    super.span,
    super.name, {
    List<Identifier>? levelParams,
    List<Binder>? params,
    required this.type,
    required this.leanName,
    this.leanModule,
    this.isClass = false,
    this.unfolding,
    this.projectedField,
    this.projectedConstructor,
  }) : assert((projectedField == null) == (projectedConstructor == null)),
       levelParams = levelParams == null ? null : _frozen(levelParams),
       params = params == null ? null : _frozen(params);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'type': type,
    'leanName': leanName,
    'leanModule': leanModule,
    // Only present when set, so other externs' dumps are unchanged.
    if (isClass) 'class': true,
    'levelParams': ?levelParams,
    'unfolding': ?unfolding,
    'projectedField': ?projectedField,
    'projectedConstructor': ?projectedConstructor,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitExtern(this);
}

/// `proof name: step` — separate from the theorem it proves.
final class ProofDecl extends Declaration {
  final ProofStep step;

  const ProofDecl(super.span, super.name, this.step);

  @override
  Map<String, Object?> get fields => {'name': name, 'step': step};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitProof(this);
}

/// `structure Name(params) extends P: fields… laws: …`.
final class StructureDecl extends Declaration {
  final List<Binder>? params;
  final List<Expr> parents;
  final List<FieldDecl> fieldDecls;

  /// Laws in declaration order; empty when there is no `laws:` block.
  final List<LawItem> laws;

  /// Declared with `class` instead of `structure`: a typeclass, whose
  /// instances Lean finds by instance search and whose fields are global
  /// functions (`op(a, b)` for the instance in scope).
  final bool isClass;

  StructureDecl(
    super.span,
    super.name, {
    List<Binder>? params,
    List<Expr> parents = const [],
    List<FieldDecl> fieldDecls = const [],
    List<LawItem> laws = const [],
    this.isClass = false,
  }) : params = params == null ? null : _frozen(params),
       parents = _frozen(parents),
       fieldDecls = _frozen(fieldDecls),
       laws = _frozen(laws);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'parents': parents,
    'fields': fieldDecls,
    'laws': laws,
    // Only present for classes, so structure dumps are unchanged.
    if (isClass) 'class': true,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitStructure(this);
}

/// `inductive Name(params): constructor lines`: a type whose values are
/// built only by its constructors (Lean's `inductive`), e.g.
///
/// ```
/// inductive Tree(α: Type):
///     leaf
///     node(left: Tree(α), value ∈ α, right: Tree(α))
/// ```
final class InductiveDecl extends Declaration {
  final List<Binder>? params;
  final List<ConstructorDecl> constructors;

  /// `→ (ℕ → Type)`: the type after the parameters, for an indexed family
  /// (its arguments are indices, which constructors may fix). `null` means
  /// `Type`.
  final Expr? type;

  /// Declared `mutual inductive`: consecutive mutual declarations form one
  /// group whose types may refer to each other.
  final bool mutual;

  InductiveDecl(
    super.span,
    super.name, {
    List<Binder>? params,
    required List<ConstructorDecl> constructors,
    this.type,
    this.mutual = false,
  }) : params = params == null ? null : _frozen(params),
       constructors = _frozen(constructors);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'constructors': constructors,
    // Only present when set, so plain inductives' dumps are unchanged.
    'type': ?type,
    if (mutual) 'mutual': true,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitInductive(this);
}

/// One constructor of an [InductiveDecl]: `leaf` or `node(fields)`.
final class ConstructorDecl extends AstNode {
  final Identifier name;
  final List<Binder>? params;

  /// `→ Vec(α, n + 1)`: the constructor's result, which an indexed family
  /// needs to say which index it builds. `null` means the type applied to
  /// its parameters.
  final Expr? result;

  ConstructorDecl(super.span, this.name, {List<Binder>? params, this.result})
    : params = params == null ? null : _frozen(params);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'params': params,
    'result': ?result,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitConstructor(this);
}

/// `coercion f`: the one-argument function `f : A → B` is applied
/// automatically wherever a `B` is expected and an `A` is given (as the
/// number tower ℕ → ℤ → ℚ → ℝ → ℂ is). [name] is synthesized (`coe_f`).
final class CoercionDecl extends Declaration {
  final Expr function;

  const CoercionDecl(super.span, super.name, this.function);

  @override
  Map<String, Object?> get fields => {'name': name, 'function': function};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitCoercion(this);
}

/// A structure field `name: type`.
final class FieldDecl extends AstNode {
  final Identifier name;
  final Expr type;

  const FieldDecl(super.span, this.name, this.type);

  @override
  Map<String, Object?> get fields => {'name': name, 'type': type};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitFieldDecl(this);
}

/// A law of a structure: `name`, `name(args)` (a reference to a `law`
/// declaration) or `name: statement` (stated inline).
final class LawItem extends AstNode {
  final Identifier name;
  final List<Expr>? args;
  final Expr? statement;

  LawItem(super.span, this.name, {List<Expr>? args, this.statement})
    : args = args == null ? null : _frozen(args);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'args': args,
    'statement': statement,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitLawItem(this);
}

/// `instance name: Target: field := value … laws: law: proof …`.
final class InstanceDecl extends Declaration {
  final Expr target;
  final List<FieldAssignment> assignments;
  final List<LawProof> lawProofs;

  InstanceDecl(
    super.span,
    super.name, {
    required this.target,
    List<FieldAssignment> assignments = const [],
    List<LawProof> lawProofs = const [],
  }) : assignments = _frozen(assignments),
       lawProofs = _frozen(lawProofs);

  @override
  Map<String, Object?> get fields => {
    'name': name,
    'target': target,
    'assignments': assignments,
    'lawProofs': lawProofs,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitInstance(this);
}

final class FieldAssignment extends AstNode {
  final Identifier name;
  final Expr value;

  const FieldAssignment(super.span, this.name, this.value);

  @override
  Map<String, Object?> get fields => {'name': name, 'value': value};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitFieldAssignment(this);
}

/// The proof that an instance satisfies one law.
final class LawProof extends AstNode {
  final Identifier name;
  final ProofStep step;

  const LawProof(super.span, this.name, this.step);

  @override
  Map<String, Object?> get fields => {'name': name, 'step': step};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitLawProof(this);
}
