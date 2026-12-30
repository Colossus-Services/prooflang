// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'ast.dart';

/// Visitor over every concrete AST node. Later phases (elaboration, tooling)
/// implement it; within the AST library, the printer and dump use exhaustive
/// `switch`es over the sealed hierarchies instead.
abstract interface class AstVisitor<R> {
  R visitModule(AstModule node);
  R visitModuleHeader(ModuleHeader node);
  R visitImportDecl(ImportDecl node);
  R visitIdentifier(Identifier node);
  R visitQualifiedName(QualifiedName node);

  R visitDefinition(DefinitionDecl node);
  R visitTheorem(TheoremDecl node);
  R visitAxiom(AxiomDecl node);
  R visitLaw(LawDecl node);
  R visitExtern(ExternDecl node);
  R visitProof(ProofDecl node);
  R visitStructure(StructureDecl node);
  R visitInductive(InductiveDecl node);
  R visitCoercion(CoercionDecl node);
  R visitConstructor(ConstructorDecl node);
  R visitFieldDecl(FieldDecl node);
  R visitLawItem(LawItem node);
  R visitInstance(InstanceDecl node);
  R visitFieldAssignment(FieldAssignment node);
  R visitLawProof(LawProof node);

  R visitStrategyStep(StrategyStep node);
  R visitNamedArgument(NamedArgument node);
  R visitTacticStep(TacticStep node);
  R visitStructuredProof(StructuredProof node);
  R visitHaveStep(HaveStep node);
  R visitIntroStep(IntroStep node);
  R visitObtainStep(ObtainStep node);
  R visitUseStep(UseStep node);
  R visitSupposeStep(SupposeStep node);
  R visitCasesStep(CasesStep node);
  R visitSplitStep(SplitStep node);
  R visitInductionStep(InductionStep node);
  R visitStrongInductionStep(StrongInductionStep node);
  R visitShapeCasesStep(ShapeCasesStep node);
  R visitStructuralInductionStep(StructuralInductionStep node);
  R visitInductionCase(InductionCase node);
  R visitCalcStep(CalcStep node);
  R visitCalcLink(CalcLink node);
  R visitBinder(Binder node);
  R visitGivenBinder(GivenBinder node);
  R visitGivenHypothesis(GivenHypothesis node);

  R visitName(NameExpr node);
  R visitNatLiteral(NatLiteral node);
  R visitDecimalLiteral(DecimalLiteral node);
  R visitStringLiteral(StringLiteral node);
  R visitDurationLiteral(DurationLiteral node);
  R visitBoolLiteral(BoolLiteral node);
  R visitBinary(BinaryExpr node);
  R visitRelationChain(RelationChainExpr node);
  R visitCongruence(CongruenceExpr node);
  R visitFactorial(FactorialExpr node);
  R visitUnary(UnaryExpr node);
  R visitCall(CallExpr node);
  R visitInstanceArgs(InstanceArgsExpr node);
  R visitAllArguments(AllArgumentsExpr node);
  R visitUniverseLevels(UniverseLevelsExpr node);
  R visitIndex(IndexExpr node);
  R visitFieldAccess(FieldAccessExpr node);
  R visitTuple(TupleExpr node);
  R visitList(ListExpr node);
  R visitSetLiteral(SetLiteralExpr node);
  R visitSetBuilder(SetBuilderExpr node);
  R visitSetImage(SetImageExpr node);
  R visitAbs(AbsExpr node);
  R visitQuantifier(QuantifierExpr node);
  R visitBigOperator(BigOperatorExpr node);
  R visitLambda(LambdaExpr node);
  R visitLet(LetExpr node);
  R visitIf(IfExpr node);
  R visitMatch(MatchExpr node);
  R visitMatchArm(MatchArm node);
  R visitAscription(AscriptionExpr node);
  R visitDependentType(DependentTypeExpr node);
  R visitError(ErrorExpr node);
}
