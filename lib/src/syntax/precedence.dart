// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ast/ast_operators.dart';
import 'token.dart';

/// Maps infix token kinds to the AST operator they denote. The binding powers
/// themselves live on [BinaryOperator] (shared with the printer).
const Map<TokenKind, BinaryOperator> binaryOperatorForToken = {
  TokenKind.iff: BinaryOperator.iff,
  TokenKind.implies: BinaryOperator.implies,
  TokenKind.or: BinaryOperator.or,
  TokenKind.and: BinaryOperator.and,
  TokenKind.eq: BinaryOperator.eq,
  TokenKind.neq: BinaryOperator.neq,
  TokenKind.lt: BinaryOperator.lt,
  TokenKind.le: BinaryOperator.le,
  TokenKind.gt: BinaryOperator.gt,
  TokenKind.ge: BinaryOperator.ge,
  TokenKind.mem: BinaryOperator.mem,
  TokenKind.notMem: BinaryOperator.notMem,
  TokenKind.subset: BinaryOperator.subset,
  TokenKind.divides: BinaryOperator.divides,
  TokenKind.product: BinaryOperator.product,
  TokenKind.union: BinaryOperator.union,
  TokenKind.inter: BinaryOperator.inter,
  TokenKind.setMinus: BinaryOperator.setMinus,
  TokenKind.plus: BinaryOperator.add,
  TokenKind.minus: BinaryOperator.sub,
  TokenKind.star: BinaryOperator.mul,
  TokenKind.slash: BinaryOperator.div,
  TokenKind.percent: BinaryOperator.mod,
  TokenKind.caret: BinaryOperator.pow,
  TokenKind.compose: BinaryOperator.compose,
};

/// The minimum binding power at which a *membership* binder's domain is
/// parsed: just above the relations, so in `∀ x ∈ A ∪ B: P` the domain is
/// `A ∪ B`, while in a `given:` line `x ∈ S ∧ y ∈ S` the domain stops at `S`
/// (and the line is then recognised as a hypothesis, not a binder).
const int membershipDomainPower = BinaryOperator.relationPower + 1;
