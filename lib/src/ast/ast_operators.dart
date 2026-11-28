// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Operator table shared by the parser (which reads it) and the printer
/// (which uses it to place the minimum parentheses). It lives in `ast/`
/// rather than `syntax/` because the printer must not depend on the parser.
///
/// Binding powers are the numbers in `doc/language_spec.md` §5.1.
library;

enum Associativity { left, right, none }

enum BinaryOperator {
  iff('↔', 10, Associativity.none),
  implies('→', 20, Associativity.right),
  or('∨', 30, Associativity.right),
  and('∧', 40, Associativity.right),
  eq('=', 60, Associativity.none),
  neq('≠', 60, Associativity.none),
  lt('<', 60, Associativity.none),
  le('≤', 60, Associativity.none),
  gt('>', 60, Associativity.none),
  ge('≥', 60, Associativity.none),
  mem('∈', 60, Associativity.none),
  notMem('∉', 60, Associativity.none),
  subset('⊆', 60, Associativity.none),
  divides('∣', 60, Associativity.none),
  product('×', 65, Associativity.right),
  union('∪', 70, Associativity.left),
  inter('∩', 75, Associativity.left),
  setMinus('\\', 75, Associativity.left),
  add('+', 80, Associativity.left),
  sub('-', 80, Associativity.left),
  mul('*', 90, Associativity.left),
  div('/', 90, Associativity.left),
  mod('%', 90, Associativity.left),
  pow('^', 100, Associativity.right),
  compose('∘', 105, Associativity.right);

  /// Canonical (Unicode-first) spelling.
  final String symbol;
  final int bindingPower;
  final Associativity associativity;

  const BinaryOperator(this.symbol, this.bindingPower, this.associativity);

  /// Relations share one non-associative level; chaining them (`a < b < c`)
  /// is rejected in edition 1.
  bool get isRelation => bindingPower == relationPower;

  static const relationPower = 60;

  /// The binding power of a `calc:` line's term after the relation [op]:
  /// above the relations, so the term is never itself a relation — except
  /// in an `↔` chain, whose terms are propositions (`b = c`, `p ∧ q`) and
  /// are read just above `↔`. Shared by the parser and the printer.
  static int calcTermPower(BinaryOperator op) =>
      op == iff ? iff.bindingPower + 1 : relationPower + 1;
}

enum UnaryOperator {
  not('¬', 50),
  neg('-', 95);

  final String symbol;

  /// The operand is parsed at this binding power, so `¬ a = b` is
  /// `¬ (a = b)` while `¬ a ∧ b` is `(¬ a) ∧ b`.
  final int bindingPower;

  const UnaryOperator(this.symbol, this.bindingPower);
}

/// Binding power of postfix forms (call, index, field access).
const int postfixPower = 110;

/// Units accepted in duration literals (`30s`, `500ms`). Defined here, not
/// in `syntax/`, because [DurationLiteral] nodes hold one.
enum DurationUnit { ms, s, m, h }
