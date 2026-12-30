// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

/// Fully parenthesised prefix rendering, so tests state grouping exactly.
String sx(Expr e) => switch (e) {
  NameExpr(:final name) => name,
  NatLiteral(:final value) => '$value',
  DecimalLiteral(:final text) => text,
  StringLiteral(:final value) => '"$value"',
  DurationLiteral(:final amount, :final unit) => '$amount${unit.name}',
  BoolLiteral(:final value) => '$value',
  BinaryExpr(:final op, :final left, :final right) =>
    '(${op.symbol} ${sx(left)} ${sx(right)})',
  RelationChainExpr(:final operands, :final ops) =>
    '(chain ${sx(operands.first)}${[for (var i = 0; i < ops.length; i++) ' ${ops[i].symbol} ${sx(operands[i + 1])}'].join()})',
  CongruenceExpr(:final left, :final right, :final modulus) =>
    '(≡ ${sx(left)} ${sx(right)} mod ${sx(modulus)})',
  FactorialExpr(:final operand) => '(! ${sx(operand)})',
  UnaryExpr(:final op, :final operand) => '(${op.symbol} ${sx(operand)})',
  CallExpr(:final callee, :final args) =>
    '(call ${sx(callee)}${args.map((a) => ' ${sx(a)}').join()})',
  InstanceArgsExpr(:final target, :final instances) =>
    '(inst ${sx(target)}${instances.map((i) => ' ${sx(i)}').join()})',
  AllArgumentsExpr(:final target) => '(@ ${sx(target)})',
  UniverseLevelsExpr(:final target, :final levels) =>
    '(levels ${sx(target)}${levels.map((l) => ' ${sx(l)}').join()})',
  IndexExpr(:final target, :final index) => '(idx ${sx(target)} ${sx(index)})',
  FieldAccessExpr(:final target, :final field) =>
    '(. ${sx(target)} ${field.name})',
  TupleExpr(:final elements) => '(tuple ${elements.map(sx).join(' ')})',
  SetLiteralExpr(:final elements) => '(set ${elements.map(sx).join(' ')})',
  ListExpr(:final elements) => '(list ${elements.map(sx).join(' ')})',
  SetBuilderExpr(:final binder, :final predicate) =>
    '(setOf ${sb(binder)} ${sx(predicate)})',
  SetImageExpr(:final value, :final binder) =>
    '(image ${sx(value)} ${sb(binder)})',
  AbsExpr(:final operand) => '(abs ${sx(operand)})',
  QuantifierExpr(:final quantifier, :final binders, :final body) =>
    '(${quantifier.symbol} ${binders.map(sb).join(' ')} ${sx(body)})',
  BigOperatorExpr(:final op, :final binder, :final body) =>
    '(${op.symbol} ${sb(binder)} ${sx(body)})',
  LetExpr(:final name, :final value, :final body) =>
    '(let ${name.name} ${sx(value)} ${sx(body)})',
  LambdaExpr(:final binders, :final body) =>
    '(λ ${binders.map(sb).join(' ')} ${sx(body)})',
  IfExpr(:final condition, :final thenBranch, :final elseBranch) =>
    '(if ${sx(condition)} ${sx(thenBranch)} ${sx(elseBranch)})',
  MatchExpr(:final scrutinees, :final arms) =>
    '(match ${scrutinees.map(sx).join(' ')}${arms.map((a) => ' [${sx(a.pattern)} ${sx(a.body)}]').join()})',
  AscriptionExpr(:final expr, :final type) => '(: ${sx(expr)} ${sx(type)})',
  DependentTypeExpr(:final kind, :final binder, :final body) =>
    '(${kind.name} ${sb(binder)} ${sx(body)})',
  ErrorExpr() => '<error>',
};

String sb(Binder b) {
  final names = b.names.map((n) => n.name).join(',');
  return switch (b.kind) {
    BinderKind.membership => '[$names ∈ ${sx(b.domain!)}]',
    BinderKind.typed => '[$names : ${sx(b.domain!)}]',
    BinderKind.untyped => '[$names]',
    BinderKind.relation => '[$names ${b.relation!.symbol} ${sx(b.domain!)}]',
  };
}

String expr(String text) {
  final r = parseExpressionString(text);
  expect(
    r.diagnostics,
    isEmpty,
    reason: const TextDiagnosticRenderer().renderAll(r.diagnostics),
  );
  return sx(r.expr!);
}

AstModule module(String text) {
  final r = parseString(text);
  expect(
    r.diagnostics,
    isEmpty,
    reason: const TextDiagnosticRenderer().renderAll(r.diagnostics),
  );
  return r.module;
}

List<String> codes(String text) =>
    parseString(text).diagnostics.map((d) => d.code.id).toList();

void main() {
  group('explicit instances (0.75.0)', () {
    test('braces after an expression are its instances, applied or not', () {
      expect(expr('max{i}(a, b)'), '(call (inst max i) a b)');
      expect(expr('max{i}'), '(inst max i)');
      expect(expr('f{i, j}(x)'), '(call (inst f i j) x)');
      // An instance is any expression, a call or another `f{i}` too.
      expect(
        expr('le{T.toLE{x}}(a, b)'),
        '(call (inst le (inst (. T toLE) x)) a b)',
      );
      // Postfix: tighter than any operator.
      expect(expr('max{i}(a, b) + 1'), '(+ (call (inst max i) a b) 1)');
    });

    test('a set literal is unchanged where nothing precedes it', () {
      expect(expr('{a, b}'), '(set a b)');
      expect(expr('f({a})'), '(call f (set a))');
    });

    test('empty braces are an error', () {
      expect(parseExpressionString('max{}(a, b)').diagnostics, isNotEmpty);
    });

    test('the printer writes them with no space, and they read back', () {
      final source = 'theorem t: le{x}(a, b) ∧ max{SupToMax(P)}(a, b) = a\n';
      final printed = const AstPrinter().printModule(module(source));
      expect(printed, contains('le{x}(a, b) ∧ max{SupToMax(P)}(a, b) = a'));
      expect(module(printed), module(source));
    });
  });

  test('@ takes a name, and its call is one of @h (0.152.0)', () {
    expect(expr('f(@h)'), '(call f (@ h))');
    expect(expr('@h(a, b)'), '(call (@ h) a b)');
    expect(parseExpressionString('@(f)').diagnostics, isNotEmpty);
    expect(parseExpressionString('f(@)').diagnostics, isNotEmpty);
  });

  group('precedence and associativity', () {
    final cases = {
      'a + b * c': '(+ a (* b c))',
      'a - b - c': '(- (- a b) c)',
      'a ^ b ^ c': '(^ a (^ b c))',
      '-a ^ 2': '(- (^ a 2))',
      '-a * b': '(* (- a) b)',
      'a * -b': '(* a (- b))',
      'P → Q → R': '(→ P (→ Q R))',
      'P ∧ Q ∨ R': '(∨ (∧ P Q) R)',
      'P ∨ Q ∧ R': '(∨ P (∧ Q R))',
      'P ∧ Q → R ↔ S': '(↔ (→ (∧ P Q) R) S)',
      '¬ a = b': '(¬ (= a b))',
      '¬ P ∧ Q': '(∧ (¬ P) Q)',
      'x ∈ A ∪ B ∩ C': '(∈ x (∪ A (∩ B C)))',
      r'A \ B ∪ C': r'(∪ (\ A B) C)',
      'A × B → C': '(→ (× A B) C)',
      'f ∘ g ∘ h': '(∘ f (∘ g h))',
      'f ∘ g(x)': '(∘ f (call g x))',
      'a + b ≤ c * d': '(≤ (+ a b) (* c d))',
      'n ∣ m * k': '(∣ n (* m k))',
      'a % b + c': '(+ (% a b) c)',
    };
    cases.forEach((src, want) => test(src, () => expect(expr(src), want)));

    test('ASCII and Unicode spellings give equal trees', () {
      final a = parseExpressionString('forall x in S: not P(x) -> Q iff R')
          .expr!;
      final b = parseExpressionString('∀ x ∈ S: ¬P(x) → Q ↔ R').expr!;
      expect(a, b);
    });
  });

  group('atoms and postfix', () {
    final cases = {
      'f(a, b)(c)': '(call (call f a b) c)',
      'a.x.y': '(. (. a x) y)',
      'Nat.add_comm': '(. Nat add_comm)',
      'p.1': '(. p 1)',
      'v[i + 1]': '(idx v (+ i 1))',
      '(a, b, c)': '(tuple a b c)',
      '{}': '(set )',
      '{1, 2, 3}': '(set 1 2 3)',
      '{x ∈ S | x > 0}': '(setOf [x ∈ S] (> x 0))',
      '{x | P(x)}': '(setOf [x] (call P x))',
      '{x: ℕ | x > 0}': '(setOf [x : ℕ] (> x 0))',
      '{x ∈ S | |x| > 1}': '(setOf [x ∈ S] (> (abs x) 1))',
      '|a - |b||': '(abs (- a (abs b)))',
      '(x : ℝ)': '(: x ℝ)',
      '(a + b : ℝ)': '(: (+ a b) ℝ)',
      '(x: A) → B(x)': '(pi [x : A] (call B x))',
      '(x: A) × B(x)': '(sigma [x : A] (call B x))',
      '(x, y: A) → P': '(pi [x,y : A] P)',
      'true ∨ false': '(∨ true false)',
      '"text"': '"text"',
      '30s': '30s',
      '3.14 * r ^ 2': '(* 3.14 (^ r 2))',
    };
    cases.forEach((src, want) => test(src, () => expect(expr(src), want)));
  });

  group('binders and prefix forms', () {
    final cases = {
      '∀ a, b ∈ ℕ: a + b = b + a': '(∀ [a,b ∈ ℕ] (= (+ a b) (+ b a)))',
      '∀ x ∈ A ∪ B: P(x)': '(∀ [x ∈ (∪ A B)] (call P x))',
      '∀ x: ℕ: x ≥ 0': '(∀ [x : ℕ] (≥ x 0))',
      '∀ x: x = x': '(∀ [x] (= x x))',
      '∀ x: ℕ, y ∈ S: P': '(∀ [x : ℕ] [y ∈ S] P)',
      '∃ k ∈ ℕ: n = 2 * k': '(∃ [k ∈ ℕ] (= n (* 2 k)))',
      '∃! x ∈ S: P(x)': '(∃! [x ∈ S] (call P x))',
      // Bounded relation binders (Lean's binder predicates).
      '∀ ε > 0: ε = ε': '(∀ [ε > 0] (= ε ε))',
      '∃ p ≥ n + 1: P(p)': '(∃ [p ≥ (+ n 1)] (call P p))',
      '∀ a, b < c, d ∈ S: P': '(∀ [a,b < c] [d ∈ S] P)',
      '∀ x ∉ S: P': '(∀ [x ∉ S] P)',
      '∀ T ⊆ S: P': '(∀ [T ⊆ S] P)',
      'P ∧ ∀ x ∈ S: Q ∨ R': '(∧ P (∀ [x ∈ S] (∨ Q R)))',
      'λ x ↦ x + 1': '(λ [x] (+ x 1))',
      'fun x: ℕ => x': '(λ [x : ℕ] x)',
      'λ a, b ↦ a + b': '(λ [a,b] (+ a b))',
      'if x > 0 then x else -x': '(if (> x 0) x (- x))',
    };
    cases.forEach((src, want) => test(src, () => expect(expr(src), want)));

    test('quantifier body in an indented block', () {
      final m = module(
        'theorem t:\n    ∀ a ∈ ℕ:\n        ∃ b ∈ ℕ:\n            b > a\n',
      );
      final t = m.declarations.single as TheoremDecl;
      expect(sx(t.statement), '(∀ [a ∈ ℕ] (∃ [b ∈ ℕ] (> b a)))');
    });

    test('match arms', () {
      final m = module(
        'definition f(n ∈ ℕ) → ℕ:\n'
        '    match n:\n'
        '        0 ↦ 1\n'
        '        k + 1 => (k + 1) * f(k)\n',
      );
      final d = m.declarations.single as DefinitionDecl;
      expect(sx(d.body), '(match n [0 1] [(+ k 1) (* (+ k 1) (call f k))])');
    });
  });

  group('declarations', () {
    test('module header and imports', () {
      final m = module('module A.B\nimport Std.Sets\nimport C\n');
      expect(m.header!.name.dotted, 'A.B');
      expect(m.imports.map((i) => i.name.dotted), ['Std.Sets', 'C']);
    });

    test('definition: constant, params, result type', () {
      final m = module(
        'definition golden → ℝ: (1 + sqrt(5)) / 2\n'
        'definition Square(x: ℝ): x * x\n'
        'definition unit(): 0\n',
      );
      final [a, b, c] = m.declarations.cast<DefinitionDecl>();
      expect(a.params, isNull);
      expect(sx(a.resultType!), 'ℝ');
      expect(sb(b.params!.single), '[x : ℝ]');
      expect(c.params, isEmpty);
    });

    test('theorem inline, with params, and block body', () {
      final m = module(
        'theorem a: P\n'
        'theorem b(n ∈ ℕ): n + 0 = n\n'
        'theorem c:\n    Q\n',
      );
      final [a, b, c] = m.declarations.cast<TheoremDecl>();
      expect(a.given, isNull);
      expect(sb(b.params!.single), '[n ∈ ℕ]');
      expect(sx(c.statement), 'Q');
    });

    test('given / prove: binders, named and anonymous hypotheses', () {
      final m = module(
        'theorem t:\n'
        '    given:\n'
        '        a, b ∈ ℝ\n'
        '        h: a > 0\n'
        '        b > 0\n'
        '        a ∈ S ∧ b ∈ S\n'
        '    prove:\n'
        '        a * b > 0\n',
      );
      final t = m.declarations.single as TheoremDecl;
      final given = t.given!;
      expect(given[0], isA<GivenBinder>());
      expect(sb((given[0] as GivenBinder).binder), '[a,b ∈ ℝ]');
      expect(sb((given[1] as GivenBinder).binder), '[h : (> a 0)]');
      expect(given[2], isA<GivenHypothesis>());
      // Binder-shaped start, but the line continues: a hypothesis.
      expect(
        sx((given[3] as GivenHypothesis).proposition),
        '(∧ (∈ a S) (∈ b S))',
      );
      expect(sx(t.statement), '(> (* a b) 0)');
    });

    test('proof steps', () {
      final m = module(
        'proof a:\n    strategy automatic\n'
        'proof b: strategy search(depth = 5, timeout = 30s)\n'
        'proof c:\n    by: exact h\n'
        'proof d:\n    by:\n        intro x\n        exact x\n',
      );
      final [a, b, c, d] = m.declarations.cast<ProofDecl>();
      expect((a.step as StrategyStep).args, isNull);
      final args = (b.step as StrategyStep).args!;
      expect(args.map((a) => '${a.name.name}=${sx(a.value)}'), [
        'depth=5',
        'timeout=30s',
      ]);
      expect(c.step, isA<TacticStep>());
      expect((c.step as TacticStep).inline, isTrue);
      expect((d.step as TacticStep).text, 'intro x\nexact x');
      expect((d.step as TacticStep).inline, isFalse);
    });

    test('structure with parents, fields and laws', () {
      final m = module(
        'structure Group extends Monoid, Inv:\n'
        '    carrier: Type\n'
        '    op: carrier → carrier → carrier\n'
        '    laws:\n'
        '        associative\n'
        '        associative_of(op)\n'
        '        inverse: ∀ a ∈ carrier: op(inv(a), a) = e\n',
      );
      final s = m.declarations.single as StructureDecl;
      expect(s.parents.map(sx), ['Monoid', 'Inv']);
      expect(s.fieldDecls.map((f) => f.name.name), ['carrier', 'op']);
      expect(s.laws[0].args, isNull);
      expect(s.laws[0].statement, isNull);
      expect(s.laws[1].args!.map(sx), ['op']);
      expect(s.laws[2].statement, isA<QuantifierExpr>());
    });

    test('a field named laws is still a field', () {
      final m = module('structure S:\n    laws: Type\n');
      final s = m.declarations.single as StructureDecl;
      expect(s.fieldDecls.single.name.name, 'laws');
      expect(s.laws, isEmpty);
    });

    test('instance with assignments and law proofs', () {
      final m = module(
        'instance I: Monoid(ℕ):\n'
        '    unit := 0\n'
        '    laws:\n'
        '        left: strategy automatic\n'
        '        right: by:\n'
        '            simp\n',
      );
      final i = m.declarations.single as InstanceDecl;
      expect(sx(i.target), '(call Monoid ℕ)');
      expect(i.assignments.single.name.name, 'unit');
      expect(i.lawProofs.map((l) => l.name.name), ['left', 'right']);
      expect((i.lawProofs[1].step as TacticStep).text, 'simp');
    });

    test('axiom and law', () {
      final m = module(
        'axiom choice: P\nlaw comm(op): ∀ a, b: op(a, b) = op(b, a)\n',
      );
      expect(m.declarations[0], isA<AxiomDecl>());
      expect(m.declarations[1], isA<LawDecl>());
    });

    test('spans cover the declaration and its name', () {
      final m = module('theorem foo: a = a\n');
      final t = m.declarations.single as TheoremDecl;
      expect(t.span.text, 'theorem foo: a = a');
      expect(t.name.span.text, 'foo');
      expect(t.statement.span.text, 'a = a');
    });
  });

  group('diagnostics and recovery', () {
    test('mixed-direction chains are rejected with a hint', () {
      final r = parseString('theorem t: 0 < x > 1\n');
      final d = r.diagnostics.single;
      expect(d.code, ParseCodes.chainedRelation);
      expect(d.hints.single, contains('all one way'));
    });

    test('same-direction chains parse as one chain', () {
      final r = parseString('theorem t: 0 < x ≤ 1\n');
      expect(r.diagnostics, isEmpty);
      final t = r.module.declarations.single as TheoremDecl;
      expect(sx(t.statement), '(chain 0 < x ≤ 1)');
    });

    test('missing colon after theorem name', () {
      final d = parseString('theorem foo a = a\n').diagnostics.single;
      expect(d.code, ParseCodes.expectedColon);
      expect(d.span.text, 'a');
    });

    test('keyword used as a name', () {
      final d = parseString('theorem proof: P\n').diagnostics.single;
      expect(d.code, ParseCodes.expectedIdentifier);
      expect(d.message, contains('keyword'));
    });

    test('several errors in one file, one per broken declaration', () {
      expect(
        codes(
          'theorem a P\n'
          'theorem ok: P\n'
          'definition b(: x\n'
          'proof c:\n    oops\n'
          'theorem ok2: Q\n',
        ),
        // `b(: x` both leaves '(' unclosed (layout, PL1113) and lacks a
        // parameter name (parser, PL1112).
        ['PL1103', 'PL1113', 'PL1112', 'PL1111'],
      );
      final r = parseString('theorem a P\ntheorem ok: P\ntheorem ok2: Q\n');
      expect(r.module.declarations.map((d) => d.name.name), ['ok', 'ok2']);
    });

    test('structure members recover line by line', () {
      final r = parseString(
        'structure S:\n'
        '    a Type\n'
        '    b: ℕ\n'
        '    c ℕ\n'
        '    d: ℕ\n',
      );
      expect(r.diagnostics.map((d) => d.code.id), ['PL1103', 'PL1103']);
      final s = r.module.declarations.single as StructureDecl;
      expect(s.fieldDecls.map((f) => f.name.name), ['b', 'd']);
    });

    test('import after a declaration', () {
      expect(codes('theorem t: P\nimport A\n'), ['PL1110']);
    });

    test('misplaced module header', () {
      expect(codes('import A\nmodule M\n'), ['PL1109']);
    });

    test('given without prove', () {
      expect(codes('theorem t:\n    given:\n        x ∈ ℕ\n'), ['PL1107']);
    });

    test('expected declaration at top level', () {
      expect(codes('a + b\ntheorem t: P\n'), ['PL1102']);
    });

    test('unexpected top-level indentation', () {
      expect(codes('    theorem t: P\n'), ['PL1100']);
    });

    test('several binder names before a parenthesised type need an arrow', () {
      expect(codes('definition F: (x, y: A)\n'), ['PL1106']);
    });
  });
}
