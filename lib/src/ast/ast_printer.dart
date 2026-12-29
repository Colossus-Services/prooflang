// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'ast.dart';

/// Prints an AST as canonical ProofLang: Unicode operators, 4-space
/// indentation, and the minimum parentheses needed to reparse to an equal
/// AST. `parse(print(parse(x))) == parse(x)` is the property this printer is
/// tested against (`test/ast/roundtrip_test.dart`).
///
/// It is also the formatter that a future `prooflang format` will use, so
/// its output is deterministic: no information other than the AST is used.
final class AstPrinter {
  static const _step = '    ';

  const AstPrinter();

  /// [value] as a string literal, escaped as the lexer reads it back (`\\`,
  /// `\"`, `\n`, `\t`). For string literals and (since 0.64.0) an extern's
  /// quoted Lean name.
  static String _quoted(String value) =>
      '"${value.replaceAll('\\', r'\\').replaceAll('"', r'\"').replaceAll('\n', r'\n').replaceAll('\t', r'\t')}"';

  String printModule(AstModule module) {
    final sections = <String>[];
    if (module.header != null) {
      sections.add('module ${module.header!.name.dotted}\n');
    }
    if (module.imports.isNotEmpty) {
      sections.add(
        module.imports
            .map((i) => 'import ${i.isLean ? 'lean ' : ''}${i.name.dotted}\n')
            .join(),
      );
    }
    for (final d in module.declarations) {
      sections.add(printDeclaration(d));
    }
    return sections.join('\n');
  }

  String printDeclaration(Declaration d) => switch (d) {
    DefinitionDecl(terminationBy: null, decreasingBy: null) => _headedBody(
      '${d.mutual ? 'mutual ' : ''}definition ${d.name.name}${_params(d.params)}'
      '${d.resultType == null ? '' : ' → ${printExpr(d.resultType!)}'}',
      d.body,
    ),
    // With termination clauses the body is a block, the clauses after it.
    DefinitionDecl(:final terminationBy, :final decreasingBy) =>
      '${d.mutual ? 'mutual ' : ''}definition ${d.name.name}${_params(d.params)}'
          '${d.resultType == null ? '' : ' → ${printExpr(d.resultType!)}'}:\n'
          '$_step${printExpr(d.body, indent: _step)}\n'
          '${terminationBy == null ? '' : '${_step}termination_by ${printExpr(terminationBy, indent: _step)}\n'}'
          '${decreasingBy == null ? '' : '${_step}decreasing ${_proofStep(decreasingBy, _step)}\n'}',
    TheoremDecl(given: null) => _headedBody(
      '${d.mutual ? 'mutual ' : ''}theorem ${d.name.name}${_params(d.params)}',
      d.statement,
    ),
    TheoremDecl(:final given?) => _givenProve(d, given),
    AxiomDecl() => _headedBody(
      'axiom ${d.name.name}${_params(d.params)}',
      d.statement,
    ),
    LawDecl() => _headedBody(
      'law ${d.name.name}${_params(d.params)}',
      d.statement,
    ),
    // The type is printed at the power the parser reads it at (above the
    // relations), so a function-typed result gets the parentheses that
    // keep `=` from being read as an equation.
    ExternDecl() =>
      'extern ${d.isClass ? 'class ' : ''}${d.name.name}'
          '${d.levelParams == null ? '' : '.{${d.levelParams!.map((u) => u.name).join(', ')}}'}'
          '${_params(d.params)} → '
          '${_expr(d.type, BinaryOperator.relationPower + 1, tail: false, indent: '')}'
          ' = ${d.leanName.quoted ? _quoted(d.leanName.dotted) : d.leanName.dotted}'
          '${d.leanModule == null ? '' : ' from ${d.leanModule!.dotted}'}'
          '${d.projectedConstructor == null ? '' : ' projects field ${d.projectedField} of ${d.projectedConstructor!.name}'}'
          '${d.unfolding == null ? '' : ' unfolds to ${printExpr(d.unfolding!)}'}\n',
    ProofDecl() =>
      'proof ${d.name.name}:\n$_step${_proofStep(d.step, _step)}\n',
    StructureDecl() => _structure(d),
    CoercionDecl(:final function) => 'coercion ${printExpr(function)}\n',
    InductiveDecl(
      :final name,
      :final params,
      :final constructors,
      :final type,
      :final mutual,
    ) =>
      '${mutual ? 'mutual ' : ''}inductive ${name.name}${_params(params)}'
          '${type == null ? '' : ' → ${_beforeColon(type)}'}:\n'
          '${constructors.map((c) => '$_step${c.name.name}${_params(c.params)}${c.result == null ? '' : ' → ${printExpr(c.result!, indent: _step)}'}\n').join()}',
    InstanceDecl() => _instance(d),
  };

  /// `header: expr` on one line, or `header:` and the expression indented on
  /// the next line when the expression spans several lines (a `match`).
  String _headedBody(String header, Expr body) {
    final inline = printExpr(body);
    if (!inline.contains('\n')) return '$header: $inline\n';
    return '$header:\n$_step${printExpr(body, indent: _step)}\n';
  }

  String _givenProve(TheoremDecl d, List<GivenItem> given) {
    final out = StringBuffer()
      ..writeln(
        '${d.mutual ? 'mutual ' : ''}theorem ${d.name.name}${_params(d.params)}:',
      )
      ..writeln('${_step}given:');
    const itemIndent = '$_step$_step';
    for (final item in given) {
      final text = switch (item) {
        GivenBinder(:final binder) => _binder(binder, indent: itemIndent),
        GivenHypothesis(:final proposition) => printExpr(
          proposition,
          indent: itemIndent,
        ),
      };
      out.writeln('$itemIndent$text');
    }
    out
      ..writeln('${_step}prove:')
      ..writeln('$itemIndent${printExpr(d.statement, indent: itemIndent)}');
    return out.toString();
  }

  String _structure(StructureDecl d) {
    final out = StringBuffer(
      '${d.isClass ? 'class' : 'structure'} ${d.name.name}${_params(d.params)}',
    );
    if (d.parents.isNotEmpty) {
      out.write(' extends ${d.parents.map(_list).join(', ')}');
    }
    out.writeln(':');
    for (final f in d.fieldDecls) {
      out.writeln('$_step${f.name.name}: ${printExpr(f.type, indent: _step)}');
    }
    if (d.laws.isNotEmpty) {
      out.writeln('${_step}laws:');
      const lawIndent = '$_step$_step';
      for (final law in d.laws) {
        out.write('$lawIndent${law.name.name}');
        if (law.args != null) out.write('(${law.args!.map(_list).join(', ')})');
        if (law.statement != null) {
          out.write(': ${printExpr(law.statement!, indent: lawIndent)}');
        }
        out.writeln();
      }
    }
    return out.toString();
  }

  String _instance(InstanceDecl d) {
    final out = StringBuffer()
      ..writeln('instance ${d.name.name}: ${_beforeColon(d.target)}:');
    for (final a in d.assignments) {
      out.writeln(
        '$_step${a.name.name} := ${printExpr(a.value, indent: _step)}',
      );
    }
    if (d.lawProofs.isNotEmpty) {
      out.writeln('${_step}laws:');
      const lawIndent = '$_step$_step';
      for (final p in d.lawProofs) {
        out.writeln(
          '$lawIndent${p.name.name}: ${_proofStep(p.step, lawIndent)}',
        );
      }
    }
    return out.toString();
  }

  /// A proof step written on a line whose indentation is [lineIndent].
  String _proofStep(ProofStep step, String lineIndent) => switch (step) {
    StrategyStep(:final name, :final args) =>
      'strategy ${name.name}'
          '${args == null ? '' : '(${args.map((a) => '${a.name.name} = ${_list(a.value)}').join(', ')})'}',
    // `cases h: P ∨ Q` / `split`, then each branch's label one level deeper
    // and its proof one level deeper still.
    CasesStep(:final name, :final disjunction, :final left, :final right) =>
      'cases ${name.name}: ${printExpr(disjunction, indent: lineIndent)}\n'
          '${_branches(left, right, lineIndent)}',
    SplitStep(:final left, :final right) =>
      'split\n${_branches(left, right, lineIndent)}',
    // `induction t`, then each constructor's case one level deeper and its
    // proof one level deeper still.
    StructuralInductionStep(:final variable, :final cases) => [
      'induction ${variable.name}',
      for (final c in cases) ...[
        '$lineIndent$_step${c.constructor.name}'
            '${c.bindings.isEmpty ? '' : '(${c.bindings.map((b) => b.name).join(', ')})'}'
            '${c.hypotheses.map((h) => ', ${h.name}').join()}:',
        '$lineIndent$_step$_step${_proofStep(c.body, '$lineIndent$_step$_step')}',
      ],
    ].join('\n'),
    // `cases n:`, then each case's label one level deeper and its proof
    // one level deeper still.
    ShapeCasesStep(
      :final variable,
      :final numerals,
      :final predecessor,
      :final rest,
    ) =>
      [
        'cases ${variable.name}:',
        for (final (i, p) in numerals.indexed) ...[
          '$lineIndent$_step$i:',
          '$lineIndent$_step$_step${_proofStep(p, '$lineIndent$_step$_step')}',
        ],
        '$lineIndent$_step${predecessor.name} + ${numerals.length}:',
        '$lineIndent$_step$_step${_proofStep(rest, '$lineIndent$_step$_step')}',
      ].join('\n'),
    // `induction n strong, ih:`, then its proof one level deeper.
    StrongInductionStep(:final variable, :final hypothesis, :final body) =>
      'induction ${variable.name} strong, ${hypothesis.name}:\n'
          '$lineIndent$_step${_proofStep(body, '$lineIndent$_step')}',
    // `induction n`, then each case's label one level deeper and its proof
    // one level deeper still.
    InductionStep(
      :final variable,
      :final zero,
      :final predecessor,
      :final hypothesis,
      :final succ,
    ) =>
      'induction ${variable.name}\n'
          '$lineIndent${_step}zero:\n'
          '$lineIndent$_step$_step${_proofStep(zero, '$lineIndent$_step$_step')}\n'
          '$lineIndent${_step}succ ${predecessor.name}, ${hypothesis.name}:\n'
          '$lineIndent$_step$_step${_proofStep(succ, '$lineIndent$_step$_step')}',
    TacticStep(:final text, inline: true) => 'by: $text',
    TacticStep(:final text) =>
      'by:\n${text.split('\n').map((l) => l.isEmpty ? '' : '$lineIndent$_step$l').join('\n')}',
    // `calc:`, then the first term and each link one level deeper, each
    // justification one level deeper still.
    CalcStep(:final first, :final links) => [
      'calc:',
      '$lineIndent$_step${printExpr(first, indent: '$lineIndent$_step')}',
      for (final l in links)
        '$lineIndent$_step${l.op.symbol} '
            '${_expr(l.term, BinaryOperator.calcTermPower(l.op), tail: true, indent: '$lineIndent$_step')}'
            '${l.justification == null ? '' : '\n$lineIndent$_step$_step${_proofStep(l.justification!, '$lineIndent$_step$_step')}'}',
    ].join('\n'),
    // One claim per line, each justification indented under its claim;
    // the caller has already written [lineIndent] before the first line.
    StructuredProof(:final steps, :final conclusion) => [
      for (final s in steps) _claim(s, lineIndent),
      if (conclusion != null) _proofStep(conclusion, lineIndent),
    ].join('\n$lineIndent'),
  };

  /// The `left:` and `right:` blocks of a `cases` or `split` step at
  /// [lineIndent]: each label one level deeper, its proof one more. For
  /// [_proofStep].
  String _branches(
    StructuredProof left,
    StructuredProof right,
    String lineIndent,
  ) {
    final label = '$lineIndent$_step';
    final body = '$label$_step';
    return '${label}left:\n$body${_proofStep(left, body)}\n'
        '${label}right:\n$body${_proofStep(right, body)}';
  }

  /// One step of a structured proof, its justification (if any) indented
  /// under it. For [_proofStep]'s structured proofs.
  String _claim(StructuredStep s, String lineIndent) {
    String justified(ProofStep? j) => j == null
        ? ''
        : '\n$lineIndent$_step${_proofStep(j, '$lineIndent$_step')}';
    return switch (s) {
      HaveStep(:final name, :final statement, :final justification) =>
        'have ${name.name}: ${printExpr(statement, indent: lineIndent)}'
            '${justified(justification)}',
      IntroStep(:final names) => 'intro ${names.map((n) => n.name).join(', ')}',
      ObtainStep(
        :final witness,
        :final type,
        :final hypotheses,
        :final statements,
        :final justification,
      ) =>
        'obtain ${witness.name} ∈ '
            '${_expr(type, BinaryOperator.relationPower + 1, tail: false, indent: lineIndent)}'
            '${[for (var i = 0; i < hypotheses.length; i++) ', ${hypotheses[i].name}: ${printExpr(statements[i], indent: lineIndent)}'].join()}'
            '${justified(justification)}',
      UseStep(:final witness) =>
        'use ${printExpr(witness, indent: lineIndent)}',
      SupposeStep(:final name) => 'suppose ${name.name}',
    };
  }

  String _params(List<Binder>? params) =>
      params == null ? '' : '(${params.map(_paramBinder).join(', ')})';

  String _paramBinder(Binder b) => _binder(b);

  /// A binder. Domains are followed by `,`, `:`, `)` or `|`, so prefix forms
  /// in them are parenthesised.
  String _binder(Binder b, {String indent = ''}) {
    final names = b.names.map((n) => n.name).join(', ');
    // Strict implicit in its Unicode form (`⦃x: α⦄`, since 0.77.0), the
    // canonical spelling; `{{x: α}}` reads back the same.
    if (b.strict) {
      return '⦃$names: ${_expr(b.domain!, 0, tail: true, indent: indent)}⦄';
    }
    if (b.implicit) {
      return '{$names: ${_expr(b.domain!, 0, tail: true, indent: indent)}}';
    }
    // `[i: C]` (since 0.109.0): an instance binder of a Π type.
    if (b.instance) {
      return '[$names: ${_expr(b.domain!, 0, tail: true, indent: indent)}]';
    }
    // `(s: Setoid(α))` (since 0.77.0): explicit despite a class type.
    if (b.explicit) {
      return '($names: ${_expr(b.domain!, 0, tail: true, indent: indent)})';
    }
    return switch (b.kind) {
      BinderKind.membership =>
        '$names ∈ ${_expr(b.domain!, BinaryOperator.relationPower + 1, tail: false, indent: indent)}',
      BinderKind.typed =>
        '$names: ${_expr(b.domain!, 0, tail: false, indent: indent)}',
      BinderKind.untyped => names,
      BinderKind.relation =>
        '$names ${b.relation!.symbol} ${_expr(b.domain!, BinaryOperator.relationPower + 1, tail: false, indent: indent)}',
    };
  }

  /// An expression followed by `:` (a structure parent or instance target).
  String _beforeColon(Expr e) => _expr(e, 0, tail: false, indent: '');

  /// An element of a comma-separated list.
  String _list(Expr e) => _expr(e, 0, tail: false, indent: '');

  /// Prints [e] as a complete expression. [indent] is the indentation of the
  /// line the expression starts on; it only matters for `match`, whose arms
  /// go on following lines.
  String printExpr(Expr e, {String indent = ''}) =>
      _expr(e, 0, tail: true, indent: indent);

  /// Binding power of the outermost construct of [e]; atoms and postfix
  /// forms bind tightest.
  static int _power(Expr e) => switch (e) {
    BinaryExpr(:final op) => op.bindingPower,
    RelationChainExpr(:final ops) => ops.first.bindingPower,
    CongruenceExpr() => BinaryOperator.relationPower,
    UnaryExpr(:final op) => op.bindingPower,
    QuantifierExpr() ||
    BigOperatorExpr() ||
    LetExpr() ||
    LambdaExpr() ||
    IfExpr() ||
    MatchExpr() => 0,
    DependentTypeExpr(kind: DependentKind.pi) =>
      BinaryOperator.implies.bindingPower,
    DependentTypeExpr(kind: DependentKind.sigma) =>
      BinaryOperator.product.bindingPower,
    _ => postfixPower,
  };

  /// Whether [e], printed unparenthesized, ends with an ascription of a
  /// name (`(x: T)`), which before `→` or `×` the parser reads as a Π or
  /// Σ binder. For [_bare]'s binary operators. Its last operand is what
  /// ends it; any other form ends with its own delimiter or keyword.
  static bool _endsWithNameAscription(Expr e) => switch (e) {
    AscriptionExpr(expr: NameExpr()) => true,
    BinaryExpr(:final right) => _endsWithNameAscription(right),
    RelationChainExpr(:final operands) => _endsWithNameAscription(
      operands.last,
    ),
    UnaryExpr(:final operand) => _endsWithNameAscription(operand),
    _ => false,
  };

  /// Prefix forms whose body extends as far right as possible. They can
  /// only appear unparenthesised where nothing follows them ([tail]).
  static bool _extendsRight(Expr e) =>
      e is QuantifierExpr ||
      e is BigOperatorExpr ||
      e is LetExpr ||
      e is LambdaExpr ||
      e is IfExpr ||
      e is MatchExpr;

  /// Prints [e] where the parser expects an operand of at least [minPower].
  /// [tail] says whether the text after [e] ends the expression (a closing
  /// delimiter or end of line); if not, right-extending forms need parens.
  String _expr(
    Expr e,
    int minPower, {
    required bool tail,
    required String indent,
  }) {
    final needsParens = _power(e) < minPower || (_extendsRight(e) && !tail);
    if (needsParens) return '(${_bare(e, true, indent)})';
    return _bare(e, tail, indent);
  }

  String _bare(Expr e, bool tail, String indent) {
    switch (e) {
      case NameExpr(:final name):
        return name;
      case NatLiteral(:final value):
        return value.toString();
      case DecimalLiteral(:final text):
        return text;
      case StringLiteral(:final value):
        return _quoted(value);
      case DurationLiteral(:final amount, :final unit):
        return '$amount${unit.name}';
      case BoolLiteral(:final value):
        return '$value';
      case BinaryExpr(:final op, :final left, :final right):
        final p = op.bindingPower;
        final (lp, rp) = switch (op.associativity) {
          Associativity.left => (p, p + 1),
          Associativity.right => (p + 1, p),
          Associativity.none => (p + 1, p + 1),
        };
        var l = _expr(left, lp, tail: false, indent: indent);
        // `s ⊆ (e: T) → P` would read back as `s ⊆ ((e: T) → P)`, a Π
        // binder (since 0.71.0): the left side is parenthesized then,
        // unless [_expr] already did (for precedence).
        final wrapped = _power(left) < lp || _extendsRight(left);
        if ((op == BinaryOperator.implies || op == BinaryOperator.product) &&
            !wrapped &&
            _endsWithNameAscription(left)) {
          l = '($l)';
        }
        final r = _expr(right, rp, tail: tail, indent: indent);
        return '$l ${op.symbol} $r';
      case CongruenceExpr(:final left, :final right, :final modulus):
        // Operands bind tighter than the relation, as for `=`.
        const p = BinaryOperator.relationPower + 1;
        return '${_expr(left, p, tail: false, indent: indent)} ≡ '
            '${_expr(right, p, tail: false, indent: indent)} '
            '(mod ${printExpr(modulus, indent: indent)})';
      case FactorialExpr(:final operand):
        return '${_expr(operand, postfixPower, tail: false, indent: indent)}!';
      case RelationChainExpr(:final operands, :final ops):
        // Relations are non-associative, so every operand binds tighter.
        final p = ops.first.bindingPower + 1;
        final out = StringBuffer(
          _expr(operands.first, p, tail: false, indent: indent),
        );
        for (var i = 0; i < ops.length; i++) {
          final last = i == ops.length - 1;
          out.write(' ${ops[i].symbol} ');
          out.write(
            _expr(operands[i + 1], p, tail: last && tail, indent: indent),
          );
        }
        return out.toString();
      case UnaryExpr(:final op, :final operand):
        final inner = _expr(
          operand,
          op.bindingPower,
          tail: tail,
          indent: indent,
        );
        // `- -x` must keep its space: `--` starts a comment.
        final sep = op == UnaryOperator.neg && inner.startsWith('-') ? ' ' : '';
        return '${op.symbol}$sep$inner';
      case CallExpr(:final callee, :final args):
        return '${_expr(callee, postfixPower, tail: false, indent: indent)}'
            '(${args.map(_list).join(', ')})';
      // No space before the braces (`max{i}`), the canonical spelling.
      case InstanceArgsExpr(:final target, :final instances, :final named):
        return '${_expr(target, postfixPower, tail: false, indent: indent)}'
            '{${[...instances.map(_list), for (final n in named) '${n.name.name} := ${_list(n.value)}'].join(', ')}}';
      case AllArgumentsExpr(:final target):
        return '@${target.name}';
      case UniverseLevelsExpr(:final target, :final levels):
        return '${_expr(target, postfixPower, tail: false, indent: indent)}'
            '.{${levels.map(_list).join(', ')}}';
      case IndexExpr(:final target, :final index):
        return '${_expr(target, postfixPower, tail: false, indent: indent)}'
            '[${printExpr(index)}]';
      case FieldAccessExpr(:final target, :final field):
        return '${_expr(target, postfixPower, tail: false, indent: indent)}'
            '.${field.name}';
      case TupleExpr(:final elements):
        return '(${elements.map(_list).join(', ')})';
      case SetLiteralExpr(:final elements):
        return '{${elements.map(_list).join(', ')}}';
      case ListExpr(:final elements):
        return '[${elements.map(_list).join(', ')}]';
      case SetBuilderExpr(:final binder, :final predicate):
        return '{${_binder(binder)} | ${printExpr(predicate)}}';
      case SetImageExpr(:final value, :final binder):
        // No parentheses needed: `|` is never a binary operator, so every
        // expression form stops before it.
        return '{${printExpr(value)} | ${_binder(binder)}}';
      case AbsExpr(:final operand):
        return '|${printExpr(operand)}|';
      case QuantifierExpr(:final quantifier, :final binders, :final body):
        return '${quantifier.symbol} ${_binderList(binders, indent)}: '
            '${_expr(body, 0, tail: tail, indent: indent)}';
      case LetExpr(:final name, :final type, :final value, :final body):
        // The value is followed by `:`, so a right-extending value needs
        // parentheses (`tail: false`).
        final typed = type == null
            ? ''
            : ': ${_expr(type, 0, tail: false, indent: indent)}';
        return 'let ${name.name}$typed := '
            '${_expr(value, 0, tail: false, indent: indent)}: '
            '${_expr(body, 0, tail: tail, indent: indent)}';
      case BigOperatorExpr(:final op, :final binder, :final body):
        return '${op.symbol} ${_binder(binder, indent: indent)}: '
            '${_expr(body, 0, tail: tail, indent: indent)}';
      case LambdaExpr(:final binders, :final body):
        return 'λ ${_binderList(binders, indent)} ↦ '
            '${_expr(body, 0, tail: tail, indent: indent)}';
      case IfExpr(:final condition, :final thenBranch, :final elseBranch):
        return 'if ${_expr(condition, 0, tail: false, indent: indent)} '
            'then ${_expr(thenBranch, 0, tail: false, indent: indent)} '
            'else ${_expr(elseBranch, 0, tail: tail, indent: indent)}';
      case MatchExpr(:final scrutinees, :final arms):
        final armIndent = '$indent$_step';
        final out = StringBuffer('match ${scrutinees.map(_list).join(', ')}:');
        for (final arm in arms) {
          out
            ..write('\n$armIndent')
            ..write(_expr(arm.pattern, 0, tail: false, indent: armIndent))
            ..write(' ↦ ')
            ..write(printExpr(arm.body, indent: armIndent));
        }
        return out.toString();
      case AscriptionExpr(:final expr, :final type):
        return '(${_expr(expr, 0, tail: false, indent: indent)}: ${printExpr(type)})';
      case DependentTypeExpr(:final kind, :final binder, :final body):
        final power = _power(e);
        // An implicit binder brings its own braces (`{x: α} → β`, `⦃x: α⦄
        // → β`, since 0.79.0), an instance one its brackets (`[i: C] → β`,
        // since 0.109.0); an explicit one is parenthesized.
        final b = binder.implicit || binder.instance
            ? _binder(binder)
            : '(${_binder(binder)})';
        return '$b ${kind.symbol} '
            '${_expr(body, power, tail: tail, indent: indent)}';
      case ErrorExpr():
        return '<error>';
    }
  }

  /// Binder groups of a quantifier or λ. An untyped group directly before
  /// the quantifier's `:` is fine; everywhere else the comma-separated layout
  /// matches what the parser reads back.
  String _binderList(List<Binder> binders, String indent) =>
      binders.map((b) => _binder(b, indent: indent)).join(', ');
}
