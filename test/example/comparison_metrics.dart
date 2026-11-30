// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

/// Shared measurements for the Lean → ProofLang examples
/// (example/lean_to_prooflang/*/COMPARISON.md). Each example's test pins its
/// table in COMPARISON.md, so a write-up can never drift from the code it
/// describes. Regenerate the tables with UPDATE_GOLDENS=1.
///
/// The same rules are applied to both languages:
/// - a *code line* is a non-blank line that is not only a comment;
/// - *tokens* are identifiers/numbers (letters, digits, `_`, `'`, `.`,
///   subscripts) or single symbols, counted on code, comments excluded;
/// - each code line belongs to a definition, a theorem statement, or a
///   proof (anything else — `namespace`, `module` — is "other").

/// Per-category code lines and tokens.
final class Metrics {
  final Map<String, int> lines = {};
  final Map<String, int> tokens = {};

  void add(String category, String code) {
    lines[category] = (lines[category] ?? 0) + 1;
    tokens[category] = (tokens[category] ?? 0) + countTokens(code);
  }

  int get totalLines => lines.values.fold(0, (a, b) => a + b);

  int get totalTokens => tokens.values.fold(0, (a, b) => a + b);
}

final _token = RegExp(r"[\p{L}\p{N}_'.!?₀-₉]+|[^\s\p{L}\p{N}]", unicode: true);

int countTokens(String code) => _token.allMatches(code).length;

/// Lean: line-based. `/- … -/` blocks and `--` comments are removed; a
/// top-level `def` starts a definition; a `theorem` is a statement up to the
/// line holding `:=`, and a proof after it.
Metrics measureLean(String text) {
  final m = Metrics();
  var inBlockComment = false;
  String? decl; // 'definition' | 'statement' | 'proof'
  for (final raw in text.split('\n')) {
    var line = raw;
    if (inBlockComment) {
      final close = line.indexOf('-/');
      if (close < 0) continue;
      line = line.substring(close + 2);
      inBlockComment = false;
    }
    final open = line.indexOf('/-');
    if (open >= 0) {
      final close = line.indexOf('-/', open + 2);
      if (close < 0) {
        inBlockComment = true;
        line = line.substring(0, open);
      } else {
        line = line.substring(0, open) + line.substring(close + 2);
      }
    }
    final comment = line.indexOf('--');
    if (comment >= 0) line = line.substring(0, comment);
    final code = line.trim();
    if (code.isEmpty) continue;

    if (!line.startsWith(' ')) {
      if (code.startsWith('def ')) {
        decl = 'definition';
      } else if (code.startsWith('theorem ')) {
        decl = 'statement';
      } else {
        decl = null;
        m.add('other', code);
        continue;
      }
    }
    m.add(decl ?? 'other', code);
    if (decl == 'statement' && code.contains(':=')) decl = 'proof';
  }
  return m;
}

/// ProofLang: by declaration, from the parser's spans. Declarations named
/// in [excludeDeclarations] (and their proofs) are left out — for Mathlib
/// bridges, which the Lean baseline has no counterpart for.
Metrics measureProofLang(
  String text, {
  Set<String> excludeDeclarations = const {},
}) {
  final file = SourceFile('Example.prooflang', text);
  final r = parse(file);
  final category = <int, String?>{}; // line → category
  for (final d in r.module.declarations) {
    final c = excludeDeclarations.contains(d.name.name)
        ? null
        : switch (d) {
            ProofDecl() => 'proof',
            TheoremDecl() => 'statement',
            _ => 'definition',
          };
    final first = file.lineOf(d.span.start);
    final last = file.lineOf(d.span.end);
    for (var l = first; l <= last; l++) {
      category[l] = c ?? '_excluded';
    }
  }
  final m = Metrics();
  for (var l = 1; l <= file.lineCount; l++) {
    var line = file.lineText(l);
    final comment = line.indexOf('--');
    if (comment >= 0) line = line.substring(0, comment);
    final code = line.trim();
    if (code.isEmpty) continue;
    final c = category[l] ?? 'other';
    if (c == '_excluded') continue;
    m.add(c, code);
  }
  return m;
}

/// The Markdown table comparing [lean] (`Baseline.lean`) with [pl]
/// (the ProofLang file [proofLangFile]) and, when given, [automated] (the
/// same development proved with automation, [automatedFile]).
///
/// With [steps] (one per ProofLang column, from [proofSteps]), a last row
/// says how the proofs are given: strategy steps / `by:` blocks.
String renderTable(
  Metrics lean,
  Metrics pl,
  String proofLangFile, {
  Metrics? automated,
  String? automatedFile,
  List<({int strategies, int tactics})>? steps,
}) {
  final columns = [lean, pl, ?automated];
  String row(String label, String category) {
    String cell(Metrics m) =>
        '${m.lines[category] ?? 0} lines, ${m.tokens[category] ?? 0} tokens';
    return '| $label | ${columns.map(cell).join(' | ')} |';
  }

  String total(Metrics m) =>
      '**${m.totalLines} lines, ${m.totalTokens} tokens**';
  return [
    '| | Lean 4 (`Baseline.lean`) | ProofLang (`$proofLangFile`) |'
        '${automated == null ? '' : ' ProofLang, automated (`$automatedFile`) |'}',
    '|---|---|---|${automated == null ? '' : '---|'}',
    row('Definitions', 'definition'),
    row('Theorem statements', 'statement'),
    row('Proofs', 'proof'),
    row('Other (namespaces, module)', 'other'),
    '| **Total** | ${columns.map(total).join(' | ')} |',
    if (steps != null)
      '| Proof steps: strategy / `by:` | — | '
          '${steps.map((s) => '${s.strategies} / ${s.tactics}').join(' | ')} |',
    '',
  ].join('\n');
}

/// How the proofs of [text] (a ProofLang file) are given: `strategy` steps
/// and claims closed by default automation versus `by:` tactic blocks —
/// the share of the proof work the automation does. Counted over proof
/// declarations, excluding [excludeDeclarations].
({int strategies, int tactics}) proofSteps(
  String text, {
  Set<String> excludeDeclarations = const {},
}) {
  final file = SourceFile('Example.prooflang', text);
  final r = parse(file);
  var strategies = 0, tactics = 0;
  void step(ProofStep s) {
    switch (s) {
      case StrategyStep():
        strategies++;
      case TacticStep():
        tactics++;
      case StructuredProof(:final steps, :final conclusion):
        for (final h in steps) {
          // A claim (`have`, `obtain`) without a step is proved by
          // `strategy automatic`; `intro` and `use` prove nothing of their
          // own.
          final ProofStep? justification;
          switch (h) {
            case HaveStep(justification: final j) ||
                ObtainStep(justification: final j):
              justification = j;
            case IntroStep() || UseStep() || SupposeStep():
              continue;
          }
          if (justification case final s?) {
            step(s);
          } else {
            strategies++;
          }
        }
        if (conclusion case final c?) {
          step(c);
        } else {
          strategies++;
        }
      case CalcStep():
        strategies++;
      // Two branches, each a structured proof (the disjunction of `cases`
      // by `strategy automatic`).
      case CasesStep(:final left, :final right):
        strategies++;
        step(left);
        step(right);
      case SplitStep(:final left, :final right):
        step(left);
        step(right);
      // Two cases, each a structured proof (since 0.31.0).
      case InductionStep(:final zero, :final succ):
        step(zero);
        step(succ);
      case StrongInductionStep(:final body):
        step(body);
      case ShapeCasesStep(:final numerals, :final rest):
        numerals.forEach(step);
        step(rest);
      case StructuralInductionStep(:final cases):
        for (final c in cases) {
          step(c.body);
        }
    }
  }

  for (final d in r.module.declarations) {
    if (d is ProofDecl && !excludeDeclarations.contains(d.name.name)) {
      step(d.step);
    }
  }
  return (strategies: strategies, tactics: tactics);
}

/// Checks (or, with UPDATE_GOLDENS=1, rewrites) the table between the
/// `<!-- metrics:begin -->` / `<!-- metrics:end -->` markers of
/// [dir]/COMPARISON.md against the measured [table].
void expectMetricsTable(String dir, String table) {
  final doc = File('$dir/COMPARISON.md');
  final text = doc.readAsStringSync();
  const begin = '<!-- metrics:begin -->\n';
  const end = '<!-- metrics:end -->';
  final i = text.indexOf(begin), j = text.indexOf(end);
  expect(i, isNonNegative, reason: 'COMPARISON.md lacks the metrics markers');
  if (Platform.environment['UPDATE_GOLDENS'] == '1') {
    doc.writeAsStringSync(text.replaceRange(i + begin.length, j, table));
    return;
  }
  expect(text.substring(i + begin.length, j), table);
}
