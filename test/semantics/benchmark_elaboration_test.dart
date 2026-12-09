// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/diagnostics/diagnostic.dart';
import 'package:prooflang/src/diagnostics/diagnostic_renderer.dart';
import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/ir/ir_printer.dart';
import 'package:prooflang/src/semantics/compilation.dart';
import 'package:prooflang/src/types/ir_validator.dart';
import 'package:test/test.dart';

/// Elaborates the benchmark and the example project (Phase 2 acceptance,
/// `doc/testing.md` §4):
/// - no errors or warnings;
/// - the independent [IrValidator] finds no invariant violation;
/// - every theorem and instance law has an obligation;
/// - a readable rendering of every declaration and obligation matches
///   `test/golden/semantics/<name>.txt` (regenerate with UPDATE_GOLDENS=1
///   and review the diff — this is where a wrongly elaborated statement
///   would show up, risk R1).
void main() {
  final update = Platform.environment['UPDATE_GOLDENS'] == '1';

  Compilation compileDir(String dir) {
    final files =
        Directory(dir)
            .listSync(recursive: true)
            .whereType<File>()
            .where((f) => f.path.endsWith('.prooflang'))
            .map((f) => p.normalize(f.path))
            .toList()
          ..sort();
    final (:root, :config) = findProject(dir);
    return Compilation.run(
      const FileSourceProvider(),
      root: root,
      config: config,
      entryPaths: files,
    );
  }

  for (final (dir, golden) in [
    ('example/benchmark', 'benchmark'),
    ('example/prooflang_project', 'prooflang_project'),
  ]) {
    group(dir, () {
      late Compilation c;
      setUpAll(() => c = compileDir(dir));

      test('elaborates without errors or warnings', () {
        final problems = c.diagnostics
            .where((d) => d.severity != Severity.info)
            .toList();
        expect(
          problems,
          isEmpty,
          reason: const TextDiagnosticRenderer().renderAll(problems),
        );
        expect(c.elaboration.skipped, isEmpty);
      });

      test('IR invariants hold', () {
        final env = c.environment;
        final validator = IrValidator(
          typeOf: (ref) => env[ref]?.type,
          structureOf: env.structure,
          unfoldingOf: env.unfolding,
          definitionUnfoldingOf: env.definitionUnfolding,
          projectionOf: env.projection,
          leanNameOf: env.leanName,
        );
        for (final m in c.elaboration.modules) {
          expect(validator.validateModule(m), isEmpty, reason: m.name);
        }
      });

      test('every theorem and instance law has an obligation', () {
        for (final m in c.elaboration.modules) {
          final theorems = m.decls.whereType<IrTheorem>().length;
          final laws = m.obligations
              .where((o) => o.origin is InstanceLawOrigin)
              .length;
          expect(m.obligations.length, theorems + laws, reason: m.name);
          for (final o in m.obligations) {
            expect(o.id, startsWith('pl2:'));
          }
        }
      });

      test('golden rendering', () {
        final text = _render(c);
        final file = File('test/golden/semantics/$golden.txt');
        if (update || !file.existsSync()) {
          file
            ..createSync(recursive: true)
            ..writeAsStringSync(text);
          if (!update) fail('created ${file.path}; review it');
          return;
        }
        expect(text, file.readAsStringSync());
      });
    });
  }
}

/// One block per module: each declaration's signature, then each obligation
/// as a sequent with its status. Hashes are included so any change to
/// identity shows up in review.
String _render(Compilation c) {
  final printer = IrPrinter(implicitArity: c.environment.implicitArity);
  final out = StringBuffer();
  for (final m in c.elaboration.modules) {
    out.writeln('== module ${m.name}');
    for (final d in m.decls) {
      final hash = m.hashes[d.ref]!.substring(0, 16);
      switch (d) {
        case IrDefinition(:final params, :final type, :final value):
          final (ctx, names) = printer.context(params);
          out.writeln(
            'definition ${d.ref.name}($ctx) : ${printer.term(type, names)}'
            ' := ${printer.term(value, names)}'
            '${d.recursive ? '  [recursive]' : ''}  {$hash}',
          );
        case IrTheorem(:final context, :final statement):
          out.writeln(
            'theorem ${d.ref.name}: ${printer.sequent(context, statement)}'
            '  {$hash}',
          );
        case IrAxiom(:final context, :final statement):
          out.writeln(
            'axiom ${d.ref.name}: ${printer.sequent(context, statement)}'
            '  {$hash}',
          );
        case IrLaw(:final params, :final statement):
          out.writeln(
            'law ${d.ref.name}: ${printer.sequent(params, statement)}'
            '  {$hash}',
          );
        case IrExtern(:final params, :final type, :final leanName):
          final (ctx, names) = printer.context(params);
          out.writeln(
            'extern ${d.ref.name}($ctx) : ${printer.term(type, names)}'
            ' = $leanName  {$hash}',
          );
        case IrCoercion(:final function):
          out.writeln('coercion ${function.name}  {$hash}');
        case IrInductive(:final params, :final constructors):
          final (ctx, _) = printer.context(params);
          out.writeln(
            'inductive ${d.ref.name}($ctx): '
            '${constructors.map((c) => c.name).join(' | ')}  {$hash}',
          );
        case IrStructure(:final params, :final fields, :final sort):
          final (ctx, names) = printer.context(params);
          out.writeln(
            'structure ${d.ref.name}($ctx) : ${printer.term(sort)}  {$hash}',
          );
          final scope = [...names];
          for (final f in fields) {
            out.writeln(
              '  ${f.kind.name} ${f.name}: ${printer.term(f.type, scope)}',
            );
            scope.add(f.name);
          }
        case IrInstance(:final target, :final fieldValues):
          out.writeln(
            'instance ${d.ref.name} : ${printer.term(target)}  {$hash}',
          );
          for (final (name, v) in fieldValues) {
            out.writeln('  $name := ${printer.term(v)}');
          }
      }
    }
    for (final o in m.obligations) {
      final origin = switch (o.origin) {
        TheoremOrigin(:final theorem) => theorem.name,
        InstanceLawOrigin(:final instance, :final law) =>
          '${instance.name}.$law',
      };
      final proof = switch (o.proof) {
        null => 'open',
        IrStrategyProof(:final name) => 'strategy $name',
        IrTacticProof() => 'by',
        IrStructuredProof() => 'structured',
        IrCalcProof() => 'calc',
        IrCasesProof() => 'cases',
        IrSplitProof() => 'split',
        IrInductionProof() => 'induction',
        IrStrongInductionProof() => 'strong induction',
        IrShapeCasesProof() => 'cases on a number',
        IrStructuralInductionProof() => 'structural induction',
        IrMutualInductionProof() => 'mutual induction',
      };
      out.writeln(
        '  obligation $origin [$proof]: ${printer.sequent(o.context, o.goal)}',
      );
    }
  }
  return out.toString();
}
