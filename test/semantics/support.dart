// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/diagnostics/diagnostic.dart';
import 'package:prooflang/src/diagnostics/diagnostic_renderer.dart';
import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/semantics/compilation.dart';
import 'package:prooflang/src/semantics/project.dart';
import 'package:test/test.dart';

/// Compiles in-memory sources. With [project] the files form a project
/// (paths name modules); otherwise they are loose files.
Compilation compileSources(
  Map<String, String> files, {
  bool project = false,
  List<String>? entries,
}) => Compilation.run(
  MemorySourceProvider(files),
  root: 'proj',
  config: project ? const ProjectConfig(name: 'test') : null,
  entryPaths: entries ?? files.keys.toList(),
);

/// Compiles one loose module named `M`.
Compilation compileOne(String source) =>
    compileSources({'proj/M.prooflang': 'module M\n$source'});

/// Diagnostic codes other than informational ones, in report order.
List<String> errorCodes(Compilation c) => [
  for (final d in c.diagnostics)
    if (d.severity != Severity.info) d.code.id,
];

/// Asserts the compilation has no errors or warnings.
void expectClean(Compilation c) {
  final problems = c.diagnostics
      .where((d) => d.severity != Severity.info)
      .toList();
  expect(
    problems,
    isEmpty,
    reason: const TextDiagnosticRenderer().renderAll(problems),
  );
}

IrModule moduleNamed(Compilation c, String name) =>
    c.elaboration.modules.singleWhere((m) => m.name == name);

IrDecl declNamed(Compilation c, String module, String name) =>
    moduleNamed(c, module).decls.singleWhere((d) => d.ref.name == name);

/// The semantic hash of declaration [name] in loose module `M`.
String hashOf(String source, String name) {
  final c = compileOne(source);
  expectClean(c);
  final m = moduleNamed(c, 'M');
  return m.hashes[ConstRef('M', name)]!;
}
