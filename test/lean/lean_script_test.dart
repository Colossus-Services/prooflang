// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/lean/toolchain.dart';
import 'package:prooflang/src/process/compiled_scripts.dart';
import 'package:prooflang/src/process/lean_script.dart';
import 'package:test/test.dart';

/// `runLeanScript`: one of ProofLang's Lean programs on compiled modules, in
/// one environment where they can share it, else through the program's `main`.
/// Needs Lean only, no Mathlib.
void main() {
  late Directory folder;
  late File output;

  setUp(() {
    folder = Directory.systemTemp.createTempSync('lean_script_test_');
    output = File(p.join(folder.path, 'out.txt'));
    // Lean runs in [folder]: this file picks its version, as CI installs no
    // default one.
    File(p.join(folder.path, 'lean-toolchain'))
        .writeAsStringSync('${LeanToolchain.lean}\n');
    // Writes how it was started, and whether it finds the constant it is given.
    File(p.join(folder.path, 'Script.lean')).writeAsStringSync('''
import Lean
open Lean
def Script.write (env : Environment) (how : String) (out : System.FilePath)
    (names : List String) : IO Unit := do
  let found := names.map fun n => s!"{n}:{env.contains n.toName}"
  IO.FS.writeFile out s!"{how} {found}"
unsafe def main (args : List String) : IO Unit := do
  let out :: module :: names := args | throw (IO.userError "usage")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := module.toName }] {}
  Script.write env "main" out names
''');
  });
  tearDown(() => folder.deleteSync(recursive: true));

  /// Compiles module [name] with [text] into [folder], and runs the script on
  /// it, asking for [names].
  Future<ProcessResult> runOn(
    String name,
    String text,
    List<String> names, {
    CompiledScripts? scripts,
  }) {
    File(p.join(folder.path, '$name.lean')).writeAsStringSync(text);
    final compiled = Process.runSync('lean', [
      '-o',
      '$name.olean',
      '$name.lean',
    ], workingDirectory: folder.path);
    expect(compiled.exitCode, 0, reason: '${compiled.stdout}');
    return runLeanScript(
      script: p.join(folder.path, 'Script.lean'),
      modules: [name],
      calls: [
        'Script.write (← Lean.getEnv) "call" '
            '${jsonEncode(output.path)} ${leanStrings(names)}',
      ],
      mainArguments: [output.path, name, ...names],
      leanPath: folder.path,
      workingDirectory: folder.path,
      compiled: scripts,
    );
  }

  group('a script kept compiled (0.161.0)', () {
    late CompiledScripts scripts;
    late String script;

    setUp(() {
      scripts = CompiledScripts(p.join(folder.path, 'kept', 'scripts'));
      script = p.join(folder.path, 'Script.lean');
    });

    List<String> kept() => [
      for (final d in Directory(scripts.root).listSync()) p.basename(d.path),
    ];

    test('is compiled once, and compiled again when it changes', () async {
      final first = await runOn('A', 'def a := 1', ['a'], scripts: scripts);
      expect(first.exitCode, 0, reason: '${first.stdout}${first.stderr}');
      expect(output.readAsStringSync(), 'call [a:true]');
      expect(kept(), hasLength(1));
      final olean = File(
        CompiledScripts.oleanIn(scripts.find(script, folder.path)!, script),
      );
      final written = olean.lastModifiedSync();

      await runOn('B', 'def b := 1', ['a', 'b'], scripts: scripts);
      expect(output.readAsStringSync(), 'call [a:false, b:true]');
      expect(olean.lastModifiedSync(), written);
      expect(kept(), hasLength(1));

      final text = File(script).readAsStringSync();
      File(script).writeAsStringSync(text.replaceAll('{how}', 'new {how}'));
      await runOn('B', 'def b := 1', ['b'], scripts: scripts);
      expect(output.readAsStringSync(), 'new call [b:true]');
      expect(kept(), hasLength(2));
    });

    test('is compiled anew where Lean cannot read the one kept', () async {
      await runOn('A', 'def a := 1', ['a'], scripts: scripts);
      final found = scripts.find(script, folder.path)!;
      File(CompiledScripts.oleanIn(found, script)).writeAsStringSync('no');
      output.deleteSync();
      final r = await runOn('A', 'def a := 1', ['a'], scripts: scripts);
      expect(r.exitCode, 0, reason: '${r.stdout}${r.stderr}');
      expect(output.readAsStringSync(), 'call [a:true]');
    });

    test('is used in a folder that cannot be written', () async {
      // A file is where the folder would be.
      File(p.join(folder.path, 'kept')).writeAsStringSync('');
      final r = await runOn('A', 'def a := 1', ['a'], scripts: scripts);
      expect(r.exitCode, 0, reason: '${r.stdout}${r.stderr}');
      expect(output.readAsStringSync(), 'call [a:true]');
    });
  });

  test('the call reads the module from its own environment', () async {
    final r = await runOn('Plain', 'def plainOne := 1', ['plainOne', 'nope']);
    expect(r.exitCode, 0, reason: '${r.stdout}${r.stderr}');
    expect(output.readAsStringSync(), 'call [plainOne:true, nope:false]');
  });

  test('a module with a name of Lean\'s own is read by the main', () async {
    final r = await runOn(
      'Clash',
      'def Lean.Json.compress := 1\ndef clashOne := 1',
      ['clashOne'],
    );
    expect(r.exitCode, 0, reason: '${r.stdout}${r.stderr}');
    expect(output.readAsStringSync(), 'main [clashOne:true]');
  });

  test('a failure is returned, not tried again', () async {
    final r = await runLeanScript(
      script: p.join(folder.path, 'Script.lean'),
      modules: ['NoSuchModule'],
      calls: [
        'Script.write (← Lean.getEnv) "call" ${jsonEncode(output.path)} []',
      ],
      mainArguments: [output.path, 'Init'],
      leanPath: folder.path,
      workingDirectory: folder.path,
    );
    expect(r.exitCode, isNot(0));
    expect('${r.stdout}${r.stderr}', contains('NoSuchModule'));
    expect(output.existsSync(), isFalse);
  });
}
