// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/process/compiled_scripts.dart';
import 'package:test/test.dart';

/// The folder that keeps ProofLang's Lean programs compiled (since 0.161.0):
/// which one is found, and what is left when two processes keep the same. Lean
/// itself is not run (`test/lean/lean_script_test.dart` does).
void main() {
  late Directory folder;
  late String script;
  late CompiledScripts scripts;

  setUp(() {
    folder = Directory.systemTemp.createTempSync('compiled_scripts_test_');
    script = p.join(folder.path, 'Tool.lean');
    File(script).writeAsStringSync('import Lean');
    scripts = CompiledScripts(p.join(folder.path, 'cache', 'scripts'));
  });
  tearDown(() => folder.deleteSync(recursive: true));

  /// A workspace whose `lean-toolchain` says [version], or has none.
  String workspace(String name, String? version) {
    final path = p.join(folder.path, name);
    Directory(path).createSync();
    if (version != null) {
      File(p.join(path, 'lean-toolchain')).writeAsStringSync(version);
    }
    return path;
  }

  /// A folder where [script] was compiled to [content].
  String compiledTo(String content) {
    final built = folder.createTempSync('built_').path;
    File(CompiledScripts.oleanIn(built, script)).writeAsStringSync(content);
    return built;
  }

  String contentIn(String found) =>
      File(CompiledScripts.oleanIn(found, script)).readAsStringSync();

  test('a program is found by its text and its version of Lean', () {
    final one = workspace('one', 'lean4:v1\n');
    final two = workspace('two', 'lean4:v2\n');
    expect(scripts.find(script, one), isNull);
    scripts.keep(script, one, compiledTo('by v1'));
    expect(contentIn(scripts.find(script, one)!), 'by v1');
    expect(scripts.find(script, workspace('same', 'lean4:v1')), isNotNull);
    expect(scripts.find(script, two), isNull);

    File(script).writeAsStringSync('import Lean\n-- changed');
    expect(scripts.find(script, one), isNull);
  });

  test('none is kept where nothing says which Lean runs', () {
    final unpinned = workspace('unpinned', null);
    scripts.keep(script, unpinned, compiledTo('by any'));
    expect(scripts.find(script, unpinned), isNull);
    expect(Directory(scripts.root).existsSync(), isFalse);
  });

  test('the first of two kept at once stays, and nothing else is left', () {
    final one = workspace('one', 'lean4:v1');
    scripts.keep(script, one, compiledTo('first'));
    scripts.keep(script, one, compiledTo('second'));
    expect(contentIn(scripts.find(script, one)!), 'first');
    expect(Directory(scripts.root).listSync(), hasLength(1));
  });
}
