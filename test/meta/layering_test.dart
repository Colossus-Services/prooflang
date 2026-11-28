// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:test/test.dart';

/// Which `lib/src/` layers each layer may import (`doc/architecture.md` §3).
/// Layers not listed yet (proof, lean, importer, …) must be added here when
/// they are created; an unknown layer fails the test.
///
/// The rules that matter most: `ir` knows nothing of the surface syntax or
/// of Lean, and `types` is independent of the elaborator it checks.
const Map<String, Set<String>> allowedImports = {
  'source': {},
  'diagnostics': {'source'},
  'ast': {'source'},
  'syntax': {'source', 'diagnostics', 'ast'},
  'ir': {'source'},
  'std': {'ir'},
  'types': {'ir'},
  'semantics': {'source', 'diagnostics', 'ast', 'syntax', 'ir', 'std', 'types'},
  // The proof engine and the Lean backend see only IR, never the AST or
  // the elaborator: Lean output is a function of the IR alone.
  'proof': {'source', 'diagnostics', 'ir'},
  'lean': {'source', 'diagnostics', 'ir', 'std', 'proof'},
  'cli': {
    'source',
    'diagnostics',
    'ast',
    'syntax',
    'ir',
    'semantics',
    'proof',
    'lean',
  },
};

/// Matches relative imports/exports that climb into a sibling layer:
/// `import '../ast/ast.dart';`.
final _crossLayer = RegExp(
  r'''^\s*(?:import|export)\s+['"]\.\./([a-z_]+)/''',
  multiLine: true,
);

void main() {
  final files =
      Directory('lib/src')
          .listSync(recursive: true)
          .whereType<File>()
          .where((f) => f.path.endsWith('.dart'))
          .toList()
        ..sort((a, b) => a.path.compareTo(b.path));

  for (final f in files) {
    final parts = p.split(p.relative(f.path, from: 'lib/src'));
    if (parts.length < 2) continue; // top-level files such as version.dart
    final layer = parts.first;
    test('${f.path} respects the layering', () {
      expect(
        allowedImports.keys,
        contains(layer),
        reason: 'unknown layer "$layer": add it to allowedImports',
      );
      final text = f.readAsStringSync();
      expect(
        text,
        isNot(contains('package:prooflang/')),
        reason: 'library code imports its own package relatively',
      );
      for (final m in _crossLayer.allMatches(text)) {
        final target = m.group(1)!;
        expect(
          allowedImports[layer],
          contains(target),
          reason: '$layer must not import $target',
        );
      }
    });
  }
}
