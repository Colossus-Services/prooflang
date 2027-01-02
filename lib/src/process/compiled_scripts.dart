// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:path/path.dart' as p;

/// ProofLang's Lean programs, compiled, kept in a folder between runs (since
/// 0.161.0): Lean takes longer to compile the exporter than to export a small
/// module with it.
///
/// Each is in a folder named by the program's text and the version of Lean that
/// compiled it ([keyOf]): a change of either is another folder, and what is in
/// one never changes. Several processes may use and fill it at once.
///
/// It only saves time. Where the folder cannot be written, a program is compiled
/// as it is without one.
final class CompiledScripts {
  /// The folder, created when something is first kept in it.
  final String root;

  const CompiledScripts(this.root);

  /// The name of the folder for [script] as the Lean of [workingDirectory]
  /// compiles it, or null where no `lean-toolchain` file there says which that
  /// is: elan's default may change.
  static String? keyOf(String script, String workingDirectory) {
    final toolchain = File(p.join(workingDirectory, 'lean-toolchain'));
    if (!toolchain.existsSync()) return null;
    final text = [
      toolchain.readAsStringSync().trim(),
      File(script).readAsStringSync(),
    ].join('\n');
    final digest = sha256.convert(utf8.encode(text)).toString();
    return '${p.basenameWithoutExtension(script)}-${digest.substring(0, 24)}';
  }

  /// The folder with [script] compiled, or null where none is kept.
  String? find(String script, String workingDirectory) {
    final key = keyOf(script, workingDirectory);
    if (key == null) return null;
    final folder = p.join(root, key);
    return File(oleanIn(folder, script)).existsSync() ? folder : null;
  }

  /// Keeps the compiled file of [script] that is in [folder].
  ///
  /// It is copied under another name and then renamed, so that no process finds
  /// one half written. Where another has kept the same meanwhile, that stays.
  void keep(String script, String workingDirectory, String folder) {
    final key = keyOf(script, workingDirectory);
    if (key == null) return;
    Directory? partial;
    try {
      final parent = Directory(root)..createSync(recursive: true);
      partial = parent.createTempSync('.partial-');
      File(oleanIn(folder, script)).copySync(oleanIn(partial.path, script));
      partial.renameSync(p.join(root, key));
      partial = null;
    } on FileSystemException {
      // No room, no permission, or kept by another process.
    } finally {
      try {
        partial?.deleteSync(recursive: true);
      } on FileSystemException {
        // As above.
      }
    }
  }

  /// The compiled file of [script] in [folder].
  static String oleanIn(String folder, String script) =>
      p.join(folder, '${p.basenameWithoutExtension(script)}.olean');
}
