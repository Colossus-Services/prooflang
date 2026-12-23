// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';

import 'package:meta/meta.dart';

import 'lean_names.dart';

/// One message from `lean --json` (one JSON object per output line).
///
/// Shape observed with Lean 4.36.0:
/// `{"severity":"error","pos":{"line":9,"column":29},"endPos":{…},
///   "data":"unsolved goals\n⊢ False","kind":"Tactic.unsolvedGoals",…}`.
/// `pos.line` is 1-based, `pos.column` 0-based in code points. `endPos` may
/// be null.
@immutable
final class LeanMessage {
  final String severity;
  final int line;
  final int column;
  final String text;

  /// Lean's message kind, e.g. `hasSorry`, `Tactic.unsolvedGoals`; more
  /// reliable than matching message text.
  final String kind;

  const LeanMessage({
    required this.severity,
    required this.line,
    required this.column,
    required this.text,
    this.kind = '',
  });

  bool get isError => severity == 'error';

  bool get isWarning => severity == 'warning';

  bool get isInfo => severity == 'information';

  /// Parses one output line; null if it is not a Lean JSON message (Lean can
  /// also print plain text, e.g. on a crash).
  static LeanMessage? tryParse(String line) {
    final trimmed = line.trim();
    if (!trimmed.startsWith('{')) return null;
    try {
      final j = jsonDecode(trimmed);
      if (j is! Map) return null;
      final pos = j['pos'];
      return LeanMessage(
        severity: (j['severity'] as String?) ?? 'error',
        line: pos is Map ? (pos['line'] as int? ?? 1) : 1,
        column: pos is Map ? (pos['column'] as int? ?? 0) : 0,
        text: (j['data'] as String?) ?? '',
        kind: (j['kind'] as String?) ?? '',
      );
    } on FormatException {
      return null;
    }
  }

  Map<String, Object> toJson() => {
    'severity': severity,
    'line': line,
    'column': column,
    'text': text,
    'kind': kind,
  };

  static LeanMessage fromJson(Map<String, Object?> j) => LeanMessage(
    severity: j['severity'] as String,
    line: j['line'] as int,
    column: j['column'] as int,
    text: j['text'] as String,
    kind: (j['kind'] as String?) ?? '',
  );
}

/// Parses `#print axioms` output:
/// - `'A.b' depends on axioms: [propext, Classical.choice, Quot.sound]`
/// - `'A.b' does not depend on any axioms`
///
/// Returns the declaration name and its axioms, or null for other messages:
/// each name as [LeanNames] writes it (since 0.134.0). Unquoted, as Lean
/// prints it, a theorem named by a reserved word (`infix`, `at`) was taken
/// for one the audit had not reported on.
(String, List<String>)? parseAxiomReport(String text) {
  final depends = RegExp(
    r"^'(.+)' depends on axioms: \[(.*)\]\s*$",
    dotAll: true,
  ).firstMatch(text.trim());
  if (depends != null) {
    final list = depends.group(2)!.trim();
    return (
      LeanNames.fromLeanMessage(depends.group(1)!),
      [
        if (list.isNotEmpty)
          for (final axiom in list.split(','))
            LeanNames.fromLeanMessage(axiom.trim()),
      ],
    );
  }
  final none = RegExp(r"^'(.+)' does not depend on any axioms\s*$")
      .firstMatch(text.trim());
  if (none != null) {
    return (LeanNames.fromLeanMessage(none.group(1)!), <String>[]);
  }
  return null;
}
