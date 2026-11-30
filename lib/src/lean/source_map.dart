// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../source/source_file.dart';

enum SourceMapKind {
  /// Lines generated for one declaration (statement, signature, proof
  /// scaffolding). Maps to the declaration's ProofLang span.
  declaration,

  /// Lines copied verbatim from a `by:` block. Maps line-for-line and
  /// column-for-column back into the ProofLang file, so an error inside an
  /// author's tactic is reported exactly where the author wrote it.
  tactic,

  /// Lines generated for one claim of a structured proof (`have`, `obtain`:
  /// its statement and its proof, since 0.37.0). Maps to the claim's span,
  /// so a claim Lean does not close is reported at the claim, not at its
  /// theorem.
  claim,
}

/// One mapped range of generated Lean lines (1-based, inclusive).
@immutable
final class SourceMapEntry {
  final int leanStartLine;
  final int leanEndLine;
  final SourceSpan span;
  final SourceMapKind kind;

  /// The Lean name of the declaration these lines belong to (for attributing
  /// errors to obligations), if any.
  final String? declaration;

  /// For [SourceMapKind.tactic]: the column (code points, 0-based) at which
  /// the copied text starts on each generated line.
  final int leanIndent;

  /// For [SourceMapKind.claim]: what the step is, as a failure names it
  /// (`claim b₁`, `obtain δ₃`; since 0.37.0).
  final String? label;

  const SourceMapEntry({
    required this.leanStartLine,
    required this.leanEndLine,
    required this.span,
    required this.kind,
    this.declaration,
    this.leanIndent = 0,
    this.label,
  });

  bool contains(int line) => line >= leanStartLine && line <= leanEndLine;

  int get size => leanEndLine - leanStartLine;

  Map<String, Object?> toJson() => {
    'lean': {'start': leanStartLine, 'end': leanEndLine},
    'kind': kind.name,
    'declaration': ?declaration,
    'label': ?label,
    'source': span.toJson(),
  };
}

/// The source map of one generated Lean file: the `*.prooflang.map.json`
/// sidecar of `doc/lean_backend.md` §4.
final class LeanSourceMap {
  final List<SourceMapEntry> entries;

  LeanSourceMap(List<SourceMapEntry> entries)
    : entries = List.unmodifiable(entries);

  /// The innermost entry containing Lean [line].
  SourceMapEntry? entryAt(int line) {
    SourceMapEntry? best;
    for (final e in entries) {
      if (e.contains(line) && (best == null || e.size < best.size)) best = e;
    }
    return best;
  }

  /// The innermost claim whose generated lines contain [line], or null
  /// (since 0.37.0): where a Lean error in a structured proof is.
  SourceMapEntry? claimAt(int line) {
    SourceMapEntry? best;
    for (final e in entries) {
      if (e.kind == SourceMapKind.claim &&
          e.contains(line) &&
          (best == null || e.size < best.size)) {
        best = e;
      }
    }
    return best;
  }

  /// The declaration (Lean name) whose generated lines contain [line].
  String? declarationAt(int line) {
    for (final e in entries) {
      if (e.kind == SourceMapKind.declaration && e.contains(line)) {
        return e.declaration;
      }
    }
    return null;
  }

  /// The ProofLang span for a Lean position (1-based line, 0-based
  /// code-point column, as Lean reports them), or null if unmapped.
  ///
  /// Inside a tactic block the result is the exact character; elsewhere it
  /// is the whole declaration's span.
  SourceSpan? map(int line, int column) {
    final e = entryAt(line);
    if (e == null) return null;
    if (e.kind != SourceMapKind.tactic) return e.span;
    final file = e.span.file;
    final firstSourceLine = file.lineOf(e.span.start);
    final sourceLine = firstSourceLine + (line - e.leanStartLine);
    if (sourceLine > file.lineCount) return e.span;
    // Copied text was dedented to the block's first-line column; undo that.
    final baseColumn = file.locationOf(e.span.start).column - 1;
    final sourceColumn = baseColumn + (column - e.leanIndent);
    final offset = file.offsetOf(
      sourceLine,
      sourceColumn < 0 ? 0 : sourceColumn,
    );
    final lineEnd =
        file.lineStartOffset(sourceLine) + file.lineText(sourceLine).length;
    final start = offset > lineEnd ? lineEnd : offset;
    // Point at the rest of the token: up to the next space or line end.
    var end = start;
    while (end < lineEnd && file.text.codeUnitAt(end) != 0x20) {
      end++;
    }
    return file.span(start, end == start && end < lineEnd ? end + 1 : end);
  }

  List<Object?> toJson() => [for (final e in entries) e.toJson()];
}
