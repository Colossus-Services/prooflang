// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';

import '../source/source_file.dart';
import 'diagnostic.dart';

/// Renders diagnostics for humans, in the style:
///
/// ```
/// error[PL1103]: expected ':' after the theorem name
///   --> Main.prooflang:3:14
///    |
///  3 | theorem foo  a + b = b + a
///    |              ^
///    = hint: write `theorem foo: …`
///    = phase: parse
/// ```
///
/// The caret line is measured in code points, matching the reported column.
/// Only the first line of a multi-line span is underlined: the start is what
/// a reader needs to find, and printing whole blocks drowns the message.
final class TextDiagnosticRenderer {
  const TextDiagnosticRenderer();

  String render(Diagnostic d) {
    final out = StringBuffer();
    final start = d.span.startLocation;
    out.writeln('${d.severity.name}[${d.code.id}]: ${d.message}');
    final lineNo = '${start.line}';
    final pad = ' ' * lineNo.length;
    out.writeln('$pad--> ${d.span.file.uri}:$start');
    out.writeln('$pad |');
    final lineText = d.span.file.lineText(start.line);
    out.writeln(lineText.isEmpty ? '$lineNo |' : '$lineNo | $lineText');

    final lineStart = d.span.file.lineStartOffset(start.line);
    final lineEnd = lineStart + lineText.length;
    final underlineEnd = d.span.end < lineEnd ? d.span.end : lineEnd;
    final width = codePointCount(
      d.span.file.text,
      d.span.start,
      underlineEnd < d.span.start ? d.span.start : underlineEnd,
    );
    out.writeln(
      '$pad | ${' ' * (start.column - 1)}${'^' * (width < 1 ? 1 : width)}',
    );
    for (final hint in d.hints) {
      out.writeln('$pad = hint: $hint');
    }
    for (final r in d.related) {
      out.writeln('$pad = note: ${r.message} (${r.span})');
    }
    out.writeln('$pad = phase: ${d.phase.name}');
    return out.toString();
  }

  String renderAll(Iterable<Diagnostic> diagnostics) =>
      diagnostics.map(render).join('\n');
}

/// Renders diagnostics as a stable JSON document for tools and AI agents.
/// The top-level `version` is bumped on any incompatible shape change.
final class JsonDiagnosticRenderer {
  static const formatVersion = 1;

  const JsonDiagnosticRenderer();

  Map<String, Object?> toJson(Iterable<Diagnostic> diagnostics) => {
    'version': formatVersion,
    'diagnostics': [for (final d in diagnostics) d.toJson()],
  };

  String renderAll(Iterable<Diagnostic> diagnostics) =>
      const JsonEncoder.withIndent('  ').convert(toJson(diagnostics));
}
