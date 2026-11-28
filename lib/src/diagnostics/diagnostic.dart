// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../source/source_file.dart';
import 'diagnostic_codes.dart';

/// The compiler stage that produced a diagnostic. The CLI and the JSON output
/// report it so that a user (or an AI agent) can tell "the text is not
/// ProofLang" apart from "Lean rejected the proof" (brief §13).
enum CompilerPhase {
  parse,
  semantic,
  type,
  proofGeneration,
  leanCompile,
  kernel,
}

enum Severity { error, warning, info }

/// A secondary location attached to a diagnostic, e.g. the earlier declaration
/// in a "duplicate declaration" error.
@immutable
final class RelatedInformation {
  final SourceSpan span;
  final String message;

  const RelatedInformation(this.span, this.message);
}

/// One compiler message, positioned in the ProofLang source.
@immutable
final class Diagnostic {
  final DiagnosticCode code;
  final Severity severity;
  final SourceSpan span;
  final String message;

  /// Actionable suggestions, rendered as `= hint: …`.
  final List<String> hints;
  final List<RelatedInformation> related;

  Diagnostic(
    this.code,
    this.span,
    this.message, {
    Severity? severity,
    List<String> hints = const [],
    List<RelatedInformation> related = const [],
  }) : severity = severity ?? code.defaultSeverity,
       hints = List.unmodifiable(hints),
       related = List.unmodifiable(related);

  CompilerPhase get phase => code.phase;

  bool get isError => severity == Severity.error;

  Map<String, Object?> toJson() => {
    'code': code.id,
    'severity': severity.name,
    'phase': phase.name,
    'message': message,
    'file': span.file.uri,
    'start': span.startLocation.toJson(),
    'end': span.endLocation.toJson(),
    if (hints.isNotEmpty) 'hints': hints,
    if (related.isNotEmpty)
      'related': [
        for (final r in related) {'message': r.message, ...r.span.toJson()},
      ],
  };

  @override
  String toString() =>
      '${severity.name}[${code.id}] ${span.file.uri}:${span.startLocation}: $message';
}

/// Collects diagnostics in the order they are reported.
final class DiagnosticSink {
  final List<Diagnostic> _diagnostics = [];

  void add(Diagnostic diagnostic) => _diagnostics.add(diagnostic);

  void report(
    DiagnosticCode code,
    SourceSpan span,
    String message, {
    List<String> hints = const [],
  }) => add(Diagnostic(code, span, message, hints: hints));

  bool get hasErrors => _diagnostics.any((d) => d.isError);

  List<Diagnostic> toList() => List.unmodifiable(_diagnostics);
}
