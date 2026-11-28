// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

/// A ProofLang source text together with the index needed to turn offsets into
/// line/column positions.
///
/// Offsets are UTF-16 code-unit indexes into [text] (Dart's native string
/// indexing). Columns reported to humans count Unicode code points instead, so
/// that `ℝ` and `𝔽` (a surrogate pair) each occupy one column — see
/// [locationOf].
@immutable
final class SourceFile {
  /// Where the text came from: a path relative to the project, or a synthetic
  /// name such as `<memory>`. Used only for display and source maps.
  final String uri;

  final String text;

  /// Offset of the first code unit of each line, in order. Line `i` (0-based)
  /// spans `[_lineStarts[i], _lineStarts[i + 1])`. Built once in the
  /// constructor because every diagnostic and every span lookup needs it.
  final List<int> _lineStarts;

  SourceFile(this.uri, this.text) : _lineStarts = _computeLineStarts(text);

  static List<int> _computeLineStarts(String text) {
    final starts = <int>[0];
    for (var i = 0; i < text.length; i++) {
      final c = text.codeUnitAt(i);
      if (c == 0x0A) {
        starts.add(i + 1);
      } else if (c == 0x0D) {
        // `\r\n` counts as one line break; a lone `\r` also ends a line.
        if (i + 1 < text.length && text.codeUnitAt(i + 1) == 0x0A) i++;
        starts.add(i + 1);
      }
    }
    return List.unmodifiable(starts);
  }

  int get lineCount => _lineStarts.length;

  /// The 1-based line containing [offset].
  int lineOf(int offset) {
    RangeError.checkValueInInterval(offset, 0, text.length, 'offset');
    // Binary search for the last line start <= offset.
    var lo = 0, hi = _lineStarts.length - 1;
    while (lo < hi) {
      final mid = (lo + hi + 1) >> 1;
      if (_lineStarts[mid] <= offset) {
        lo = mid;
      } else {
        hi = mid - 1;
      }
    }
    return lo + 1;
  }

  /// Offset of the first code unit of 1-based [line].
  int lineStartOffset(int line) => _lineStarts[line - 1];

  /// The text of 1-based [line], without its line terminator.
  String lineText(int line) {
    final start = _lineStarts[line - 1];
    var end = line < _lineStarts.length ? _lineStarts[line] : text.length;
    while (end > start &&
        (text.codeUnitAt(end - 1) == 0x0A ||
            text.codeUnitAt(end - 1) == 0x0D)) {
      end--;
    }
    return text.substring(start, end);
  }

  /// Line and code-point column (both 1-based) of [offset].
  SourceLocation locationOf(int offset) {
    final line = lineOf(offset);
    final start = _lineStarts[line - 1];
    return SourceLocation(
      offset: offset,
      line: line,
      column: codePointCount(text, start, offset) + 1,
    );
  }

  /// The offset of 0-based code-point [column] on 1-based [line] — the
  /// inverse of [locationOf]; clamped to the end of the line. Used to map
  /// Lean positions (which count code points) back into ProofLang text.
  int offsetOf(int line, int column) {
    final start = _lineStarts[line - 1];
    final end = start + lineText(line).length;
    var offset = start;
    for (var c = 0; c < column && offset < end; c++) {
      final unit = text.codeUnitAt(offset);
      offset += (unit >= 0xD800 && unit <= 0xDBFF && offset + 1 < end) ? 2 : 1;
    }
    return offset;
  }

  SourceSpan span(int start, int end) => SourceSpan(this, start, end);

  @override
  String toString() => 'SourceFile($uri)';
}

/// Number of Unicode code points in `text[start, end)`. A surrogate pair counts
/// once; an unpaired surrogate counts once too, rather than being dropped.
int codePointCount(String text, int start, int end) {
  var count = 0;
  for (var i = start; i < end; i++) {
    final c = text.codeUnitAt(i);
    if (c >= 0xD800 && c <= 0xDBFF && i + 1 < end) {
      final next = text.codeUnitAt(i + 1);
      if (next >= 0xDC00 && next <= 0xDFFF) i++;
    }
    count++;
  }
  return count;
}

/// A resolved position: offset plus 1-based line and code-point column.
@immutable
final class SourceLocation {
  final int offset;
  final int line;
  final int column;

  const SourceLocation({
    required this.offset,
    required this.line,
    required this.column,
  });

  Map<String, Object> toJson() => {
    'offset': offset,
    'line': line,
    'column': column,
  };

  @override
  bool operator ==(Object other) =>
      other is SourceLocation &&
      other.offset == offset &&
      other.line == line &&
      other.column == column;

  @override
  int get hashCode => Object.hash(offset, line, column);

  @override
  String toString() => '$line:$column';
}

/// A half-open range `[start, end)` of code-unit offsets in a [SourceFile].
///
/// Spans are deliberately excluded from AST equality (see `AstNode`), so two
/// parses of differently formatted text can compare equal.
@immutable
final class SourceSpan {
  final SourceFile file;
  final int start;
  final int end;

  SourceSpan(this.file, this.start, this.end) {
    if (start < 0 || end < start || end > file.text.length) {
      throw RangeError('Invalid span [$start, $end) for ${file.uri}');
    }
  }

  int get length => end - start;

  String get text => file.text.substring(start, end);

  SourceLocation get startLocation => file.locationOf(start);

  SourceLocation get endLocation => file.locationOf(end);

  /// The smallest span covering both this span and [other] (same file).
  SourceSpan union(SourceSpan other) {
    assert(identical(file, other.file), 'spans from different files');
    return SourceSpan(
      file,
      start < other.start ? start : other.start,
      end > other.end ? end : other.end,
    );
  }

  Map<String, Object> toJson() => {
    'file': file.uri,
    'start': startLocation.toJson(),
    'end': endLocation.toJson(),
  };

  @override
  bool operator ==(Object other) =>
      other is SourceSpan &&
      identical(other.file, file) &&
      other.start == start &&
      other.end == end;

  @override
  int get hashCode => Object.hash(identityHashCode(file), start, end);

  @override
  String toString() => '${file.uri}:$startLocation';
}
