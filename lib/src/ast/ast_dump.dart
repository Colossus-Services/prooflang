// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'ast.dart';

/// A stable, indented text dump of an AST, used by golden tests and by
/// `prooflang inspect --format ast`.
///
/// It is generated from [AstNode.fields] — the same data that drives AST
/// equality — so a dump difference always means an AST difference. Each node
/// line ends with its span (`@line:col-line:col`) when [includeSpans] is set,
/// which lets goldens pin source mapping as well as shape.
///
/// Nodes whose fields are all scalars print on one line:
/// `NameExpr(name: "a") @3:5-3:6`.
String dumpAst(AstNode node, {bool includeSpans = true}) {
  final out = StringBuffer();
  _DumpWriter(out, includeSpans).node(node, '');
  return out.toString();
}

final class _DumpWriter {
  final StringBuffer out;
  final bool includeSpans;

  _DumpWriter(this.out, this.includeSpans);

  String _span(AstNode n) {
    if (!includeSpans) return '';
    final s = n.span.startLocation;
    final e = n.span.endLocation;
    return ' @$s-$e';
  }

  static bool _isScalar(Object? v) => v is! AstNode && v is! List;

  static String _scalar(Object? v) => switch (v) {
    null => 'null',
    String() =>
      '"${v.replaceAll('\\', r'\\').replaceAll('"', r'\"').replaceAll('\n', r'\n')}"',
    Enum() => v.name,
    _ => '$v',
  };

  /// Writes [n] starting on the current line (the caller wrote any prefix);
  /// nested lines are indented by [indent] plus two spaces.
  void node(AstNode n, String indent) {
    final type = n.runtimeType.toString();
    final fields = n.fields;
    if (fields.values.every(_isScalar)) {
      final inner = fields.entries
          .map((e) => '${e.key}: ${_scalar(e.value)}')
          .join(', ');
      out.writeln('$type($inner)${_span(n)}');
      return;
    }
    out.writeln('$type${_span(n)}');
    final childIndent = '$indent  ';
    for (final MapEntry(:key, :value) in fields.entries) {
      out.write('$childIndent$key:');
      // A non-empty list starts on the next line; everything else follows
      // the key after one space (so no line has trailing whitespace).
      if (value is! List || value.isEmpty) out.write(' ');
      _value(value, childIndent);
    }
  }

  void _value(Object? v, String indent) {
    if (v is AstNode) {
      node(v, indent);
    } else if (v is List) {
      if (v.isEmpty) {
        out.writeln('[]');
        return;
      }
      out.writeln();
      for (final item in v) {
        out.write('$indent  - ');
        _value(item, '$indent    ');
      }
    } else {
      out.writeln(_scalar(v));
    }
  }
}
