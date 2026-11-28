// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// The ProofLang abstract syntax tree.
///
/// Design rules (see `doc/architecture.md`):
/// - Nodes are immutable: `final` fields, unmodifiable lists.
/// - Every node carries the [SourceSpan] it was parsed from.
/// - Equality is *structural and ignores spans*, so the AST of a source and
///   the AST of its pretty-printed form compare equal (the round-trip
///   property). It is driven by [AstNode.fields], which also drives the
///   golden dump, so equality and dumps can never disagree.
/// - The AST records how something was *written*; meaning is assigned later,
///   by elaboration into the IR.
library;

import 'package:collection/collection.dart';
import 'package:meta/meta.dart';

import '../source/source_file.dart';
import 'ast_operators.dart';

export 'ast_operators.dart';

part 'ast_declarations.dart';
part 'ast_expressions.dart';
part 'ast_module.dart';
part 'ast_proofs.dart';
part 'ast_visitor.dart';

const DeepCollectionEquality _deepEquality = DeepCollectionEquality();

@immutable
abstract base class AstNode {
  final SourceSpan span;

  const AstNode(this.span);

  /// The node's content, in a fixed order, excluding [span]. Values are
  /// `AstNode`, `List<AstNode>`, `String`, `BigInt`, `bool`, enums or `null`.
  Map<String, Object?> get fields;

  R accept<R>(AstVisitor<R> visitor);

  @override
  bool operator ==(Object other) =>
      identical(this, other) ||
      (other is AstNode &&
          other.runtimeType == runtimeType &&
          _deepEquality.equals(
            fields.values.toList(),
            other.fields.values.toList(),
          ));

  @override
  int get hashCode =>
      Object.hash(runtimeType, _deepEquality.hash(fields.values.toList()));

  @override
  String toString() => '$runtimeType@$span';
}

/// Freezes a list given to a node constructor.
List<T> _frozen<T>(List<T> list) => List.unmodifiable(list);
