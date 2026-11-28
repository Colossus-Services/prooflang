// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'kernel_expr.dart';
import 'kernel_name.dart';

/// A rejected declaration: the kernel's only failure mode.
final class KernelError implements Exception {
  final String message;

  /// The declaration being checked, when known.
  final KName? declaration;

  KernelError(this.message, {this.declaration});

  @override
  String toString() => declaration == null ? message : '$declaration: $message';
}

/// Reducibility hints of a definition (Lean's `ReducibilityHints`): they
/// steer lazy δ-reduction, never what is provable.
sealed class Hints {
  const Hints();
}

final class OpaqueHints extends Hints {
  const OpaqueHints();
}

final class AbbrevHints extends Hints {
  const AbbrevHints();
}

final class RegularHints extends Hints {
  final int height;

  const RegularHints(this.height);
}

/// A declaration of the environment (Lean's `ConstantInfo`).
sealed class Decl {
  final KName name;
  final List<KName> levelParams;
  final Expr type;

  const Decl(this.name, this.levelParams, this.type);
}

final class AxiomDecl extends Decl {
  const AxiomDecl(super.name, super.levelParams, super.type);
}

final class DefinitionDecl extends Decl {
  final Expr value;
  final Hints hints;

  const DefinitionDecl(
    super.name,
    super.levelParams,
    super.type,
    this.value,
    this.hints,
  );
}

final class TheoremDecl extends Decl {
  final Expr value;

  const TheoremDecl(super.name, super.levelParams, super.type, this.value);
}

/// Like a definition, but never unfolded.
final class OpaqueDecl extends Decl {
  final Expr value;

  const OpaqueDecl(super.name, super.levelParams, super.type, this.value);
}

enum QuotKind { type, ctor, lift, ind }

final class QuotDecl extends Decl {
  final QuotKind kind;

  const QuotDecl(super.name, super.levelParams, super.type, this.kind);
}

final class InductiveDecl extends Decl {
  final int numParams;
  final int numIndices;

  /// The types of its (mutual) block, in order.
  final List<KName> all;
  final List<KName> ctors;
  final bool isRec;
  final bool isReflexive;
  final int numNested;

  const InductiveDecl(
    super.name,
    super.levelParams,
    super.type, {
    required this.numParams,
    required this.numIndices,
    required this.all,
    required this.ctors,
    required this.isRec,
    required this.isReflexive,
    required this.numNested,
  });
}

final class ConstructorDecl extends Decl {
  final KName induct;
  final int index;
  final int numParams;
  final int numFields;

  const ConstructorDecl(
    super.name,
    super.levelParams,
    super.type, {
    required this.induct,
    required this.index,
    required this.numParams,
    required this.numFields,
  });
}

/// One computation rule of a recursor: `rec … (ctor params fields) ⇝ rhs`.
final class RecursorRule {
  final KName ctor;
  final int numFields;
  final Expr rhs;

  const RecursorRule(this.ctor, this.numFields, this.rhs);
}

final class RecursorDecl extends Decl {
  final List<KName> all;
  final int numParams;
  final int numIndices;
  final int numMotives;
  final int numMinors;

  /// K-like elimination (a Prop with one constructor and no fields, such as
  /// `Eq`): the major premise need not be a constructor application.
  final bool k;
  final List<RecursorRule> rules;

  const RecursorDecl(
    super.name,
    super.levelParams,
    super.type, {
    required this.all,
    required this.numParams,
    required this.numIndices,
    required this.numMotives,
    required this.numMinors,
    required this.k,
    required this.rules,
  });

  int get majorIndex => numParams + numMotives + numMinors + numIndices;

  /// The inductive type this recursor eliminates (its major premise's):
  /// the last binder's type head, read from the type.
  KName majorInductive() {
    var t = type;
    for (var i = 0; i < majorIndex; i++) {
      t = (t as Pi).body;
    }
    final head = appHead((t as Pi).type);
    return (head as Const).name;
  }
}

/// The checked declarations. Only the kernel's `add*` methods insert into
/// it, after checking, so membership means "checked".
final class KernelEnv {
  final Map<KName, Decl> _decls = {};

  /// Whether the quotient built-ins have been added (they need `Eq`).
  bool quotInitialized = false;

  Decl? operator [](KName name) => _decls[name];

  bool contains(KName name) => _decls.containsKey(name);

  int get length => _decls.length;

  Iterable<Decl> get decls => _decls.values;

  /// For the kernel only (`kernel_check.dart`).
  void insertChecked(Decl d) {
    if (_decls.containsKey(d.name)) {
      throw KernelError('already declared', declaration: d.name);
    }
    _decls[d.name] = d;
  }
}
