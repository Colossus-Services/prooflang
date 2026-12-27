// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';

/// The constants that [imported] and [read], one declaration as Lean has it
/// and as its printed ProofLang reads back, give different implicit
/// arguments (since 0.140.0): `DFunLikeCoe`, at `F := MulEquiv(G, G)` in
/// Lean's term and at `F := MulAut(G)`, its argument's own type, in the
/// elaborator's. An import then prints them with those arguments named
/// ([ImportedModule.statedImplicits]).
///
/// Told by comparing, constant by constant, the implicit arguments of its
/// applications in order. More than the constants that differ on their own
/// may be found (one whose implicit argument mentions another's difference),
/// which costs only the printed form's length. [typeOf] is a constant's type,
/// its parameters as Πs; a constant without one is left out.
Set<ConstRef> differingImplicits(
  IrDecl imported,
  IrDecl read,
  IrTerm? Function(ConstRef ref) typeOf,
) {
  final lean = _implicitsByConstant(imported, typeOf);
  final elaborated = _implicitsByConstant(read, typeOf);
  bool same(List<IrTerm>? a, List<IrTerm>? b) {
    if (a == null || b == null || a.length != b.length) return false;
    for (var i = 0; i < a.length; i++) {
      if (a[i] != b[i]) return false;
    }
    return true;
  }

  return {
    for (final ref in {...lean.keys, ...elaborated.keys})
      if (!same(lean[ref], elaborated[ref])) ref,
  };
}

/// The implicit arguments each constant is applied to in [decl], those of all
/// its applications together, in order. For [differingImplicits].
Map<ConstRef, List<IrTerm>> _implicitsByConstant(
  IrDecl decl,
  IrTerm? Function(ConstRef ref) typeOf,
) {
  final found = <ConstRef, List<IrTerm>>{};
  // The applications that are another's function (`f a` of `f a b`): their
  // arguments are read with the whole one's. [visitTerm] visits it first.
  final inner = Set<IrApp>.identity();
  void collect(IrTerm term) => visitTerm(term, (t, _) {
    if (t is! IrApp) return;
    if (t.fn case final IrApp fn) inner.add(fn);
    if (inner.contains(t)) return;
    final (head, args) = appSpine(t);
    if (head is! IrConst) return;
    var type = typeOf(head.ref);
    for (final a in args) {
      if (type is! IrPi) return;
      final info = type.binder.info;
      if (info == BinderInfo.implicit || info == BinderInfo.strictImplicit) {
        (found[head.ref] ??= []).add(a);
      }
      type = type.body;
    }
  });
  for (final part in switch (decl) {
    IrTheorem(:final context, :final statement) => [
      for (final p in context) p.binder.type,
      statement,
    ],
    IrDefinition(:final params, :final type, :final value) => [
      for (final p in params) p.binder.type,
      type,
      value,
    ],
    // An extern's unfolding (since 0.144.0): the rest of it reads back.
    IrExtern(:final value?) => [value],
    _ => const <IrTerm>[],
  }) {
    collect(part);
  }
  return found;
}
