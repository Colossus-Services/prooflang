// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'ir_decl.dart';
import 'ir_term.dart';

/// Whether two terms are the same in everything but where they were written:
/// what is printed or elaborated from one is what is from the other (since
/// 0.156.0).
///
/// Stricter than `==`, which leaves out what does not change the meaning: the
/// names of bound variables, which a declaration is printed with and an
/// argument may be given by, and the type a relation compares at
/// ([IrBinary.at]).
bool sameTerm(IrTerm? a, IrTerm? b) {
  if (identical(a, b)) return true;
  if (a == null || b == null) return false;
  return switch ((a, b)) {
    (IrApp(), IrApp()) => _sameApp(a as IrApp, b as IrApp),
    (IrConst(), IrConst()) || (IrSort(), IrSort()) => a == b,
    (IrStrLit(), IrStrLit()) || (IrBoolProp(), IrBoolProp()) => a == b,
    (IrMVar(), IrMVar()) || (IrHole(), IrHole()) => a == b,
    (IrBVar(name: final x), IrBVar(name: final y)) => a == b && x == y,
    (IrFVar(name: final x), IrFVar(name: final y)) => a == b && x == y,
    (
      IrLam(binder: final x, body: final s),
      IrLam(binder: final y, body: final t),
    ) ||
    (
      IrPi(binder: final x, body: final s),
      IrPi(binder: final y, body: final t),
    ) ||
    (
      IrSigma(binder: final x, body: final s),
      IrSigma(binder: final y, body: final t),
    ) => _sameBinder(x, y) && sameTerm(s, t),
    (
      IrNatLit(value: final x, type: final s),
      IrNatLit(value: final y, type: final t),
    ) =>
      x == y && sameTerm(s, t),
    (
      IrDecLit(text: final x, type: final s),
      IrDecLit(text: final y, type: final t),
    ) =>
      x == y && sameTerm(s, t),
    (IrProj(), IrProj()) => _sameProjection(a as IrProj, b as IrProj),
    (IrIte(), IrIte()) => _sameTerms(
      _partsOfIte(a as IrIte),
      _partsOfIte(b as IrIte),
    ),
    (IrMatch(), IrMatch()) => _sameMatch(a as IrMatch, b as IrMatch),
    (IrQuant(), IrQuant()) => _sameQuantifier(a as IrQuant, b as IrQuant),
    (IrBinary(), IrBinary()) => _sameBinary(a as IrBinary, b as IrBinary),
    (
      IrUnary(op: final x, operand: final s),
      IrUnary(op: final y, operand: final t),
    ) =>
      x == y && sameTerm(s, t),
    (IrSetOf(), IrSetOf()) => _sameSetOf(a as IrSetOf, b as IrSetOf),
    (IrSetLit(), IrSetLit()) => _sameSetLiteral(a as IrSetLit, b as IrSetLit),
    (IrTuple(elements: final s), IrTuple(elements: final t)) => _sameTerms(
      s,
      t,
    ),
    (
      IrCoe(term: final s, targetType: final x),
      IrCoe(term: final t, targetType: final y),
    ) =>
      sameTerm(s, t) && sameTerm(x, y),
    _ => false,
  };
}

/// [sameTerm] of two applications, argument by argument from the last, without
/// a recursion as deep as they have arguments. For [sameTerm].
bool _sameApp(IrApp a, IrApp b) {
  IrTerm f = a;
  IrTerm g = b;
  while (f is IrApp && g is IrApp) {
    if (identical(f, g)) return true;
    if (!sameTerm(f.arg, g.arg)) return false;
    f = f.fn;
    g = g.fn;
  }
  return sameTerm(f, g);
}

/// For [sameTerm].
bool _sameProjection(IrProj a, IrProj b) =>
    a.structure == b.structure &&
    a.field == b.field &&
    sameTerm(a.target, b.target);

/// The three terms of [t]. For [sameTerm].
List<IrTerm> _partsOfIte(IrIte t) => [t.condition, t.thenBranch, t.elseBranch];

/// For [sameTerm].
bool _sameQuantifier(IrQuant a, IrQuant b) =>
    a.kind == b.kind &&
    _sameBinder(a.binder, b.binder) &&
    sameTerm(a.bound, b.bound) &&
    sameTerm(a.body, b.body);

/// For [sameTerm].
bool _sameBinary(IrBinary a, IrBinary b) =>
    a.op == b.op &&
    sameTerm(a.left, b.left) &&
    sameTerm(a.right, b.right) &&
    sameTerm(a.at, b.at);

/// For [sameTerm].
bool _sameSetOf(IrSetOf a, IrSetOf b) =>
    _sameBinder(a.binder, b.binder) &&
    sameTerm(a.bound, b.bound) &&
    sameTerm(a.predicate, b.predicate);

/// For [sameTerm].
bool _sameSetLiteral(IrSetLit a, IrSetLit b) =>
    sameTerm(a.elementType, b.elementType) &&
    _sameTerms(a.elements, b.elements);

/// For [sameTerm].
bool _sameMatch(IrMatch a, IrMatch b) =>
    _sameTerms(a.scrutinees, b.scrutinees) &&
    sameTerm(a.resultType, b.resultType) &&
    _sameAll(
      a.arms,
      b.arms,
      (x, y) =>
          _sameAll(x.vars, y.vars, _sameBinder) &&
          _sameTerms(x.patterns, y.patterns) &&
          sameTerm(x.body, y.body),
    );

/// For [sameTerm].
bool _sameTerms(List<IrTerm> a, List<IrTerm> b) => _sameAll(a, b, sameTerm);

/// Whether [a] and [b] are as long and [same] at every place.
bool _sameAll<T>(List<T> a, List<T> b, bool Function(T a, T b) same) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (!same(a[i], b[i])) return false;
  }
  return true;
}

/// For [sameTerm] and [sameEntries].
bool _sameBinder(IrBinder a, IrBinder b) =>
    identical(a, b) ||
    (a.name == b.name && a.info == b.info && sameTerm(a.type, b.type));

/// Whether two telescopes are the same, as [sameTerm] has it.
bool sameEntries(List<IrContextEntry> a, List<IrContextEntry> b) => _sameAll(
  a,
  b,
  (x, y) =>
      identical(x, y) || (x.kind == y.kind && _sameBinder(x.binder, y.binder)),
);

/// Whether two externs are the same but for their unfolding and what they
/// project, as [sameTerm] has it.
bool sameExternSignature(IrExtern a, IrExtern b) =>
    identical(a, b) ||
    (a.ref == b.ref &&
        a.leanName == b.leanName &&
        a.leanModule == b.leanModule &&
        a.isClass == b.isClass &&
        _sameAll(a.levelParams, b.levelParams, (x, y) => x == y) &&
        sameEntries(a.params, b.params) &&
        sameTerm(a.type, b.type));

/// Whether two externs, definitions or theorems are the same, as [sameTerm] has
/// it. False for any two other declarations that are not one object.
bool sameDecl(IrDecl a, IrDecl b) {
  if (identical(a, b)) return true;
  return switch ((a, b)) {
    (final IrExtern a, final IrExtern b) =>
      sameExternSignature(a, b) &&
          a.projection == b.projection &&
          sameTerm(a.value, b.value),
    (final IrDefinition a, final IrDefinition b) =>
      a.ref == b.ref &&
          a.recursive == b.recursive &&
          a.mutualGroup == b.mutualGroup &&
          identical(a.decreasingBy, b.decreasingBy) &&
          sameTerm(a.terminationBy, b.terminationBy) &&
          sameEntries(a.params, b.params) &&
          sameTerm(a.type, b.type) &&
          sameTerm(a.value, b.value),
    (final IrTheorem a, final IrTheorem b) =>
      a.ref == b.ref &&
          a.mutualGroup == b.mutualGroup &&
          _sameProof(a.proof, b.proof) &&
          sameEntries(a.context, b.context) &&
          sameTerm(a.statement, b.statement),
    _ => false,
  };
}

/// Whether two proofs are the same: an imported theorem's is Lean text, which
/// cites the original. For [sameDecl].
bool _sameProof(IrProofSpec? a, IrProofSpec? b) =>
    identical(a, b) ||
    (a is IrTacticProof &&
        b is IrTacticProof &&
        a.text == b.text &&
        identical(a.mutual, b.mutual));
