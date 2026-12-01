// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';

import 'kernel_env.dart';
import 'kernel_expr.dart';
import 'kernel_level.dart';
import 'kernel_name.dart';

/// Writes declarations as a `PLCERT 1` certificate (the format of
/// `ProofLangCertify.lean`; read back by `checkCertificate`): for
/// certificates ProofLang makes itself, without Lean (`build --native`).
///
/// [decls] must be in dependency order, each inductive block as its types
/// then its constructors (the order a checked environment was built in).
/// Terms are shared by *identity* only: structural equality ignores binder
/// infos, and merging on it would write one binder kind for another.
List<String> writeCertificate(List<Decl> decls, List<KName> roots) {
  final w = _Writer();
  for (final d in decls) {
    w.decl(d);
  }
  for (final r in roots) {
    w.lines.add('R ${w.name(r)}');
  }
  return w.lines;
}

/// Writes the closed term [e] as a `PLTERM 1` record set (since 0.47.0):
/// its names, levels and subterms as a certificate's records, then the
/// record `T id`. Read back by `readTerm`; for the native proof cache.
List<String> writeTerm(Expr e) {
  final w = _Writer();
  w.lines[0] = 'PLTERM 1';
  final id = w.expr(e);
  w.lines.add('T $id');
  return w.lines;
}

/// Writes `PLCERT 1` records for [writeCertificate], hash-consing each name,
/// level and term into one record, referenced by id afterwards.
final class _Writer {
  final lines = <String>['PLCERT 1'];

  /// Name → its `N` record id. Keyed by identity: names are interned, so
  /// identity is equality, and cheaper.
  final Map<KName, int> _nameIdsCache = Map.identity();

  /// Level → its `U` record id. Keyed structurally: levels carry no binder
  /// info or other data equality ignores, so equal levels may share one
  /// record.
  final Map<Level, int> _levelIdsCache = {};

  /// Term → its `E` record id. Keyed by *identity*, not equality: term
  /// equality ignores binder names and infos, so an equality-keyed cache
  /// would merge `λ {x}, …` with `λ x, …` and write the wrong binder info.
  /// Shared subterms are still written once when they are the same object.
  final Map<Expr, int> _exprIdsCache = Map.identity();

  /// The id of [n]'s `N` record, writing it (and its parents) first.
  int name(KName n) {
    if (n.isAnonymous) return 0;
    final hit = _nameIdsCache[n];
    if (hit != null) return hit;
    final parent = name(n.parent!);
    final id = _nameIdsCache.length + 1;
    _nameIdsCache[n] = id;
    lines.add(
      n.string != null
          ? 'N $id $parent s ${jsonEncode(n.string)}'
          : 'N $id $parent n ${n.number}',
    );
    return id;
  }

  /// The id of [l]'s `U` record, writing it (and its parts) first.
  int level(Level l) {
    final hit = _levelIdsCache[l];
    if (hit != null) return hit;
    final body = switch (l) {
      LZero() => 'z',
      LSucc(:final of) => 's ${level(of)}',
      LMax(:final a, :final b) => 'm ${level(a)} ${level(b)}',
      LIMax(:final a, :final b) => 'i ${level(a)} ${level(b)}',
      LParam(name: final n) => 'p ${name(n)}',
    };
    final id = _levelIdsCache.length;
    _levelIdsCache[l] = id;
    lines.add('U $id $body');
    return id;
  }

  String _bi(BinderInfo i) => switch (i) {
    BinderInfo.defaultInfo => 'd',
    BinderInfo.implicit => 'i',
    BinderInfo.strictImplicit => 's',
    BinderInfo.instImplicit => 'c',
  };

  /// The id of [e]'s `E` record, writing it (and its subterms) first. A
  /// declaration's terms are closed, so a free variable is a bug.
  int expr(Expr e) {
    final hit = _exprIdsCache[e];
    if (hit != null) return hit;
    final body = switch (e) {
      BVar(:final index) => 'v $index',
      FVar() => throw ArgumentError('free variable in a declaration'),
      Sort(level: final l) => 's ${level(l)}',
      Const(name: final n, :final levels) => () {
        final ni = name(n);
        final ls = [for (final l in levels) level(l)];
        return 'c $ni ${ls.length}${ls.map((x) => ' $x').join()}';
      }(),
      App(:final fn, :final arg) => 'a ${expr(fn)} ${expr(arg)}',
      Lam(name: final n, :final type, :final body, :final info) =>
        'l ${_bi(info)} ${name(n)} ${expr(type)} ${expr(body)}',
      Pi(name: final n, :final type, :final body, :final info) =>
        'f ${_bi(info)} ${name(n)} ${expr(type)} ${expr(body)}',
      Let(name: final n, :final type, :final value, :final body) =>
        'z ${name(n)} ${expr(type)} ${expr(value)} ${expr(body)}',
      NatLit(:final value) => 'n $value',
      StrLit(:final value) => 't ${jsonEncode(value)}',
      Proj(:final struct, :final index, :final of) =>
        'j ${name(struct)} $index ${expr(of)}',
    };
    final id = _exprIdsCache.length;
    _exprIdsCache[e] = id;
    lines.add('E $id $body');
    return id;
  }

  String _ids(List<KName> ns) =>
      '${ns.length}${ns.map((n) => ' ${name(n)}').join()}';

  /// Writes [d]'s `D` record, after the records it references.
  void decl(Decl d) {
    final n = name(d.name);
    final t = expr(d.type);
    final lp = _ids(d.levelParams);
    switch (d) {
      case AxiomDecl():
        lines.add('D AX $n $t $lp');
      case DefinitionDecl(:final value, :final hints):
        final h = switch (hints) {
          OpaqueHints() => 'o',
          AbbrevHints() => 'a',
          RegularHints(:final height) => 'r$height',
        };
        lines.add('D DEF $n $t ${expr(value)} $h $lp');
      case TheoremDecl(:final value):
        lines.add('D THM $n $t ${expr(value)} $lp');
      case OpaqueDecl(:final value):
        lines.add('D OPQ $n $t ${expr(value)} $lp');
      case QuotDecl(:final kind):
        lines.add('D QUOT $n $t ${kind.name} $lp');
      case InductiveDecl():
        lines.add(
          'D IND $n $t ${d.numParams} ${d.numIndices} ${_ids(d.all)} '
          '${_ids(d.ctors)} ${d.isRec ? 1 : 0} ${d.isReflexive ? 1 : 0} '
          '${d.numNested} $lp',
        );
      case ConstructorDecl():
        lines.add(
          'D CTOR $n $t ${name(d.induct)} ${d.index} ${d.numParams} '
          '${d.numFields} $lp',
        );
      case RecursorDecl():
        final rules = [
          for (final r in d.rules)
            ' ${name(r.ctor)} ${r.numFields} ${expr(r.rhs)}',
        ].join();
        lines.add(
          'D REC $n $t ${_ids(d.all)} ${d.numParams} ${d.numIndices} '
          '${d.numMotives} ${d.numMinors} ${d.k ? 1 : 0} '
          '${d.rules.length}$rules $lp',
        );
    }
  }
}
