// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:typed_data';

import 'package:crypto/crypto.dart';

import 'kernel_env.dart';
import 'kernel_expr.dart';
import 'kernel_level.dart';
import 'kernel_name.dart';

/// Content digests of declarations: what pins compare (kernel pins,
/// library pins).
///
/// Two declarations have the same digest iff they are the same declaration
/// up to binder *names*: kind, universe parameters, type, value (not a
/// theorem's: a proof cannot change meaning), binder infos, hints and every
/// inductive datum. Other constants are referred to by name — a closure is
/// pinned by pinning each of its declarations.
///
/// Terms are digested as a Merkle graph: each node's digest is the first
/// [digestBytes] bytes of SHA-256 over a tag, its data and its children's
/// digests. That is context-free, so a certificate can be digested while
/// streaming (`tool/pin_library.dart`, by record id) or from kernel terms
/// ([ExprDigester]), with the same result.
const digestBytes = 16;

Uint8List _sha(List<int> bytes) =>
    Uint8List.fromList(sha256.convert(bytes).bytes.sublist(0, digestBytes));

List<int> _str(String s) {
  final b = utf8.encode(s);
  return [...utf8.encode('${b.length}:'), ...b];
}

/// A level's canonical text (parameters by name).
String levelKey(Level l) => switch (l) {
  LZero() => 'z',
  LSucc(:final of) => 's(${levelKey(of)})',
  LMax(:final a, :final b) => 'm(${levelKey(a)},${levelKey(b)})',
  LIMax(:final a, :final b) => 'i(${levelKey(a)},${levelKey(b)})',
  LParam(:final name) => 'p(${name.toString()})',
};

String binderKey(BinderInfo i) => switch (i) {
  BinderInfo.defaultInfo => 'd',
  BinderInfo.implicit => 'i',
  BinderInfo.strictImplicit => 's',
  BinderInfo.instImplicit => 'c',
};

// --- node digests, shared by every way of digesting ---

Uint8List digestBVar(int i) => _sha(utf8.encode('v$i'));

Uint8List digestSort(String level) => _sha(utf8.encode('S$level'));

Uint8List digestConst(String name, List<String> levels) => _sha([
  ...utf8.encode('C'),
  ..._str(name),
  ...utf8.encode('[${levels.join(',')}]'),
]);

Uint8List digestApp(List<int> f, List<int> a) =>
    _sha([...utf8.encode('A'), ...f, ...a]);

Uint8List digestBinder(String tag, String bi, List<int> t, List<int> b) =>
    _sha([...utf8.encode('$tag$bi'), ...t, ...b]);

Uint8List digestLet(List<int> t, List<int> v, List<int> b) =>
    _sha([...utf8.encode('Z'), ...t, ...v, ...b]);

Uint8List digestNat(String digits) => _sha(utf8.encode('N$digits'));

Uint8List digestStr(String s) => _sha([...utf8.encode('T'), ..._str(s)]);

Uint8List digestProj(String struct, int index, List<int> of) => _sha([
  ...utf8.encode('J'),
  ..._str(struct),
  ...utf8.encode('$index'),
  ...of,
]);

/// A declaration's digest from its parts: [kind] (`def`, `ind`, …), its
/// universe parameters, its type's digest, [data] (numbers, names, hints)
/// and the digests of its other terms (value, recursor rules).
String digestDecl(
  String kind,
  List<String> levelParams,
  List<int> type,
  String data,
  List<List<int>> terms,
) {
  final bytes = <int>[
    ..._str(kind),
    ..._str(levelParams.join(',')),
    ...type,
    ..._str(data),
    for (final t in terms) ...t,
  ];
  return sha256.convert(bytes).toString().substring(0, 2 * digestBytes);
}

/// Digests kernel terms, each node once (identity cache: a certificate's
/// terms are shared graphs).
final class ExprDigester {
  /// Node digests by term identity, filled as terms are digested.
  final Map<Expr, Uint8List> _digestCache = Map.identity();

  Uint8List of(Expr e) {
    final hit = _digestCache[e];
    if (hit != null) return hit;
    final d = switch (e) {
      BVar(:final index) => digestBVar(index),
      FVar() => throw ArgumentError('free variable in a declaration'),
      Sort(:final level) => digestSort(levelKey(level)),
      Const(:final name, :final levels) => digestConst('$name', [
        for (final l in levels) levelKey(l),
      ]),
      App(:final fn, :final arg) => digestApp(of(fn), of(arg)),
      Lam(:final info, :final type, :final body) => digestBinder(
        'L',
        binderKey(info),
        of(type),
        of(body),
      ),
      Pi(:final info, :final type, :final body) => digestBinder(
        'F',
        binderKey(info),
        of(type),
        of(body),
      ),
      Let(:final type, :final value, :final body) => digestLet(
        of(type),
        of(value),
        of(body),
      ),
      NatLit(:final value) => digestNat('$value'),
      StrLit(:final value) => digestStr(value),
      Proj(:final struct, :final index, of: final x) => digestProj(
        '$struct',
        index,
        of(x),
      ),
    };
    _digestCache[e] = d;
    return d;
  }

  String decl(Decl d) {
    final (kind, data, terms) = declParts(d);
    return digestDecl(
      kind,
      [for (final p in d.levelParams) '$p'],
      of(d.type),
      data,
      [for (final t in terms) of(t)],
    );
  }
}

String _names(List<KName> ns) => ns.map((n) => '$n').join(',');

/// A declaration's kind, data and value-like terms, for [digestDecl].
(String, String, List<Expr>) declParts(Decl d) => switch (d) {
  AxiomDecl() => ('axiom', '', const []),
  TheoremDecl() => ('thm', '', const []),
  DefinitionDecl(:final value, :final hints) => (
    'def',
    switch (hints) {
      OpaqueHints() => 'o',
      AbbrevHints() => 'a',
      RegularHints(:final height) => 'r$height',
    },
    [value],
  ),
  OpaqueDecl(:final value) => ('opaque', '', [value]),
  QuotDecl(:final kind) => ('quot', kind.name, const []),
  InductiveDecl() => (
    'ind',
    '${d.numParams}/${d.numIndices}/${_names(d.all)}/${_names(d.ctors)}/'
        '${d.numNested}',
    const [],
  ),
  ConstructorDecl() => (
    'ctor',
    '${d.induct}/${d.index}/${d.numParams}/${d.numFields}',
    const [],
  ),
  RecursorDecl() => (
    'rec',
    '${_names(d.all)}/${d.numParams}/${d.numIndices}/${d.numMotives}/'
        '${d.numMinors}/${d.k}/'
        '${d.rules.map((r) => '${r.ctor}:${r.numFields}').join(',')}',
    [for (final r in d.rules) r.rhs],
  ),
};

/// [declDigest] for one declaration.
String declDigest(Decl d) => ExprDigester().decl(d);
