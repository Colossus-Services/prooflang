// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:typed_data';

import 'kernel_digest.dart';
import 'kernel_env.dart';
import 'kernel_expr.dart';
import 'kernel_name.dart';

/// The declarations the *meaning* of [roots] depends on: every
/// non-theorem reachable through types, definition values, constructors
/// and recursor rules. Theorems are skipped entirely — a proof (inside a
/// definition, or cited) cannot change what anything means, and the kernel
/// checks it anyway. These are what pins must cover for a statement to
/// mean what its constants' names say.
///
/// [meaningOf] gives, for a definition, another declaration that carries
/// its meaning: a definition *proved* equal to it at every argument
/// (offline verification links Lean's compilation of a recursive
/// definition this way to ProofLang's native one). Its value is followed
/// instead of the definition's own, whose implementation details
/// (`brecOn`, matchers) then do not matter.
///
/// With [proofs], theorems are followed too, their proofs included: then
/// the closure is everything a certificate of [roots] must carry for the
/// kernel to check it (`build --native` writes only that much of its
/// snapshot).
Set<KName> meaningClosure(
  KernelEnv env,
  Iterable<KName> roots, {
  Map<KName, Decl> meaningOf = const {},
  bool proofs = false,
}) {
  final out = <KName>{};
  final stack = [...roots];
  final seenTerms = <Expr>{};
  void constants(Expr e) {
    final todo = [e];
    while (todo.isNotEmpty) {
      final x = todo.removeLast();
      if (!seenTerms.add(x)) continue;
      switch (x) {
        case Const(:final name):
          stack.add(name);
        case App(:final fn, :final arg):
          todo
            ..add(fn)
            ..add(arg);
        case Lam(:final type, :final body) || Pi(:final type, :final body):
          todo
            ..add(type)
            ..add(body);
        case Let(:final type, :final value, :final body):
          todo
            ..add(type)
            ..add(value)
            ..add(body);
        case Proj(:final struct, :final of):
          stack.add(struct);
          todo.add(of);
        default:
      }
    }
  }

  while (stack.isNotEmpty) {
    final n = stack.removeLast();
    final d = env[n];
    if (d == null || (d is TheoremDecl && !proofs) || !out.add(n)) continue;
    constants(d.type);
    switch (d) {
      case TheoremDecl(:final value):
        constants(value);
      case DefinitionDecl() when meaningOf[n] is DefinitionDecl:
        constants((meaningOf[n]! as DefinitionDecl).value);
      case DefinitionDecl(:final value) || OpaqueDecl(:final value):
        constants(value);
      case InductiveDecl(:final ctors, :final all):
        stack
          ..addAll(ctors)
          ..addAll(all);
      case ConstructorDecl(:final induct):
        stack.add(induct);
      case RecursorDecl(:final rules, :final all):
        stack.addAll(all);
        for (final r in rules) {
          constants(r.rhs);
        }
      default:
    }
  }
  return out;
}

/// Digests every declaration of a certificate *while reading it* (node
/// digests by record id; no term is built), for library pins: name →
/// [declDigest]. `D THMT` records (theorem statements in `--pins` mode)
/// and `UNSAFE` ones are skipped. Equal to [declDigest] of the same
/// declaration read by the kernel (tested).
Map<String, String> digestCertificateLines(Iterable<String> lines) {
  final d = _StreamDigester();
  lines.forEach(d.line);
  return d.pins;
}

/// Parses `name<TAB>digest` lines (the uncompressed pins file).
Map<String, String> parsePins(String text) => {
  for (final l in const LineSplitter().convert(text))
    if (l.isNotEmpty)
      l.substring(0, l.indexOf('\t')): l.substring(l.indexOf('\t') + 1),
};

final class _StreamDigester {
  final names = <int, String>{0: ''};
  final levels = <int, String>{};
  final exprs = <Uint8List?>[];
  final pins = <String, String>{};

  void _setExpr(int id, Uint8List d) {
    while (exprs.length <= id) {
      exprs.add(null);
    }
    exprs[id] = d;
  }

  Uint8List _e(String id) => exprs[int.parse(id)]!;

  List<String> _list(List<String> p, int at) =>
      p.sublist(at + 1, at + 1 + int.parse(p[at]));

  void line(String line) {
    if (line.isEmpty || line == 'PLCERT 1') return;
    final p = line.split(' ');
    switch (p[0]) {
      case 'N':
        final parent = names[int.parse(p[2])]!;
        final rest = line.substring(p.take(4).join(' ').length + 1);
        final c = p[3] == 's' ? jsonDecode(rest) as String : rest;
        names[int.parse(p[1])] = parent.isEmpty ? c : '$parent.$c';
      case 'U':
        levels[int.parse(p[1])] = switch (p[2]) {
          'z' => 'z',
          's' => 's(${levels[int.parse(p[3])]})',
          'm' => 'm(${levels[int.parse(p[3])]},${levels[int.parse(p[4])]})',
          'i' => 'i(${levels[int.parse(p[3])]},${levels[int.parse(p[4])]})',
          'p' => 'p(${names[int.parse(p[3])]})',
          _ => throw FormatException('bad level: $line'),
        };
      case 'E':
        _setExpr(int.parse(p[1]), switch (p[2]) {
          'v' => digestBVar(int.parse(p[3])),
          's' => digestSort(levels[int.parse(p[3])]!),
          'c' => digestConst(names[int.parse(p[3])]!, [
            for (var i = 0; i < int.parse(p[4]); i++)
              levels[int.parse(p[5 + i])]!,
          ]),
          'a' => digestApp(_e(p[3]), _e(p[4])),
          'l' => digestBinder('L', p[3], _e(p[5]), _e(p[6])),
          'f' => digestBinder('F', p[3], _e(p[5]), _e(p[6])),
          'z' => digestLet(_e(p[4]), _e(p[5]), _e(p[6])),
          'n' => digestNat(p[3]),
          't' => digestStr(
            jsonDecode(line.substring(p.take(3).join(' ').length + 1))
                as String,
          ),
          'j' => digestProj(names[int.parse(p[3])]!, int.parse(p[4]), _e(p[5])),
          _ => throw FormatException('bad term: $line'),
        });
      case 'D':
        _decl(p, line);
      case 'R':
        break;
      default:
        throw FormatException('bad record: $line');
    }
  }

  void _decl(List<String> p, String line) {
    final kind = p[1];
    if (kind == 'THMT' || kind == 'UNSAFE') return;
    final name = names[int.parse(p[2])]!;
    final type = _e(p[3]);
    List<String> lps(int at) => [
      for (final i in _list(p, at)) names[int.parse(i)]!,
    ];
    String ns(List<String> ids) =>
        [for (final i in ids) names[int.parse(i)]!].join(',');
    pins[name] = switch (kind) {
      'AX' => digestDecl('axiom', lps(4), type, '', const []),
      'DEF' => digestDecl(
        'def',
        lps(6),
        type,
        switch (p[5]) {
          'o' => 'o',
          'a' => 'a',
          final h => 'r${h.substring(1)}',
        },
        [_e(p[4])],
      ),
      'THM' => digestDecl('thm', lps(5), type, '', const []),
      'OPQ' => digestDecl('opaque', lps(5), type, '', [_e(p[4])]),
      'QUOT' => digestDecl('quot', lps(5), type, p[4], const []),
      'IND' => () {
        final all = _list(p, 6);
        final at1 = 7 + all.length;
        final ctors = _list(p, at1);
        final at2 = at1 + 1 + ctors.length;
        return digestDecl(
          'ind',
          lps(at2 + 3),
          type,
          '${p[4]}/${p[5]}/${ns(all)}/${ns(ctors)}/${p[at2 + 2]}',
          const [],
        );
      }(),
      'CTOR' => digestDecl(
        'ctor',
        lps(8),
        type,
        '${names[int.parse(p[4])]}/${p[5]}/${p[6]}/${p[7]}',
        const [],
      ),
      'REC' => () {
        final all = _list(p, 4);
        final i1 = 5 + all.length;
        final nRules = int.parse(p[i1 + 5]);
        var at = i1 + 6;
        final rules = <String>[];
        final rhs = <List<int>>[];
        for (var r = 0; r < nRules; r++) {
          rules.add('${names[int.parse(p[at])]}:${p[at + 1]}');
          rhs.add(_e(p[at + 2]));
          at += 3;
        }
        return digestDecl(
          'rec',
          lps(at),
          type,
          '${ns(all)}/${p[i1]}/${p[i1 + 1]}/${p[i1 + 2]}/${p[i1 + 3]}/'
              '${p[i1 + 4] == '1'}/${rules.join(',')}',
          rhs,
        );
      }(),
      _ => throw FormatException('bad declaration: $line'),
    };
  }
}
