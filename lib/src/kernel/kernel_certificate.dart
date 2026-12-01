// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';

import 'kernel_check.dart';
import 'kernel_env.dart';
import 'kernel_expr.dart';
import 'kernel_level.dart';
import 'kernel_name.dart';

/// The result of checking a certificate: every declaration in it was
/// accepted by the [Kernel], in order.
final class CheckedCertificate {
  final KernelEnv env;

  /// The declarations the certificate was made for (`R` lines).
  final List<KName> roots;

  /// Resolves a dotted Lean name of the certificate (`Euclid.euclid`).
  final KName Function(String dotted) name;

  CheckedCertificate(this.env, this.roots, this.name);
}

/// A malformed or rejected certificate. Nothing in a certificate is
/// trusted, so either problem means nothing in it is verified.
final class CertificateError implements Exception {
  final String message;
  final int line;

  CertificateError(this.message, this.line);

  @override
  String toString() => 'certificate line $line: $message';
}

/// Reads a `PLCERT 1` certificate (written by `ProofLangCertify.lean`, see
/// its header for the format) and checks every declaration with a fresh
/// [Kernel] — down to `Init`. Nothing is assumed: a declaration that is
/// not in the certificate cannot be referred to.
CheckedCertificate checkCertificate(Iterable<String> lines) =>
    _CertificateReader().read(lines);

/// Reads a `PLTERM 1` record set (since 0.47.0, written by `writeTerm`):
/// one term as a certificate's `N`, `U` and `E` records, then `T <id>`.
/// No declaration is read or checked: the term's constants are names, for
/// a kernel that has them to check the term against (the native proof
/// cache's entries, each re-checked by the kernel as a theorem's proof).
/// [CertificateError] when malformed.
Expr readTerm(Iterable<String> lines) => _CertificateReader().readTerm(lines);

final class _CertificateReader {
  final kernel = Kernel();
  final _names = <int, KName>{0: KName.anonymous};
  final _levels = <int, Level>{};
  final _exprs = <int, Expr>{};
  final _roots = <KName>[];

  /// The inductive block being read: its types, then constructors, until
  /// every constructor the types list has arrived.
  final _blockTypes = <InductiveDecl>[];
  final _blockCtors = <ConstructorDecl>[];

  int _line = 0;

  Never _fail(String m) => throw CertificateError(m, _line);

  /// Every number in a certificate is unsigned decimal. `int.parse` and
  /// `BigInt.parse` would also take `-1` or `0x…`: a negative literal of
  /// type `Nat` proves `False` (`Nat.succ (-1)` computes to `0`), and a
  /// negative projection index reads the wrong field.
  static final _digits = RegExp(r'^[0-9]+$');

  BigInt _big(String s) {
    if (!_digits.hasMatch(s)) _fail('not an unsigned number: $s');
    return BigInt.parse(s);
  }

  int _u(String s) {
    if (!_digits.hasMatch(s) || s.length > 15) {
      _fail('not an unsigned number: $s');
    }
    return int.parse(s);
  }

  CheckedCertificate read(Iterable<String> lines) {
    var first = true;
    for (final raw in lines) {
      _line++;
      final line = raw.trimRight();
      if (first) {
        if (line != 'PLCERT 1') _fail('not a version-1 ProofLang certificate');
        first = false;
        continue;
      }
      if (line.isEmpty) continue;
      try {
        _record(line);
      } on KernelError catch (e) {
        throw CertificateError('rejected by the kernel: $e', _line);
      } on CertificateError {
        rethrow;
      } on Object catch (e) {
        // A stack overflow on a pathologically deep term lands here too:
        // a rejection, never an acceptance.
        _fail('malformed record ($e)');
      }
    }
    if (first) _fail('empty certificate');
    if (_blockTypes.isNotEmpty) _fail('an inductive block is incomplete');
    final byString = <String, KName>{
      for (final n in kernel.env.decls) n.name.toString(): n.name,
    };
    return CheckedCertificate(
      kernel.env,
      _roots,
      (d) => byString[d] ?? KName.parse(d),
    );
  }

  /// [readTerm]'s work: `N`, `U` and `E` records only, the term the last
  /// line's `T <id>` names.
  Expr readTerm(Iterable<String> lines) {
    var first = true;
    Expr? term;
    for (final raw in lines) {
      _line++;
      final line = raw.trimRight();
      if (first) {
        if (line != 'PLTERM 1') _fail('not a version-1 ProofLang term');
        first = false;
        continue;
      }
      if (line.isEmpty) continue;
      if (term != null) _fail('records after the term');
      try {
        final tag = line.split(' ').first;
        switch (tag) {
          case 'N' || 'U' || 'E':
            _record(line);
          case 'T':
            term = _expr(line.split(' ')[1]);
          default:
            _fail('not a term record "$tag"');
        }
      } on CertificateError {
        rethrow;
      } on Object catch (e) {
        _fail('malformed record ($e)');
      }
    }
    return term ?? _fail('no term');
  }

  KName _name(String id) => _names[_u(id)] ?? _fail('unknown name #$id');

  Level _level(String id) => _levels[_u(id)] ?? _fail('unknown level #$id');

  Expr _expr(String id) => _exprs[_u(id)] ?? _fail('unknown term #$id');

  BinderInfo _bi(String s) => switch (s) {
    'd' => BinderInfo.defaultInfo,
    'i' => BinderInfo.implicit,
    's' => BinderInfo.strictImplicit,
    'c' => BinderInfo.instImplicit,
    _ => _fail('unknown binder info $s'),
  };

  void _record(String line) {
    final sp = line.indexOf(' ');
    final tag = sp < 0 ? line : line.substring(0, sp);
    switch (tag) {
      case 'N':
        _nameRecord(line);
      case 'U':
        _levelRecord(line.split(' '));
      case 'E':
        _exprRecord(line);
      case 'D':
        _declRecord(line.split(' '));
      case 'R':
        _roots.add(_name(line.split(' ')[1]));
      default:
        _fail('unknown record "$tag"');
    }
  }

  void _nameRecord(String line) {
    // N <id> <parent> s <json> | N <id> <parent> n <k>
    final parts = line.split(' ');
    final id = _u(parts[1]);
    final parent = _name(parts[2]);
    final rest = line.substring(
      parts[0].length + parts[1].length + parts[2].length + parts[3].length + 4,
    );
    _names[id] = switch (parts[3]) {
      's' => parent.str(jsonDecode(rest) as String),
      'n' => parent.num(_u(rest)),
      _ => _fail('bad name record'),
    };
  }

  void _levelRecord(List<String> p) {
    final id = _u(p[1]);
    _levels[id] = switch (p[2]) {
      'z' => Level.zero,
      's' => LSucc(_level(p[3])),
      'm' => LMax(_level(p[3]), _level(p[4])),
      'i' => LIMax(_level(p[3]), _level(p[4])),
      'p' => LParam(_name(p[3])),
      _ => _fail('bad level record'),
    };
  }

  void _exprRecord(String line) {
    final p = line.split(' ');
    final id = _u(p[1]);
    _exprs[id] = switch (p[2]) {
      'v' => BVar(_u(p[3])),
      's' => Sort(_level(p[3])),
      'c' => Const(_name(p[3]), [
        for (var i = 0; i < _u(p[4]); i++) _level(p[5 + i]),
      ]),
      'a' => App(_expr(p[3]), _expr(p[4])),
      'l' => Lam(_name(p[4]), _expr(p[5]), _expr(p[6]), _bi(p[3])),
      'f' => Pi(_name(p[4]), _expr(p[5]), _expr(p[6]), _bi(p[3])),
      'z' => Let(_name(p[3]), _expr(p[4]), _expr(p[5]), _expr(p[6])),
      'n' => NatLit(_big(p[3])),
      't' => StrLit(
        jsonDecode(line.substring(p[0].length + p[1].length + p[2].length + 3))
            as String,
      ),
      'j' => Proj(_name(p[3]), _u(p[4]), _expr(p[5])),
      _ => _fail('bad term record'),
    };
  }

  /// `<n> <x>*` starting at [at]: the list and the position after it.
  (List<String>, int) _list(List<String> p, int at) {
    final n = _u(p[at]);
    return (p.sublist(at + 1, at + 1 + n), at + 1 + n);
  }

  List<KName> _levelParams(List<String> p, int at) {
    final (ids, _) = _list(p, at);
    return [for (final i in ids) _name(i)];
  }

  void _declRecord(List<String> p) {
    final kind = p[1];
    if (kind == 'UNSAFE') _fail('unsafe declaration ${_name(p[2])}');
    final name = _name(p[2]);
    final type = _expr(p[3]);
    // Anything but a constructor or another type of the block ends it.
    if (kind != 'CTOR' && kind != 'IND') _flushBlock(force: true);
    switch (kind) {
      case 'AX':
        kernel.add(AxiomDecl(name, _levelParams(p, 4), type));
      case 'DEF':
        final hints = switch (p[5]) {
          'o' => const OpaqueHints(),
          'a' => const AbbrevHints(),
          final h when h.startsWith('r') => RegularHints(_u(h.substring(1))),
          _ => _fail('bad hints'),
        };
        kernel.add(
          DefinitionDecl(name, _levelParams(p, 6), type, _expr(p[4]), hints),
        );
      case 'THM':
        kernel.add(TheoremDecl(name, _levelParams(p, 5), type, _expr(p[4])));
      case 'OPQ':
        kernel.add(OpaqueDecl(name, _levelParams(p, 5), type, _expr(p[4])));
      case 'QUOT':
        final k = switch (p[4]) {
          'type' => QuotKind.type,
          'ctor' => QuotKind.ctor,
          'lift' => QuotKind.lift,
          'ind' => QuotKind.ind,
          _ => _fail('bad quotient kind'),
        };
        kernel.add(QuotDecl(name, _levelParams(p, 5), type, k));
      case 'IND':
        final numParams = _u(p[4]);
        final numIndices = _u(p[5]);
        final (all, i1) = _list(p, 6);
        final (ctors, i2) = _list(p, i1);
        if (_blockTypes.isNotEmpty && !_blockTypes.first.all.contains(name)) {
          _flushBlock(force: true);
        }
        _blockTypes.add(
          InductiveDecl(
            name,
            _levelParams(p, i2 + 3),
            type,
            numParams: numParams,
            numIndices: numIndices,
            all: [for (final a in all) _name(a)],
            ctors: [for (final c in ctors) _name(c)],
            isRec: p[i2] == '1',
            isReflexive: p[i2 + 1] == '1',
            numNested: _u(p[i2 + 2]),
          ),
        );
        _flushBlock();
      case 'CTOR':
        if (_blockTypes.isEmpty) _fail('a constructor outside its block');
        _blockCtors.add(
          ConstructorDecl(
            name,
            _levelParams(p, 8),
            type,
            induct: _name(p[4]),
            index: _u(p[5]),
            numParams: _u(p[6]),
            numFields: _u(p[7]),
          ),
        );
        _flushBlock();
      case 'REC':
        final (all, i1) = _list(p, 4);
        final numParams = _u(p[i1]);
        final numIndices = _u(p[i1 + 1]);
        final numMotives = _u(p[i1 + 2]);
        final numMinors = _u(p[i1 + 3]);
        final k = p[i1 + 4] == '1';
        final nRules = _u(p[i1 + 5]);
        var at = i1 + 6;
        final rules = <RecursorRule>[];
        for (var r = 0; r < nRules; r++) {
          rules.add(
            RecursorRule(_name(p[at]), _u(p[at + 1]), _expr(p[at + 2])),
          );
          at += 3;
        }
        kernel.add(
          RecursorDecl(
            name,
            _levelParams(p, at),
            type,
            all: [for (final a in all) _name(a)],
            numParams: numParams,
            numIndices: numIndices,
            numMotives: numMotives,
            numMinors: numMinors,
            k: k,
            rules: rules,
          ),
        );
      default:
        _fail('unknown declaration kind $kind');
    }
  }

  /// Checks the pending block once every type of it and every constructor
  /// those types list has been read ([force]: the block must be complete).
  void _flushBlock({bool force = false}) {
    if (_blockTypes.isEmpty) return;
    final all = _blockTypes.first.all;
    final expected = [for (final t in _blockTypes) ...t.ctors];
    final complete =
        _blockTypes.length == all.length &&
        _blockCtors.length == expected.length;
    if (!complete) {
      if (force) _fail('an inductive block is incomplete');
      return;
    }
    kernel.addInductiveBlock(List.of(_blockTypes), List.of(_blockCtors));
    _blockTypes.clear();
    _blockCtors.clear();
  }
}
