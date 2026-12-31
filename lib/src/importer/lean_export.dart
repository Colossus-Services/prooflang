// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Typed model of `ProofLangExport.lean`'s (next to this file) JSON output: Lean
/// declarations with their types as elaborated `Expr` trees.
library;

import 'package:meta/meta.dart';

/// A Lean universe level.
@immutable
sealed class LeanLevel {
  const LeanLevel();

  /// The level as a number, when it has no parameters or metavariables.
  int? get concrete;

  static LeanLevel fromJson(Object? j) {
    final m = j as Map;
    return switch (m['k']) {
      'zero' => const LeanLevelZero(),
      'succ' => LeanLevelSucc(fromJson(m['l'])),
      'max' => LeanLevelMax(fromJson(m['a']), fromJson(m['b'])),
      // Not `max`: `imax u 0` is 0 (a Π into Prop), `max u 0` is u.
      'imax' => LeanLevelIMax(fromJson(m['a']), fromJson(m['b'])),
      'param' => LeanLevelParam(m['n'] as String),
      _ => const LeanLevelParam('?'),
    };
  }
}

final class LeanLevelZero extends LeanLevel {
  const LeanLevelZero();

  @override
  int? get concrete => 0;
}

final class LeanLevelSucc extends LeanLevel {
  final LeanLevel of;

  const LeanLevelSucc(this.of);

  @override
  int? get concrete => of.concrete == null ? null : of.concrete! + 1;
}

final class LeanLevelMax extends LeanLevel {
  final LeanLevel a;
  final LeanLevel b;

  const LeanLevelMax(this.a, this.b);

  @override
  int? get concrete {
    final x = a.concrete, y = b.concrete;
    return x == null || y == null ? null : (x > y ? x : y);
  }
}

/// `imax a b`: 0 when b is 0, else `max a b` (the level of a Π type).
final class LeanLevelIMax extends LeanLevel {
  final LeanLevel a;
  final LeanLevel b;

  const LeanLevelIMax(this.a, this.b);

  @override
  int? get concrete {
    final x = a.concrete, y = b.concrete;
    if (y == 0) return 0;
    return x == null || y == null ? null : (x > y ? x : y);
  }
}

final class LeanLevelParam extends LeanLevel {
  final String name;

  const LeanLevelParam(this.name);

  @override
  int? get concrete => null;
}

enum LeanBinderInfo {
  defaultInfo('default'),
  implicit('implicit'),
  strictImplicit('strictImplicit'),
  instImplicit('instImplicit');

  final String json;

  const LeanBinderInfo(this.json);

  bool get isExplicit => this == defaultInfo;

  static LeanBinderInfo parse(Object? s) =>
      values.firstWhere((v) => v.json == s, orElse: () => defaultInfo);
}

/// A Lean `Expr` (metadata already stripped by the exporter).
@immutable
sealed class LeanExpr {
  const LeanExpr();

  /// The term [j] says: its distinct parts, the last the whole, each naming its
  /// own by their places in the list (since 0.156.0), so that a part that
  /// occurs again is one object; or a node with its parts written in it.
  static LeanExpr fromJson(Object? j) {
    if (j case {'k': 'shared', 'terms': final List<Object?> terms}) {
      final parts = <LeanExpr>[];
      for (final t in terms) {
        parts.add(_nodeFromJson(t, (part) => parts[part as int]));
      }
      return parts.last;
    }
    return _nodeFromJson(j, fromJson);
  }

  /// The node [j], each of its parts read by [partOf]. For [fromJson].
  static LeanExpr _nodeFromJson(
    Object? j,
    LeanExpr Function(Object? part) partOf,
  ) {
    final m = j as Map;
    LeanExpr e(String k) => partOf(m[k]);
    return switch (m['k']) {
      'bvar' => LeanBVar(m['i'] as int),
      'sort' => LeanSort(LeanLevel.fromJson(m['l'])),
      'const' => LeanConst(m['n'] as String, [
        for (final l in m['ls'] as List) LeanLevel.fromJson(l),
      ]),
      'app' => LeanApp(e('f'), e('a')),
      'lam' => LeanLam(
        m['n'] as String,
        LeanBinderInfo.parse(m['bi']),
        e('t'),
        e('b'),
      ),
      'pi' => LeanPi(
        m['n'] as String,
        LeanBinderInfo.parse(m['bi']),
        e('t'),
        e('b'),
      ),
      'let' => LeanLet(m['n'] as String, e('t'), e('v'), e('b')),
      'nat' => LeanNatLit(BigInt.parse(m['v'] as String)),
      'str' => LeanStrLit(m['v'] as String),
      'proj' => LeanProj(m['s'] as String, m['i'] as int, e('e')),
      final k => LeanOpaque(k as String),
    };
  }
}

final class LeanBVar extends LeanExpr {
  final int index;

  const LeanBVar(this.index);
}

final class LeanSort extends LeanExpr {
  final LeanLevel level;

  const LeanSort(this.level);
}

final class LeanConst extends LeanExpr {
  final String name;
  final List<LeanLevel> levels;

  const LeanConst(this.name, this.levels);
}

final class LeanApp extends LeanExpr {
  final LeanExpr fn;
  final LeanExpr arg;

  const LeanApp(this.fn, this.arg);

  /// `f a b c` → (`f`, `[a, b, c]`).
  (LeanExpr, List<LeanExpr>) get spine {
    final args = <LeanExpr>[];
    LeanExpr e = this;
    while (e is LeanApp) {
      args.add(e.arg);
      e = e.fn;
    }
    return (e, args.reversed.toList());
  }
}

final class LeanLam extends LeanExpr {
  final String name;
  final LeanBinderInfo info;
  final LeanExpr type;
  final LeanExpr body;

  const LeanLam(this.name, this.info, this.type, this.body);
}

final class LeanPi extends LeanExpr {
  final String name;
  final LeanBinderInfo info;
  final LeanExpr type;
  final LeanExpr body;

  const LeanPi(this.name, this.info, this.type, this.body);
}

final class LeanLet extends LeanExpr {
  final String name;
  final LeanExpr type;
  final LeanExpr value;
  final LeanExpr body;

  const LeanLet(this.name, this.type, this.value, this.body);
}

final class LeanNatLit extends LeanExpr {
  final BigInt value;

  const LeanNatLit(this.value);
}

final class LeanStrLit extends LeanExpr {
  final String value;

  const LeanStrLit(this.value);
}

final class LeanProj extends LeanExpr {
  final String structure;
  final int index;
  final LeanExpr target;

  const LeanProj(this.structure, this.index, this.target);
}

/// An `Expr` form the importer does not handle (free or metavariables).
final class LeanOpaque extends LeanExpr {
  final String kind;

  const LeanOpaque(this.kind);
}

/// [e] with its loose bound variables (index ≥ [cutoff]) shifted by
/// [amount]: [e] moved under [amount] more binders. For [leanInstantiate].
LeanExpr leanLift(LeanExpr e, int amount, [int cutoff = 0]) {
  if (amount == 0) return e;
  return switch (e) {
    LeanBVar(:final index) when index >= cutoff => LeanBVar(index + amount),
    LeanApp(:final fn, :final arg) => LeanApp(
      leanLift(fn, amount, cutoff),
      leanLift(arg, amount, cutoff),
    ),
    LeanLam(:final name, :final info, :final type, :final body) => LeanLam(
      name,
      info,
      leanLift(type, amount, cutoff),
      leanLift(body, amount, cutoff + 1),
    ),
    LeanPi(:final name, :final info, :final type, :final body) => LeanPi(
      name,
      info,
      leanLift(type, amount, cutoff),
      leanLift(body, amount, cutoff + 1),
    ),
    LeanLet(:final name, :final type, :final value, :final body) => LeanLet(
      name,
      leanLift(type, amount, cutoff),
      leanLift(value, amount, cutoff),
      leanLift(body, amount, cutoff + 1),
    ),
    LeanProj(:final structure, :final index, :final target) => LeanProj(
      structure,
      index,
      leanLift(target, amount, cutoff),
    ),
    _ => e,
  };
}

/// [body], the body of `fun x₁ … xₙ => body`, at [args] (`x₁ := args[0]`,
/// …): bound variable `i` is `args[n - 1 - i]`, the ones past them move
/// down by `n`. The arguments' own loose variables are lifted under the
/// binders they land beneath. For [leanBeta].
LeanExpr leanInstantiate(LeanExpr body, List<LeanExpr> args, [int depth = 0]) {
  final n = args.length;
  if (n == 0) return body;
  LeanExpr go(LeanExpr e, int d) => switch (e) {
    LeanBVar(:final index) when index >= d =>
      index - d < n
          ? leanLift(args[n - 1 - (index - d)], d)
          : LeanBVar(index - n),
    LeanApp(:final fn, :final arg) => LeanApp(go(fn, d), go(arg, d)),
    LeanLam(:final name, :final info, :final type, :final body) => LeanLam(
      name,
      info,
      go(type, d),
      go(body, d + 1),
    ),
    LeanPi(:final name, :final info, :final type, :final body) => LeanPi(
      name,
      info,
      go(type, d),
      go(body, d + 1),
    ),
    LeanLet(:final name, :final type, :final value, :final body) => LeanLet(
      name,
      go(type, d),
      go(value, d),
      go(body, d + 1),
    ),
    LeanProj(:final structure, :final index, :final target) => LeanProj(
      structure,
      index,
      go(target, d),
    ),
    _ => e,
  };
  return go(body, depth);
}

/// Whether [x] and [y] are the same Lean level, structurally (`LeanLevel`
/// has no `==`): `u` is not `v`, nor `u + 1`.
bool leanSameLevel(LeanLevel x, LeanLevel y) => switch ((x, y)) {
  (LeanLevelZero(), LeanLevelZero()) => true,
  (LeanLevelSucc(of: final p), LeanLevelSucc(of: final q)) => leanSameLevel(
    p,
    q,
  ),
  (
    LeanLevelMax(a: final a1, b: final b1),
    LeanLevelMax(a: final a2, b: final b2),
  ) ||
  (
    LeanLevelIMax(a: final a1, b: final b1),
    LeanLevelIMax(a: final a2, b: final b2),
  ) => leanSameLevel(a1, a2) && leanSameLevel(b1, b2),
  (LeanLevelParam(name: final p), LeanLevelParam(name: final q)) => p == q,
  _ => false,
};

/// [l] with each universe parameter in [subst] replaced by its level.
LeanLevel leanSubstLevel(LeanLevel l, Map<String, LeanLevel> subst) =>
    switch (l) {
      LeanLevelParam(:final name) => subst[name] ?? l,
      LeanLevelSucc(:final of) => LeanLevelSucc(leanSubstLevel(of, subst)),
      LeanLevelMax(:final a, :final b) => LeanLevelMax(
        leanSubstLevel(a, subst),
        leanSubstLevel(b, subst),
      ),
      LeanLevelIMax(:final a, :final b) => LeanLevelIMax(
        leanSubstLevel(a, subst),
        leanSubstLevel(b, subst),
      ),
      _ => l,
    };

/// [e] with each universe parameter in [subst] replaced, in its sorts and
/// constants' levels: a definition's value instantiated at the levels of
/// a use (`D.{u}` used as `D.{v}`). Since 0.72.0, for the importer's
/// instance-projection unfolding.
LeanExpr leanSubstLevels(LeanExpr e, Map<String, LeanLevel> subst) {
  if (subst.isEmpty) return e;
  LeanExpr go(LeanExpr x) => switch (x) {
    LeanSort(:final level) => LeanSort(leanSubstLevel(level, subst)),
    LeanConst(:final name, :final levels) => LeanConst(name, [
      for (final l in levels) leanSubstLevel(l, subst),
    ]),
    LeanApp(:final fn, :final arg) => LeanApp(go(fn), go(arg)),
    LeanLam(:final name, :final info, :final type, :final body) => LeanLam(
      name,
      info,
      go(type),
      go(body),
    ),
    LeanPi(:final name, :final info, :final type, :final body) => LeanPi(
      name,
      info,
      go(type),
      go(body),
    ),
    LeanLet(:final name, :final type, :final value, :final body) => LeanLet(
      name,
      go(type),
      go(value),
      go(body),
    ),
    LeanProj(:final structure, :final index, :final target) => LeanProj(
      structure,
      index,
      go(target),
    ),
    _ => x,
  };
  return go(e);
}

/// Whether [e] has the loose bound variable [index] (a reference to the
/// binder [index] levels out).
bool leanHasLooseBVar(LeanExpr e, int index) => switch (e) {
  LeanBVar(index: final i) => i == index,
  LeanApp(:final fn, :final arg) =>
    leanHasLooseBVar(fn, index) || leanHasLooseBVar(arg, index),
  LeanLam(:final type, :final body) || LeanPi(:final type, :final body) =>
    leanHasLooseBVar(type, index) || leanHasLooseBVar(body, index + 1),
  LeanLet(:final type, :final value, :final body) =>
    leanHasLooseBVar(type, index) ||
        leanHasLooseBVar(value, index) ||
        leanHasLooseBVar(body, index + 1),
  LeanProj(:final target) => leanHasLooseBVar(target, index),
  _ => false,
};

/// Whether [a] and [b] are the same Lean term, structurally (binder names
/// and information aside; `LeanExpr` has no `==`), levels included
/// ([leanSameLevel]). Since 0.72.0, for the importer's instance-projection
/// unfolding.
bool leanSameTerm(LeanExpr a, LeanExpr b) => switch ((a, b)) {
  (LeanBVar(index: final i), LeanBVar(index: final j)) => i == j,
  (LeanSort(level: final l), LeanSort(level: final m)) => leanSameLevel(l, m),
  (
    LeanConst(name: final m, levels: final k),
    LeanConst(name: final n, levels: final l),
  ) =>
    m == n &&
        k.length == l.length &&
        [for (var i = 0; i < k.length; i++) i]
            .every((i) => leanSameLevel(k[i], l[i])),
  (LeanApp(fn: final f, arg: final x), LeanApp(fn: final g, arg: final y)) =>
    leanSameTerm(f, g) && leanSameTerm(x, y),
  (
    LeanLam(type: final s, body: final t),
    LeanLam(type: final u, body: final v),
  ) ||
  (
    LeanPi(type: final s, body: final t),
    LeanPi(type: final u, body: final v),
  ) => leanSameTerm(s, u) && leanSameTerm(t, v),
  (LeanNatLit(value: final m), LeanNatLit(value: final n)) => m == n,
  (LeanStrLit(value: final m), LeanStrLit(value: final n)) => m == n,
  (
    LeanProj(structure: final s, index: final i, target: final x),
    LeanProj(structure: final t, index: final j, target: final y),
  ) =>
    s == t && i == j && leanSameTerm(x, y),
  _ => false,
};

/// [fn] applied to [args], β-reduced at its head: each leading `fun` takes
/// the next argument; what is left is applied. Since 0.72.0, for the
/// importer's instance-projection unfolding (`LeanToIr`).
LeanExpr leanBeta(LeanExpr fn, List<LeanExpr> args) {
  var f = fn;
  var i = 0;
  final taken = <LeanExpr>[];
  while (f is LeanLam && i < args.length) {
    taken.add(args[i++]);
    f = f.body;
  }
  f = leanInstantiate(f, taken);
  for (; i < args.length; i++) {
    f = LeanApp(f, args[i]);
  }
  return f;
}

/// [e] with every `(fun x => b) a` in it reduced to `b` at `a` (since
/// 0.150.0): what inlining a `match`'s constant leaves, its arms applied to
/// what they matched (`(fun _ : Unit => X) Unit.unit`, whose `Unit.unit` the
/// import need not have) and its motive to the value matched. For
/// `LeanToIr`'s inlining.
LeanExpr leanBetaWithin(LeanExpr e) {
  switch (e) {
    case LeanApp():
      final (head, args) = e.spine;
      if (head is LeanLam) return leanBetaWithin(leanBeta(head, args));
      return leanBeta(leanBetaWithin(head), [
        for (final a in args) leanBetaWithin(a),
      ]);
    case LeanLam(:final name, :final info, :final type, :final body):
      return LeanLam(name, info, leanBetaWithin(type), leanBetaWithin(body));
    case LeanPi(:final name, :final info, :final type, :final body):
      return LeanPi(name, info, leanBetaWithin(type), leanBetaWithin(body));
    case LeanLet(:final name, :final type, :final value, :final body):
      return LeanLet(
        name,
        leanBetaWithin(type),
        leanBetaWithin(value),
        leanBetaWithin(body),
      );
    case LeanProj(:final structure, :final index, :final target):
      return LeanProj(structure, index, leanBetaWithin(target));
    default:
      return e;
  }
}

/// 1-based line/0-based column source range of a declaration, as Lean
/// stores it.
@immutable
final class LeanRange {
  final int line;
  final int column;
  final int endLine;
  final int endColumn;

  const LeanRange(this.line, this.column, this.endLine, this.endColumn);
}

@immutable
final class LeanDecl {
  final String name;

  /// `theorem`, `definition`, `axiom`, `inductive`, …
  final String kind;
  final List<String> levelParams;
  final LeanExpr type;
  final LeanExpr? value;

  /// The Lean module defining it.
  final String? module;
  final LeanRange? range;

  /// A reducible definition (`abbrev`, since 0.65.0): instance search sees
  /// through it, so the importer keeps the Lean constant (a transparent
  /// extern) rather than declaring a ProofLang definition.
  final bool reducible;

  /// An irreducible definition (`@[irreducible]`, since 0.65.0): Lean's
  /// unifier does not unfold it, so neither may ProofLang's (its extern
  /// gets no unfolding).
  final bool irreducible;

  /// Instance-reducible (since 0.72.0): Lean unfolds it at instance
  /// transparency (a class projection at it reduces to its field), though
  /// it is no `@[reducible]` definition. Every instance is, but not only
  /// instances: `Nat.add` and a class's parent projections are too, so this
  /// does not say a constant is an instance.
  final bool instanceReducible;

  /// A definition that builds an instance of a class but is not registered
  /// as one (since 0.129.0, `IsSimpleOrder.linearOrder`): Lean's instance
  /// search does not find it, so a use of it is stated or refused, never
  /// left to search. False too where the exporter did not say (a
  /// certificate's constants).
  final bool unregisteredInstance;

  /// A structure's projection function (since 0.85.0, `PLift.down`): its
  /// constructor's Lean name, the structure's parameter count, and the
  /// field's index from 0. Null for any other constant, a class's
  /// projections included.
  final ({String constructor, int params, int field})? projection;

  /// The number of arguments a structure's constructor takes, its parameters
  /// and its fields (since 0.154.0). Null for any other constant, and for a
  /// class's constructor.
  final int? structureArguments;

  /// A structurally recursive definition's equation lemmas as the arms of
  /// a `match` over its parameters (since 0.88.0, `Nat.iterate`), which
  /// the importer gives its extern as a recursive unfolding. Null for any
  /// other constant, and without `--values`.
  final LeanEquations? equations;

  LeanDecl({
    required this.name,
    required this.kind,
    required List<String> levelParams,
    required this.type,
    this.value,
    this.module,
    this.range,
    this.reducible = false,
    this.irreducible = false,
    this.instanceReducible = false,
    this.unregisteredInstance = false,
    this.projection,
    this.structureArguments,
    this.equations,
  }) : levelParams = List.unmodifiable(levelParams);

  static LeanDecl fromJson(Map<String, Object?> j) {
    final r = j['range'] as Map?;
    final p = j['projection'] as Map?;
    final eqs = j['equations'] as Map?;
    return LeanDecl(
      equations: eqs == null
          ? null
          : LeanEquations(
              [for (final d in eqs['discriminants'] as List) d as int],
              [
                for (final a in (eqs['arms'] as List).cast<Map>())
                  (
                    vars: a['vars'] as int,
                    patterns: [
                      for (final p in a['patterns'] as List)
                        LeanExpr.fromJson(p),
                    ],
                    body: LeanExpr.fromJson(a['body']),
                  ),
              ],
            ),
      name: j['name'] as String,
      kind: j['kind'] as String,
      levelParams: [for (final l in j['levelParams'] as List) l as String],
      type: LeanExpr.fromJson(j['type']),
      value: j['value'] == null ? null : LeanExpr.fromJson(j['value']),
      module: j['module'] as String?,
      reducible: j['reducible'] == true,
      irreducible: j['irreducible'] == true,
      instanceReducible: j['instanceReducible'] == true,
      unregisteredInstance: j['unregisteredInstance'] == true,
      structureArguments: j['structureArguments'] as int?,
      projection: p == null
          ? null
          : (
              constructor: p['constructor'] as String,
              params: p['params'] as int,
              field: p['field'] as int,
            ),
      range: r == null
          ? null
          : LeanRange(
              r['line'] as int,
              r['column'] as int,
              r['endLine'] as int,
              r['endColumn'] as int,
            ),
    );
  }
}

/// A structurally recursive definition's equations as `match` arms (since
/// 0.88.0; `ProofLangExport.lean`'s `equationArms`). [discriminants] are
/// the parameters' positions (from 0) the match is on, ascending. Each
/// arm's patterns (one per discriminant) and body are closed, `λ params
/// vars, e`: the definition's parameters, then the arm's [vars] pattern
/// variables.
@immutable
final class LeanEquations {
  final List<int> discriminants;
  final List<({int vars, List<LeanExpr> patterns, LeanExpr body})> arms;

  LeanEquations(
    List<int> discriminants,
    List<({int vars, List<LeanExpr> patterns, LeanExpr body})> arms,
  ) : discriminants = List.unmodifiable(discriminants),
      arms = List.unmodifiable(arms);
}

/// One exporter run: the requested declarations and every constant their
/// types (and exported values) mention.
@immutable
final class LeanExport {
  static const supportedVersion = 1;

  final String module;
  final List<LeanDecl> declarations;
  final Map<String, LeanDecl> constants;

  LeanExport({
    required this.module,
    required List<LeanDecl> declarations,
    required Map<String, LeanDecl> constants,
  }) : declarations = List.unmodifiable(declarations),
       constants = Map.unmodifiable(constants);

  static LeanExport fromJson(Map<String, Object?> j) {
    if (j['version'] != supportedVersion) {
      throw FormatException(
        'unsupported exporter output version ${j['version']} '
        '(expected $supportedVersion)',
      );
    }
    final decls = [
      for (final d in j['declarations'] as List)
        LeanDecl.fromJson((d as Map).cast()),
    ];
    return LeanExport(
      module: j['module'] as String,
      declarations: decls,
      constants: {
        for (final c in j['constants'] as List)
          (c as Map)['name'] as String: LeanDecl.fromJson(c.cast()),
        // A requested declaration may be mentioned by another one.
        for (final d in decls) d.name: d,
      },
    );
  }
}
