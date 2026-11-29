// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'kernel_level.dart';
import 'kernel_name.dart';

/// Binder annotations. They guide elaboration only: the kernel ignores
/// them, and expression equality does too.
enum BinderInfo { defaultInfo, implicit, strictImplicit, instImplicit }

/// A kernel term (Lean's `Expr`, without metavariables and metadata).
///
/// Bound variables are de Bruijn indices; while the checker works under a
/// binder it replaces the variable by a [FVar] (locally nameless). Each
/// node caches, computed once at construction:
/// - [hashCode] (structural, ignoring binder names and infos);
/// - [looseBVarRange]: 1 + the largest loose bound variable (0 = closed);
/// - [hasFVar], [hasLevelParam]: whether instantiation can change it.
sealed class Expr {
  @override
  final int hashCode;
  final int looseBVarRange;
  final bool hasFVar;
  final bool hasLevelParam;

  const Expr(
    this.hashCode,
    this.looseBVarRange,
    this.hasFVar,
    this.hasLevelParam,
  );

  bool get hasLooseBVars => looseBVarRange > 0;

  /// Structural equality up to binder names and infos (α-equivalence on
  /// de Bruijn terms). Iterative along application spines, the common deep
  /// shape.
  @override
  bool operator ==(Object other) {
    if (identical(this, other)) return true;
    if (other is! Expr || other.hashCode != hashCode) return false;
    return _eq(this, other);
  }
}

bool _eq(Expr a, Expr b) {
  while (true) {
    if (identical(a, b)) return true;
    if (a.hashCode != b.hashCode) return false;
    switch ((a, b)) {
      case (App(fn: final f1, arg: final a1), App(fn: final f2, arg: final a2)):
        if (!(a1 == a2)) return false;
        a = f1;
        b = f2;
        continue;
      case (BVar(index: final i), BVar(index: final j)):
        return i == j;
      case (FVar(id: final i), FVar(id: final j)):
        return i == j;
      case (Sort(level: final l), Sort(level: final m)):
        return l == m;
      case (
        Const(name: final n, levels: final ls),
        Const(name: final m, levels: final ms),
      ):
        if (!identical(n, m) || ls.length != ms.length) return false;
        for (var i = 0; i < ls.length; i++) {
          if (ls[i] != ms[i]) return false;
        }
        return true;
      case (
            Lam(type: final t1, body: final b1),
            Lam(type: final t2, body: final b2),
          ) ||
          (
            Pi(type: final t1, body: final b1),
            Pi(type: final t2, body: final b2),
          ):
        if (!(t1 == t2)) return false;
        a = b1;
        b = b2;
        continue;
      case (
        Let(type: final t1, value: final v1, body: final b1),
        Let(type: final t2, value: final v2, body: final b2),
      ):
        if (!(t1 == t2) || !(v1 == v2)) return false;
        a = b1;
        b = b2;
        continue;
      case (NatLit(value: final x), NatLit(value: final y)):
        return x == y;
      case (StrLit(value: final x), StrLit(value: final y)):
        return x == y;
      case (
        Proj(struct: final s1, index: final i1, of: final e1),
        Proj(struct: final s2, index: final i2, of: final e2),
      ):
        if (!identical(s1, s2) || i1 != i2) return false;
        a = e1;
        b = e2;
        continue;
      default:
        return false;
    }
  }
}

int _max(int a, int b) => a > b ? a : b;

final class BVar extends Expr {
  final int index;

  BVar(this.index) : super(Object.hash(1, index), index + 1, false, false);
}

/// A local variable of the checker's context, by unique [id].
final class FVar extends Expr {
  final int id;

  FVar(this.id) : super(Object.hash(2, id), 0, true, false);
}

final class Sort extends Expr {
  final Level level;

  Sort(this.level)
    : super(Object.hash(3, level), 0, false, _levelHasParam(level));
}

bool _levelHasParam(Level l) => switch (l) {
  LZero() => false,
  LParam() => true,
  LSucc(:final of) => _levelHasParam(of),
  LMax(:final a, :final b) ||
  LIMax(:final a, :final b) => _levelHasParam(a) || _levelHasParam(b),
};

final class Const extends Expr {
  final KName name;
  final List<Level> levels;

  Const(this.name, this.levels)
    : super(
        Object.hash(4, identityHashCode(name), Object.hashAll(levels)),
        0,
        false,
        levels.any(_levelHasParam),
      );
}

final class App extends Expr {
  final Expr fn;
  final Expr arg;

  App(this.fn, this.arg)
    : super(
        Object.hash(5, fn.hashCode, arg.hashCode),
        _max(fn.looseBVarRange, arg.looseBVarRange),
        fn.hasFVar || arg.hasFVar,
        fn.hasLevelParam || arg.hasLevelParam,
      );
}

final class Lam extends Expr {
  final KName name;
  final Expr type;
  final Expr body;
  final BinderInfo info;

  Lam(this.name, this.type, this.body, [this.info = BinderInfo.defaultInfo])
    : super(
        Object.hash(6, type.hashCode, body.hashCode),
        _max(type.looseBVarRange, body.looseBVarRange - 1),
        type.hasFVar || body.hasFVar,
        type.hasLevelParam || body.hasLevelParam,
      );
}

final class Pi extends Expr {
  final KName name;
  final Expr type;
  final Expr body;
  final BinderInfo info;

  Pi(this.name, this.type, this.body, [this.info = BinderInfo.defaultInfo])
    : super(
        Object.hash(7, type.hashCode, body.hashCode),
        _max(type.looseBVarRange, body.looseBVarRange - 1),
        type.hasFVar || body.hasFVar,
        type.hasLevelParam || body.hasLevelParam,
      );
}

final class Let extends Expr {
  final KName name;
  final Expr type;
  final Expr value;
  final Expr body;

  Let(this.name, this.type, this.value, this.body)
    : super(
        Object.hash(8, type.hashCode, value.hashCode, body.hashCode),
        _max(
          _max(type.looseBVarRange, value.looseBVarRange),
          body.looseBVarRange - 1,
        ),
        type.hasFVar || value.hasFVar || body.hasFVar,
        type.hasLevelParam || value.hasLevelParam || body.hasLevelParam,
      );
}

final class NatLit extends Expr {
  final BigInt value;

  NatLit(this.value) : super(Object.hash(9, value), 0, false, false);
}

final class StrLit extends Expr {
  final String value;

  StrLit(this.value) : super(Object.hash(10, value), 0, false, false);
}

/// The [index]-th field of [of], a value of the structure [struct].
final class Proj extends Expr {
  final KName struct;
  final int index;
  final Expr of;

  Proj(this.struct, this.index, this.of)
    : super(
        Object.hash(11, identityHashCode(struct), index, of.hashCode),
        of.looseBVarRange,
        of.hasFVar,
        of.hasLevelParam,
      );
}

// ===================================================================
// Operations

/// The head and arguments of an application spine `f a₁ … aₙ`.
(Expr, List<Expr>) appSpine(Expr e) {
  final args = <Expr>[];
  while (e is App) {
    args.add(e.arg);
    e = e.fn;
  }
  return (e, args.reversed.toList());
}

Expr appHead(Expr e) {
  while (e is App) {
    e = e.fn;
  }
  return e;
}

int appArgCount(Expr e) {
  var n = 0;
  while (e is App) {
    n++;
    e = e.fn;
  }
  return n;
}

Expr mkApp(Expr f, Iterable<Expr> args) {
  for (final a in args) {
    f = App(f, a);
  }
  return f;
}

/// Replaces the loose bound variables 0…n-1 of [e] by [subst] *reversed*:
/// `bvar i` becomes `subst[n - 1 - i]`, so for `λ x y, b` applied to
/// `a₁ a₂`, `instantiateRev(b, [a₁, a₂])` is the β-reduct. Looser variables
/// are lowered by n. [subst] must have no loose bound variables (the
/// checker only ever substitutes closed terms).
Expr instantiateRev(Expr e, List<Expr> subst) {
  if (subst.isEmpty || !e.hasLooseBVars) return e;
  final n = subst.length;
  final cache = <(Expr, int), Expr>{};
  Expr go(Expr x, int depth) {
    if (x.looseBVarRange <= depth) return x;
    final key = (x, depth);
    final hit = cache[key];
    if (hit != null) return hit;
    final Expr r = switch (x) {
      BVar(:final index) =>
        index < depth
            ? x
            : index - depth < n
            ? subst[n - 1 - (index - depth)]
            : BVar(index - n),
      App(:final fn, :final arg) => App(go(fn, depth), go(arg, depth)),
      Lam(:final name, :final type, :final body, :final info) => Lam(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      Pi(:final name, :final type, :final body, :final info) => Pi(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      Let(:final name, :final type, :final value, :final body) => Let(
        name,
        go(type, depth),
        go(value, depth),
        go(body, depth + 1),
      ),
      Proj(:final struct, :final index, :final of) => Proj(
        struct,
        index,
        go(of, depth),
      ),
      _ => x,
    };
    cache[key] = r;
    return r;
  }

  return go(e, 0);
}

/// [e] with its loose bound variables at or above [cutoff] raised by [n]:
/// what a term needs when a binder is inserted above it (an implication
/// `P → Q`, which has no binder in ProofLang IR, becomes a Π here).
Expr liftLooseBVars(Expr e, int n, [int cutoff = 0]) {
  if (n == 0 || e.looseBVarRange <= cutoff) return e;
  return switch (e) {
    BVar(:final index) => index >= cutoff ? BVar(index + n) : e,
    App(:final fn, :final arg) => App(
      liftLooseBVars(fn, n, cutoff),
      liftLooseBVars(arg, n, cutoff),
    ),
    Lam(:final name, :final type, :final body, :final info) => Lam(
      name,
      liftLooseBVars(type, n, cutoff),
      liftLooseBVars(body, n, cutoff + 1),
      info,
    ),
    Pi(:final name, :final type, :final body, :final info) => Pi(
      name,
      liftLooseBVars(type, n, cutoff),
      liftLooseBVars(body, n, cutoff + 1),
      info,
    ),
    Let(:final name, :final type, :final value, :final body) => Let(
      name,
      liftLooseBVars(type, n, cutoff),
      liftLooseBVars(value, n, cutoff),
      liftLooseBVars(body, n, cutoff + 1),
    ),
    Proj(:final struct, :final index, :final of) => Proj(
      struct,
      index,
      liftLooseBVars(of, n, cutoff),
    ),
    _ => e,
  };
}

/// `instantiateRev(body, [v])`: the body of a binder with its variable
/// replaced by [v].
Expr instantiate1(Expr body, Expr v) => instantiateRev(body, [v]);

/// [body] (under one binder) with its bound variable 0 replaced by
/// [value], which, unlike [instantiate1]'s, may have loose bound variables
/// of its own: [value] is lifted past each binder it goes under. Not used
/// by the kernel (which only substitutes closed terms); for the untrusted
/// native elaborator and tactics, which reduce redexes and instantiate
/// binders inside open terms (`motive m` under an eliminator's `∀ m`, an
/// instance projection at a carrier from the statement's scope).
Expr instantiate1Open(Expr body, Expr value) {
  if (!value.hasLooseBVars) return instantiate1(body, value);
  Expr go(Expr x, int depth) {
    if (x.looseBVarRange <= depth) return x;
    return switch (x) {
      BVar(:final index) =>
        index < depth
            ? x
            : index == depth
            ? liftLooseBVars(value, depth)
            : BVar(index - 1),
      App(:final fn, :final arg) => App(go(fn, depth), go(arg, depth)),
      Lam(:final name, :final type, :final body, :final info) => Lam(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      Pi(:final name, :final type, :final body, :final info) => Pi(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      Let(:final name, :final type, :final value, :final body) => Let(
        name,
        go(type, depth),
        go(value, depth),
        go(body, depth + 1),
      ),
      Proj(:final struct, :final index, :final of) => Proj(
        struct,
        index,
        go(of, depth),
      ),
      _ => x,
    };
  }

  return go(body, 0);
}

/// Replaces the free variables [fvars] of [e] by bound variables, the last
/// one becoming `bvar 0` (so `Pi`/`Lam` binders can be wrapped around the
/// result in order).
Expr abstractFVars(Expr e, List<FVar> fvars) {
  if (fvars.isEmpty || !e.hasFVar) return e;
  final n = fvars.length;
  final index = {for (var i = 0; i < n; i++) fvars[i].id: i};
  final cache = <(Expr, int), Expr>{};
  Expr go(Expr x, int depth) {
    if (!x.hasFVar) return x;
    final key = (x, depth);
    final hit = cache[key];
    if (hit != null) return hit;
    final Expr r = switch (x) {
      FVar(:final id) => switch (index[id]) {
        final i? => BVar(depth + n - 1 - i),
        null => x,
      },
      App(:final fn, :final arg) => App(go(fn, depth), go(arg, depth)),
      Lam(:final name, :final type, :final body, :final info) => Lam(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      Pi(:final name, :final type, :final body, :final info) => Pi(
        name,
        go(type, depth),
        go(body, depth + 1),
        info,
      ),
      Let(:final name, :final type, :final value, :final body) => Let(
        name,
        go(type, depth),
        go(value, depth),
        go(body, depth + 1),
      ),
      Proj(:final struct, :final index, :final of) => Proj(
        struct,
        index,
        go(of, depth),
      ),
      _ => x,
    };
    cache[key] = r;
    return r;
  }

  return go(e, 0);
}

/// [e] with its level parameters [params] replaced by [levels].
Expr instantiateLevels(Expr e, List<KName> params, List<Level> levels) {
  if (params.isEmpty || !e.hasLevelParam) return e;
  final cache = <Expr, Expr>{};
  Expr go(Expr x) {
    if (!x.hasLevelParam) return x;
    final hit = cache[x];
    if (hit != null) return hit;
    final Expr r = switch (x) {
      Sort(:final level) => Sort(level.instantiate(params, levels)),
      Const(:final name, levels: final ls) => Const(name, [
        for (final l in ls) l.instantiate(params, levels),
      ]),
      App(:final fn, :final arg) => App(go(fn), go(arg)),
      Lam(:final name, :final type, :final body, :final info) => Lam(
        name,
        go(type),
        go(body),
        info,
      ),
      Pi(:final name, :final type, :final body, :final info) => Pi(
        name,
        go(type),
        go(body),
        info,
      ),
      Let(:final name, :final type, :final value, :final body) => Let(
        name,
        go(type),
        go(value),
        go(body),
      ),
      Proj(:final struct, :final index, :final of) => Proj(
        struct,
        index,
        go(of),
      ),
      _ => x,
    };
    cache[x] = r;
    return r;
  }

  return go(e);
}

/// Whether [e] mentions the constant [name] (positivity, recursor checks).
bool mentionsConst(Expr e, KName name) {
  final seen = <Expr>{};
  bool go(Expr x) {
    if (!seen.add(x)) return false;
    return switch (x) {
      Const(name: final n) => identical(n, name),
      App(:final fn, :final arg) => go(fn) || go(arg),
      Lam(:final type, :final body) ||
      Pi(:final type, :final body) => go(type) || go(body),
      Let(:final type, :final value, :final body) =>
        go(type) || go(value) || go(body),
      Proj(:final of) => go(of),
      _ => false,
    };
  }

  return go(e);
}

/// Every level of [e] has its parameters in [declared].
bool levelParamsWithin(Expr e, List<KName> declared) {
  if (!e.hasLevelParam) return true;
  final seen = <Expr>{};
  bool go(Expr x) {
    if (!x.hasLevelParam || !seen.add(x)) return true;
    return switch (x) {
      Sort(:final level) => level.paramsWithin(declared),
      Const(:final levels) => levels.every((l) => l.paramsWithin(declared)),
      App(:final fn, :final arg) => go(fn) && go(arg),
      Lam(:final type, :final body) ||
      Pi(:final type, :final body) => go(type) && go(body),
      Let(:final type, :final value, :final body) =>
        go(type) && go(value) && go(body),
      Proj(:final of) => go(of),
      _ => true,
    };
  }

  return go(e);
}
