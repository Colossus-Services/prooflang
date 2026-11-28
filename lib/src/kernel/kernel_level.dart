// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'kernel_name.dart';

/// A universe level (Lean's `Level`): `0`, `succ l`, `max a b`, `imax a b`
/// (0 when b is 0, else `max a b`: the level of a Π type), or a parameter.
///
/// Levels are compared structurally (cached hash), and *equivalently* by
/// [Level.isEquiv], which normalizes.
sealed class Level {
  const Level();

  static const Level zero = LZero();

  Level succ() => LSucc(this);

  @override
  bool operator ==(Object other);

  @override
  int get hashCode;

  /// [this] with the parameters [params] replaced by [values].
  Level instantiate(List<KName> params, List<Level> values) {
    if (params.isEmpty) return this;
    return switch (this) {
      LZero() => this,
      LSucc(:final of) => LSucc(of.instantiate(params, values)),
      LMax(:final a, :final b) => LMax(
        a.instantiate(params, values),
        b.instantiate(params, values),
      ),
      LIMax(:final a, :final b) => LIMax(
        a.instantiate(params, values),
        b.instantiate(params, values),
      ),
      LParam(:final name) => () {
        final i = params.indexOf(name);
        return i < 0 ? this : values[i];
      }(),
    };
  }

  /// Every parameter of [this] is in [declared].
  bool paramsWithin(List<KName> declared) => switch (this) {
    LZero() => true,
    LSucc(:final of) => of.paramsWithin(declared),
    LMax(:final a, :final b) || LIMax(:final a, :final b) =>
      a.paramsWithin(declared) && b.paramsWithin(declared),
    LParam(:final name) => declared.contains(name),
  };

  /// Whether [this] is 0 under every assignment of its parameters.
  bool get isZero => isEquiv(this, Level.zero);

  /// Whether [this] is never 0 (so `imax x this` is `max x this`).
  bool get isNeverZero => switch (this) {
    LZero() => false,
    LSucc() => true,
    LMax(:final a, :final b) => a.isNeverZero || b.isNeverZero,
    LIMax(:final b) => b.isNeverZero,
    LParam() => false,
  };

  /// Equality under every assignment of the parameters (see [_cases]).
  static bool isEquiv(Level a, Level b) {
    if (a == b) return true;
    return _cases([a, b], (n) => _sameNormal(n[0], n[1]));
  }

  /// `a ≥ b` under every assignment: the universe constraints of inductive
  /// types. In each case, every term of b must be dominated by a term of a
  /// (exact for `imax`-free levels: a parameter is unbounded, so only a term
  /// of the same parameter, or a constant against a constant, dominates).
  static bool geq(Level a, Level b) {
    if (a == b) return true;
    return _cases([
      a,
      b,
    ], (n) => n[1].every((t) => n[0].any((s) => _dominates(s, t))));
  }

  /// Whether [test] holds for the normal forms of [levels] in every case of
  /// the parameters that decide an `imax` (those under an `imax`'s right
  /// side): each is either 0, or `p' + 1` for a fresh p' ≥ 0. After that
  /// substitution no `imax` is ambiguous, and the `imax`-free normal form
  /// ([_norm]) is exact — so `imax u 0 ≡ 0`, `imax u (v + 1) ≡ max u (v + 1)`,
  /// while `imax u v` and `max u v` differ (at v = 0).
  static bool _cases(
    List<Level> levels,
    bool Function(List<List<_Term>>) test,
  ) {
    final deciding = <KName>{};
    for (final l in levels) {
      _imaxParams(l, false, deciding);
    }
    final params = deciding.toList();
    // 2^n cases; levels in real declarations have a handful of parameters.
    if (params.length > 12) return false;
    for (var mask = 0; mask < (1 << params.length); mask++) {
      final zero = <KName>{
        for (var i = 0; i < params.length; i++)
          if (mask & (1 << i) != 0) params[i],
      };
      final positive = {
        for (final p in params)
          if (!zero.contains(p)) p,
      };
      if (!test([for (final l in levels) _norm(l, zero, positive)])) {
        return false;
      }
    }
    return true;
  }

  @override
  String toString() => switch (this) {
    LZero() => '0',
    LSucc() => () {
      var n = 0;
      Level l = this;
      while (l is LSucc) {
        n++;
        l = l.of;
      }
      return l is LZero ? '$n' : '$l+$n';
    }(),
    LMax(:final a, :final b) => 'max($a, $b)',
    LIMax(:final a, :final b) => 'imax($a, $b)',
    LParam(:final name) => '$name',
  };
}

final class LZero extends Level {
  const LZero();

  @override
  bool operator ==(Object other) => other is LZero;

  @override
  int get hashCode => 17;
}

final class LSucc extends Level {
  final Level of;

  LSucc(this.of) : hashCode = Object.hash(1, of);

  @override
  final int hashCode;

  @override
  bool operator ==(Object other) =>
      identical(this, other) ||
      other is LSucc && other.hashCode == hashCode && other.of == of;
}

final class LMax extends Level {
  final Level a;
  final Level b;

  LMax(this.a, this.b) : hashCode = Object.hash(2, a, b);

  @override
  final int hashCode;

  @override
  bool operator ==(Object other) =>
      identical(this, other) ||
      other is LMax &&
          other.hashCode == hashCode &&
          other.a == a &&
          other.b == b;
}

final class LIMax extends Level {
  final Level a;
  final Level b;

  LIMax(this.a, this.b) : hashCode = Object.hash(3, a, b);

  @override
  final int hashCode;

  @override
  bool operator ==(Object other) =>
      identical(this, other) ||
      other is LIMax &&
          other.hashCode == hashCode &&
          other.a == a &&
          other.b == b;
}

final class LParam extends Level {
  final KName name;

  LParam(this.name);

  @override
  bool operator ==(Object other) =>
      other is LParam && identical(other.name, name);

  @override
  int get hashCode => identityHashCode(name);
}

/// One term of a normal form: `param + offset`, or just `offset` when
/// [param] is null.
typedef _Term = ({KName? param, int offset});

/// Collects into [out] the parameters occurring under some `imax`'s right
/// side ([underRight]) in [l]: the ones whose being 0 changes the level.
void _imaxParams(Level l, bool underRight, Set<KName> out) {
  switch (l) {
    case LZero():
      return;
    case LParam(:final name):
      if (underRight) out.add(name);
    case LSucc(:final of):
      _imaxParams(of, underRight, out);
    case LMax(:final a, :final b):
      _imaxParams(a, underRight, out);
      _imaxParams(b, underRight, out);
    case LIMax(:final a, :final b):
      _imaxParams(a, underRight, out);
      _imaxParams(b, true, out);
  }
}

/// The normal form of [l] — a `max` of `param + k` and `k` terms — in the
/// case where the parameters in [zero] are 0 and those in [positive] are
/// `p' + 1` (p' written as p). Every parameter under an `imax`'s right
/// side is in one of the two sets, so each `imax` is decided: its right
/// side is 0 exactly when all its terms are the constant 0.
List<_Term> _norm(Level l, Set<KName> zero, Set<KName> positive) {
  switch (l) {
    case LZero():
      return [(param: null, offset: 0)];
    case LParam(:final name):
      if (zero.contains(name)) return [(param: null, offset: 0)];
      return [(param: name, offset: positive.contains(name) ? 1 : 0)];
    case LSucc(:final of):
      return [
        for (final t in _norm(of, zero, positive))
          (param: t.param, offset: t.offset + 1),
      ];
    case LMax(:final a, :final b):
      return _simplify([
        ..._norm(a, zero, positive),
        ..._norm(b, zero, positive),
      ]);
    case LIMax(:final a, :final b):
      final nb = _norm(b, zero, positive);
      if (nb.every((t) => t.param == null && t.offset == 0)) {
        return [(param: null, offset: 0)];
      }
      return _simplify([..._norm(a, zero, positive), ...nb]);
  }
}

/// The canonical form of a `max` of terms: per parameter only its largest
/// offset; the constant only if no term has an offset at least as large
/// (`p + j ≥ j` for every p). Sorted, so equal functions give equal lists.
List<_Term> _simplify(List<_Term> terms) {
  final byParam = <KName, int>{};
  var constant = -1;
  for (final t in terms) {
    if (t.param == null) {
      if (t.offset > constant) constant = t.offset;
    } else {
      final o = byParam[t.param!];
      if (o == null || t.offset > o) byParam[t.param!] = t.offset;
    }
  }
  final out = <_Term>[
    for (final MapEntry(:key, :value) in byParam.entries)
      (param: key, offset: value),
  ];
  if (constant >= 0 && !out.any((t) => t.offset >= constant)) {
    out.add((param: null, offset: constant));
  }
  out.sort((x, y) {
    final px = x.param?.toString() ?? '', py = y.param?.toString() ?? '';
    final c = px.compareTo(py);
    return c != 0 ? c : x.offset.compareTo(y.offset);
  });
  return out;
}

bool _dominates(_Term s, _Term t) {
  if (s.param == t.param) return s.offset >= t.offset;
  if (t.param == null) return s.offset >= t.offset;
  return false;
}

bool _sameNormal(List<_Term> a, List<_Term> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i].param != b[i].param || a[i].offset != b[i].offset) return false;
  }
  return true;
}
