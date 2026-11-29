// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'kernel_env.dart';
import 'kernel_expr.dart';
import 'kernel_level.dart';
import 'kernel_name.dart';

/// Names the kernel gives a meaning to (Lean's kernel extensions): natural
/// number literals and their arithmetic, `Bool` results, quotients.
abstract final class KNames {
  static final nat = KName.parse('Nat');
  static final natZero = KName.parse('Nat.zero');
  static final natSucc = KName.parse('Nat.succ');
  static final string = KName.parse('String');
  static final boolTrue = KName.parse('Bool.true');
  static final boolFalse = KName.parse('Bool.false');
  static final eq = KName.parse('Eq');
  static final quot = KName.parse('Quot');
  static final quotMk = KName.parse('Quot.mk');
  static final quotLift = KName.parse('Quot.lift');
  static final quotInd = KName.parse('Quot.ind');

  /// The binary `Nat` operations the kernel computes on literals (as
  /// Lean's does with GMP); they must agree with their definitions, which
  /// Lean's kernel trusts too.
  static final natBinOps = {
    for (final n in [
      'add',
      'sub',
      'mul',
      'div',
      'mod',
      'gcd',
      'beq',
      'ble',
      'land',
      'lor',
      'xor',
      'shiftLeft',
      'shiftRight',
      'pow',
    ])
      KName.parse('Nat.$n'): n,
  };
  static final natLog2 = KName.parse('Nat.log2');
}

/// A local variable of the context: an [FVar]'s name, type and (for a
/// `let`) value.
final class LocalDecl {
  final KName name;
  final Expr type;
  final Expr? value;

  const LocalDecl(this.name, this.type, this.value);
}

/// Type inference, reduction and definitional equality over [env] (Lean
/// 4's `type_checker`), for one declaration at a time.
///
/// Checking is fuel-limited ([fuel]): every reduction step costs one, and
/// running out is a rejection — never an acceptance — so a pathological
/// certificate cannot hang verification.
final class TypeChecker {
  final KernelEnv env;

  /// Declarations visible while checking an inductive block before it is
  /// added (its own types and constructors).
  final Map<KName, Decl> pending;

  /// The level parameters in scope (the declaration's).
  final List<KName> levelParams;

  int fuel;

  TypeChecker(
    this.env, {
    this.levelParams = const [],
    this.pending = const {},
    this.fuel = 200000000,
  });

  /// Fresh ids for free variables, unique across checkers so that caches
  /// keyed by terms can never confuse two variables.
  static int _nextFVarId = 0;

  final Map<int, LocalDecl> _lctx = {};

  /// Inferred types, per mode (checked inference also validates).
  final Map<Expr, Expr> _inferCache = {};
  final Map<Expr, Expr> _inferOnlyCache = {};

  /// Results of [whnfCore] (full projections) and [whnf].
  final Map<Expr, Expr> _whnfCoreCache = {};
  final Map<Expr, Expr> _whnfCache = {};

  /// Pairs already found definitionally equal.
  final Set<(Expr, Expr)> _defEqCache = {};

  /// Pairs of applications with the same head definition whose arguments
  /// were found *not* definitionally equal in lazy δ-reduction
  /// ([_lazyDelta]): that shortcut is not tried again for them (Lean's
  /// kernel keeps the same failure cache). Sound: it only skips a
  /// shortcut, and unfolding still decides.
  final Set<(Expr, Expr)> _argsFailureCache = {};

  Decl? lookup(KName n) => pending[n] ?? env[n];

  Never fail(String message) => throw KernelError(message);

  void _burn() {
    if (--fuel < 0) fail('reduction limit exceeded');
  }

  // =================================================================
  // Locals

  FVar mkLocal(KName name, Expr type, {Expr? value}) {
    final v = FVar(_nextFVarId++);
    _lctx[v.id] = LocalDecl(name, type, value);
    return v;
  }

  LocalDecl localOf(FVar v) => _lctx[v.id] ?? fail('unknown free variable');

  /// Gives the local [v] the type [type] instead (its name and value
  /// kept), and forgets what was inferred under the old one. For an
  /// *untrusted* elaborator's own checker, whose metavariables fix a
  /// binder's type after the binder was made (the native tactics' `∀ d,
  /// d ∣ m → …`, `d`'s type found from `m`'s); the kernel itself never
  /// changes a local. What it builds is checked by a fresh checker anyway.
  void retypeLocal(FVar v, Expr type) {
    final d = localOf(v);
    _lctx[v.id] = LocalDecl(d.name, type, d.value);
    _inferCache.clear();
    _inferOnlyCache.clear();
    _whnfCoreCache.clear();
    _whnfCache.clear();
    _defEqCache.clear();
  }

  /// `Π (x₁ : T₁) … , body` over the locals [fvars] (innermost last).
  Expr piOver(List<FVar> fvars, Expr body) {
    var acc = body;
    for (var i = fvars.length - 1; i >= 0; i--) {
      final d = localOf(fvars[i]);
      acc = Pi(d.name, d.type, abstractFVars(acc, [fvars[i]]));
    }
    return acc;
  }

  /// `λ (x₁ : T₁) … , body` over [fvars].
  Expr lamOver(List<FVar> fvars, Expr body) {
    var acc = body;
    for (var i = fvars.length - 1; i >= 0; i--) {
      final d = localOf(fvars[i]);
      acc = Lam(d.name, d.type, abstractFVars(acc, [fvars[i]]));
    }
    return acc;
  }

  // =================================================================
  // Inference

  Expr infer(Expr e, {bool inferOnly = false}) {
    if (e.hasLooseBVars) fail('loose bound variable in a term');
    final cache = inferOnly ? _inferOnlyCache : _inferCache;
    final hit = cache[e];
    if (hit != null) return hit;
    // A checked type is also a valid infer-only answer.
    if (inferOnly) {
      final checked = _inferCache[e];
      if (checked != null) return checked;
    }
    final r = switch (e) {
      BVar() => fail('loose bound variable'),
      FVar() => localOf(e).type,
      Sort(:final level) => () {
        if (!inferOnly && !level.paramsWithin(levelParams)) {
          fail('undeclared universe parameter in $level');
        }
        return Sort(level.succ());
      }(),
      Const(:final name, :final levels) => _inferConst(name, levels, inferOnly),
      App() => _inferApp(e, inferOnly),
      Lam() => _inferLambda(e, inferOnly),
      Pi() => Sort(_inferPiLevel(e, inferOnly)),
      Let() => _inferLet(e, inferOnly),
      // A negative literal is no natural number (it would prove False).
      NatLit(:final value) =>
        value.isNegative
            ? fail('a negative natural number literal')
            : Const(KNames.nat, const []),
      StrLit() => Const(KNames.string, const []),
      Proj() => _inferProj(e, inferOnly),
    };
    cache[e] = r;
    return r;
  }

  Expr _inferConst(KName name, List<Level> levels, bool inferOnly) {
    final d = lookup(name) ?? fail('unknown constant $name');
    if (d.levelParams.length != levels.length) {
      fail('$name expects ${d.levelParams.length} universe levels');
    }
    if (!inferOnly) {
      for (final l in levels) {
        if (!l.paramsWithin(levelParams)) {
          fail('undeclared universe parameter in $l');
        }
      }
    }
    return instantiateLevels(d.type, d.levelParams, levels);
  }

  Expr _inferApp(Expr e, bool inferOnly) {
    final (head, args) = appSpine(e);
    var t = infer(head, inferOnly: inferOnly);
    if (inferOnly) {
      // Substitute arguments lazily, a whole run of Π binders at a time.
      final pending = <Expr>[];
      for (final a in args) {
        if (t is Pi) {
          pending.add(a);
          t = t.body;
        } else {
          t = instantiateRev(t, pending);
          pending.clear();
          final p = _ensurePi(t);
          pending.add(a);
          t = p.body;
        }
      }
      return instantiateRev(t, pending);
    }
    for (final a in args) {
      final p = _ensurePi(t);
      final at = infer(a);
      if (!isDefEq(at, p.type)) {
        fail('argument type mismatch in an application of ${_headName(head)}');
      }
      t = instantiate1(p.body, a);
    }
    return t;
  }

  String _headName(Expr h) => h is Const ? '${h.name}' : 'a term';

  Expr _inferLambda(Expr e, bool inferOnly) {
    final fvars = <FVar>[];
    var x = e;
    while (x is Lam) {
      final t = instantiateRev(x.type, fvars);
      if (!inferOnly) _ensureSortOf(t);
      fvars.add(mkLocal(x.name, t));
      x = x.body;
    }
    final bodyType = infer(instantiateRev(x, fvars), inferOnly: inferOnly);
    return piOver(fvars, bodyType);
  }

  Level _inferPiLevel(Expr e, bool inferOnly) {
    final fvars = <FVar>[];
    final levels = <Level>[];
    var x = e;
    while (x is Pi) {
      final t = instantiateRev(x.type, fvars);
      levels.add(_ensureSortOf(t, inferOnly: inferOnly));
      fvars.add(mkLocal(x.name, t));
      x = x.body;
    }
    var l = _ensureSortOf(instantiateRev(x, fvars), inferOnly: inferOnly);
    for (var i = levels.length - 1; i >= 0; i--) {
      l = LIMax(levels[i], l);
    }
    return l;
  }

  Expr _inferLet(Expr e, bool inferOnly) {
    final l = e as Let;
    if (!inferOnly) {
      _ensureSortOf(l.type);
      if (!isDefEq(infer(l.value), l.type)) fail('let value type mismatch');
    }
    final v = mkLocal(l.name, l.type, value: l.value);
    final t = infer(instantiate1(l.body, v), inferOnly: inferOnly);
    // The type may mention the let variable: substitute its value.
    return instantiate1(abstractFVars(t, [v]), l.value);
  }

  Expr _inferProj(Expr e, bool inferOnly) {
    final p = e as Proj;
    if (p.index < 0) fail('a negative projection index');
    final structType = whnf(infer(p.of, inferOnly: inferOnly));
    final (head, args) = appSpine(structType);
    if (head is! Const || !identical(head.name, p.struct)) {
      fail('projection of a value that is not a ${p.struct}');
    }
    final ind = lookup(p.struct);
    if (ind is! InductiveDecl ||
        ind.ctors.length != 1 ||
        ind.numIndices != 0 ||
        args.length != ind.numParams) {
      fail('${p.struct} is not a structure');
    }
    final ctor = lookup(ind.ctors.single) as ConstructorDecl;
    var t = instantiateLevels(ctor.type, ctor.levelParams, head.levels);
    for (var i = 0; i < ind.numParams; i++) {
      final pi = _ensurePi(t);
      t = instantiate1(pi.body, args[i]);
    }
    final isPropStruct = _isPropType(structType);
    for (var i = 0; i < p.index; i++) {
      final pi = _ensurePi(t);
      t = instantiate1(pi.body, Proj(p.struct, i, p.of));
    }
    final field = _ensurePi(t, what: 'field ${p.index} of ${p.struct}').type;
    // Data cannot be projected out of a proof.
    if (isPropStruct && !_isPropType(field)) {
      fail('projecting data out of a proposition (${p.struct})');
    }
    return field;
  }

  Pi _ensurePi(Expr t, {String what = 'a function'}) {
    if (t is Pi) return t;
    final w = whnf(t);
    if (w is Pi) return w;
    fail('expected $what type');
  }

  /// The level of the sort [t] is a type of (infers [t]'s type).
  Level _ensureSortOf(Expr t, {bool inferOnly = false}) {
    final s = infer(t, inferOnly: inferOnly);
    final w = s is Sort ? s : whnf(s);
    if (w is Sort) return w.level;
    fail('expected a type');
  }

  /// Whether [type] is a proposition (its sort is `Prop`). By level
  /// equivalence, not syntax: `P → Q` has sort `imax 0 0`, which is 0.
  bool _isPropType(Expr type) {
    final s = whnf(infer(type, inferOnly: true));
    if (s is! Sort) return false;
    final l = s.level;
    return l is LZero || (l is! LSucc && l.isZero);
  }

  /// Whether [e] is a proof.
  bool isProof(Expr e) => _isPropType(infer(e, inferOnly: true));

  // =================================================================
  // Reduction

  Expr whnfCore(Expr e, {bool cheapProj = false}) {
    switch (e) {
      case BVar() || Sort() || Pi() || Lam() || NatLit() || StrLit() || Const():
        return e;
      default:
    }
    if (!cheapProj) {
      final hit = _whnfCoreCache[e];
      if (hit != null) return hit;
    }
    _burn();
    final Expr r;
    switch (e) {
      case FVar():
        final v = localOf(e).value;
        r = v == null ? e : whnfCore(v, cheapProj: cheapProj);
      case Let(:final value, :final body):
        r = whnfCore(instantiate1(body, value), cheapProj: cheapProj);
      case App():
        final (f0, args) = appSpine(e);
        final f = whnfCore(f0, cheapProj: cheapProj);
        if (f is Lam) {
          var body = f as Expr;
          var i = 0;
          while (body is Lam && i < args.length) {
            body = body.body;
            i++;
          }
          r = whnfCore(
            mkApp(instantiateRev(body, args.sublist(0, i)), args.sublist(i)),
            cheapProj: cheapProj,
          );
        } else if (identical(f, f0)) {
          final red = _reduceRecursor(e);
          r = red == null ? e : whnfCore(red, cheapProj: cheapProj);
        } else {
          r = whnfCore(mkApp(f, args), cheapProj: cheapProj);
        }
      case Proj(:final index, :final of):
        final c = cheapProj ? whnfCore(of, cheapProj: true) : whnf(of);
        final f = _projField(c, index);
        r = f == null ? e : whnfCore(f, cheapProj: cheapProj);
      default:
        r = e;
    }
    if (!cheapProj) _whnfCoreCache[e] = r;
    return r;
  }

  Expr whnf(Expr e) {
    switch (e) {
      case BVar() || Sort() || Pi() || Lam() || NatLit() || StrLit():
        return e;
      default:
    }
    final hit = _whnfCache[e];
    if (hit != null) return hit;
    var t = e;
    while (true) {
      _burn();
      t = whnfCore(t);
      final n = _reduceNat(t);
      if (n != null) {
        t = n;
        break;
      }
      final u = _unfold(t);
      if (u == null) break;
      t = u;
    }
    _whnfCache[e] = t;
    return t;
  }

  /// The field [index] of a constructor application [c] (null otherwise).
  Expr? _projField(Expr c, int index) {
    final (head, args) = appSpine(c);
    if (head is! Const) return null;
    final d = lookup(head.name);
    if (d is! ConstructorDecl) return null;
    final i = d.numParams + index;
    return i < args.length ? args[i] : null;
  }

  /// A δ-unfoldable definition: definitions only (theorems and opaques are
  /// never unfolded; proof irrelevance makes theorems unnecessary to).
  DefinitionDecl? _delta(Expr e) {
    final h = appHead(e);
    if (h is! Const) return null;
    final d = lookup(h.name);
    if (d is DefinitionDecl && d.levelParams.length == h.levels.length) {
      return d;
    }
    return null;
  }

  /// One δ step at the head of [e], or null.
  Expr? _unfold(Expr e) {
    final d = _delta(e);
    if (d == null) return null;
    final (head, args) = appSpine(e);
    final v = instantiateLevels(d.value, d.levelParams, (head as Const).levels);
    return mkApp(v, args);
  }

  int _height(DefinitionDecl d) => switch (d.hints) {
    OpaqueHints() => 0,
    AbbrevHints() => 1 << 30,
    RegularHints(:final height) => height + 1,
  };

  // --- recursors and quotients ---

  Expr? _reduceRecursor(Expr e) {
    final h = appHead(e);
    if (h is! Const) return null;
    final d = lookup(h.name);
    if (d is RecursorDecl) return _reduceRec(d, h.levels, e);
    if (d is QuotDecl) return _reduceQuot(d, e);
    return null;
  }

  Expr? _reduceRec(RecursorDecl rec, List<Level> levels, Expr e) {
    final (_, args) = appSpine(e);
    final mi = rec.majorIndex;
    if (args.length <= mi) return null;
    var major = args[mi];
    if (rec.k) major = _toCtorWhenK(rec, major);
    major = whnf(major);
    if (major is NatLit) {
      major = _natLitToCtor(major);
    } else if (major is StrLit) {
      // String literal expansion is not supported: stuck (a rejection at
      // worst, never an acceptance).
      return null;
    } else {
      major = _toCtorWhenStructure(rec.majorInductive(), major);
    }
    final (mh, margs) = appSpine(major);
    if (mh is! Const) return null;
    RecursorRule? rule;
    for (final r in rec.rules) {
      if (identical(r.ctor, mh.name)) rule = r;
    }
    if (rule == null || margs.length < rule.numFields) return null;
    var rhs = instantiateLevels(rule.rhs, rec.levelParams, levels);
    rhs = mkApp(
      rhs,
      args.sublist(0, rec.numParams + rec.numMotives + rec.numMinors),
    );
    rhs = mkApp(rhs, margs.sublist(margs.length - rule.numFields));
    return mkApp(rhs, args.sublist(mi + 1));
  }

  /// For a K-like recursor, a major premise of the right type stands for
  /// the (only, field-less) constructor.
  Expr _toCtorWhenK(RecursorDecl rec, Expr major) {
    final t = whnf(infer(major, inferOnly: true));
    final (head, targs) = appSpine(t);
    if (head is! Const || !identical(head.name, rec.majorInductive())) {
      return major;
    }
    final ind = lookup(head.name);
    if (ind is! InductiveDecl || ind.ctors.length != 1) return major;
    if (targs.length < ind.numParams) return major;
    final c = mkApp(
      Const(ind.ctors.single, head.levels),
      targs.sublist(0, ind.numParams),
    );
    final ct = infer(c, inferOnly: true);
    return isDefEq(t, ct) ? c : major;
  }

  bool _structureLike(InductiveDecl d) =>
      d.ctors.length == 1 && d.numIndices == 0 && !d.isRec;

  /// Structure η for a recursor's major premise: `x` stands for
  /// `mk (x.1) … (x.n)` when x's type is a structure.
  Expr _toCtorWhenStructure(KName ind, Expr major) {
    final d = lookup(ind);
    if (d is! InductiveDecl || !_structureLike(d)) return major;
    final (mh, _) = appSpine(major);
    if (mh is Const && lookup(mh.name) is ConstructorDecl) return major;
    final t = whnf(infer(major, inferOnly: true));
    final (head, targs) = appSpine(t);
    if (head is! Const || !identical(head.name, ind)) return major;
    if (_isPropType(t)) return major;
    final ctor = lookup(d.ctors.single) as ConstructorDecl;
    return mkApp(Const(ctor.name, head.levels), [
      ...targs.sublist(0, d.numParams),
      for (var i = 0; i < ctor.numFields; i++) Proj(ind, i, major),
    ]);
  }

  Expr? _reduceQuot(QuotDecl q, Expr e) {
    final (int mkPos, int argPos) = switch (q.kind) {
      QuotKind.lift => (5, 3),
      QuotKind.ind => (4, 3),
      _ => (-1, -1),
    };
    if (mkPos < 0) return null;
    final (_, args) = appSpine(e);
    if (args.length <= mkPos) return null;
    final mk = whnf(args[mkPos]);
    final (mh, margs) = appSpine(mk);
    if (mh is! Const ||
        !identical(mh.name, KNames.quotMk) ||
        margs.length != 3) {
      return null;
    }
    // Only the checked built-in constructor reduces (an axiom that merely
    // has the name `Quot.mk` must not).
    final mkDecl = lookup(KNames.quotMk);
    if (mkDecl is! QuotDecl || mkDecl.kind != QuotKind.ctor) return null;
    return mkApp(App(args[argPos], margs[2]), args.sublist(mkPos + 1));
  }

  // --- natural number literals ---

  Expr _natLitToCtor(NatLit n) => n.value == BigInt.zero
      ? Const(KNames.natZero, const [])
      : App(Const(KNames.natSucc, const []), NatLit(n.value - BigInt.one));

  /// The literal value of [e] after whnf, if it is one (`Nat.zero` is 0).
  BigInt? _natValue(Expr e) {
    final w = whnf(e);
    if (w is NatLit) return w.value;
    if (w is Const && identical(w.name, KNames.natZero)) return BigInt.zero;
    return null;
  }

  /// Lean's kernel arithmetic on literals: `Nat.add 2 3` ⇝ `5`.
  Expr? _reduceNat(Expr e) {
    if (e is! App) return null;
    final (head, args) = appSpine(e);
    if (head is! Const || head.levels.isNotEmpty) return null;
    if (args.length == 1) {
      if (identical(head.name, KNames.natSucc)) {
        final v = _natValue(args[0]);
        return v == null ? null : NatLit(v + BigInt.one);
      }
      if (identical(head.name, KNames.natLog2) &&
          env.contains(KNames.natLog2)) {
        final v = _natValue(args[0]);
        return v == null
            ? null
            : NatLit(BigInt.from(v == BigInt.zero ? 0 : v.bitLength - 1));
      }
      return null;
    }
    if (args.length != 2) return null;
    final op = KNames.natBinOps[head.name];
    if (op == null || !env.contains(head.name)) return null;
    final a = _natValue(args[0]);
    if (a == null) return null;
    final b = _natValue(args[1]);
    if (b == null) return null;
    Expr boolean(bool v) =>
        Const(v ? KNames.boolTrue : KNames.boolFalse, const []);
    return switch (op) {
      'add' => NatLit(a + b),
      'sub' => NatLit(a > b ? a - b : BigInt.zero),
      'mul' => NatLit(a * b),
      'div' => NatLit(b == BigInt.zero ? BigInt.zero : a ~/ b),
      'mod' => NatLit(b == BigInt.zero ? a : a % b),
      'gcd' => NatLit(a.gcd(b)),
      'beq' => boolean(a == b),
      'ble' => boolean(a <= b),
      'land' => NatLit(a & b),
      'lor' => NatLit(a | b),
      'xor' => NatLit(a ^ b),
      'shiftLeft' => b > BigInt.from(1 << 24) ? null : NatLit(a << b.toInt()),
      'shiftRight' =>
        b > BigInt.from(1 << 24) ? NatLit(BigInt.zero) : NatLit(a >> b.toInt()),
      // As Lean's kernel: large exponents are left to the definition.
      'pow' => b > BigInt.from(1 << 24) ? null : NatLit(a.pow(b.toInt())),
      _ => null,
    };
  }

  // =================================================================
  // Definitional equality

  bool isDefEq(Expr t, Expr s) {
    if (identical(t, s) || t == s) return true;
    if (_defEqCache.contains((t, s))) return true;
    _burn();
    final r = _isDefEqCore(t, s);
    if (r) _defEqCache.add((t, s));
    return r;
  }

  bool? _quick(Expr t, Expr s) {
    if (t == s) return true;
    if (t is Lam && s is Lam || t is Pi && s is Pi) {
      return _isDefEqBinding(t, s);
    }
    if (t is Sort && s is Sort) return Level.isEquiv(t.level, s.level);
    return null;
  }

  bool _isDefEqBinding(Expr t, Expr s) {
    final fvars = <FVar>[];
    while (t is Lam && s is Lam || t is Pi && s is Pi) {
      final (tn, tt, tb) = t is Lam ? (t.name, t.type, t.body) : _pi(t);
      final (_, st, sb) = s is Lam ? (s.name, s.type, s.body) : _pi(s);
      final td = instantiateRev(tt, fvars);
      if (!(tt == st) && !isDefEq(td, instantiateRev(st, fvars))) {
        return false;
      }
      fvars.add(mkLocal(tn, td));
      t = tb;
      s = sb;
    }
    return isDefEq(instantiateRev(t, fvars), instantiateRev(s, fvars));
  }

  (KName, Expr, Expr) _pi(Expr e) {
    final p = e as Pi;
    return (p.name, p.type, p.body);
  }

  bool _isDefEqCore(Expr t, Expr s) {
    final q = _quick(t, s);
    if (q != null) return q;

    // Proof irrelevance: any two proofs of the same proposition are equal.
    final tType = infer(t, inferOnly: true);
    if (_isPropType(tType)) {
      return isDefEq(tType, infer(s, inferOnly: true));
    }

    var t1 = whnfCore(t, cheapProj: true);
    var s1 = whnfCore(s, cheapProj: true);
    if (!identical(t1, t) || !identical(s1, s)) {
      final q1 = _quick(t1, s1);
      if (q1 != null) return q1;
    }

    final lazy = _lazyDelta(t1, s1);
    if (lazy.$1 != null) return lazy.$1!;
    t1 = lazy.$2;
    s1 = lazy.$3;

    if (t1 is Const && s1 is Const && identical(t1.name, s1.name)) {
      if (_levelsEquiv(t1.levels, s1.levels)) return true;
    }
    if (t1 is FVar && s1 is FVar && t1.id == s1.id) return true;
    if (t1 is Proj && s1 is Proj && t1.index == s1.index) {
      if (_lazyDeltaProjEq(t1, s1)) return true;
    }

    // Full projection reduction, then the remaining rules.
    final t2 = whnfCore(t1), s2 = whnfCore(s1);
    if (!identical(t2, t1) || !identical(s2, s1)) return isDefEq(t2, s2);

    if (_isDefEqApp(t1, s1)) return true;
    if (_tryEta(t1, s1) || _tryEta(s1, t1)) return true;
    if (_tryEtaStruct(t1, s1) || _tryEtaStruct(s1, t1)) return true;
    if (_isDefEqUnitLike(t1, s1)) return true;
    return false;
  }

  bool _lazyDeltaProjEq(Proj t, Proj s) => isDefEq(t.of, s.of);

  bool _levelsEquiv(List<Level> a, List<Level> b) {
    if (a.length != b.length) return false;
    for (var i = 0; i < a.length; i++) {
      if (!Level.isEquiv(a[i], b[i])) return false;
    }
    return true;
  }

  /// Lazy δ-reduction: unfold the side whose head definition is "higher"
  /// (defined later), and both when equal, comparing arguments first when
  /// the heads are the same constant. Returns a decision, or the pair it
  /// got stuck on.
  (bool?, Expr, Expr) _lazyDelta(Expr t, Expr s) {
    while (true) {
      _burn();
      // Literals against `Nat.succ`/`Nat.zero` forms.
      final nl = _natLitEq(t, s);
      if (nl != null) return (nl, t, s);
      final rt = _reduceNat(t), rs = _reduceNat(s);
      if (rt != null || rs != null) {
        return (isDefEq(rt ?? t, rs ?? s), t, s);
      }
      final dt = _delta(t), ds = _delta(s);
      if (dt == null && ds == null) return (null, t, s);
      if (dt != null && ds == null) {
        t = whnfCore(_unfold(t)!, cheapProj: true);
      } else if (dt == null && ds != null) {
        s = whnfCore(_unfold(s)!, cheapProj: true);
      } else {
        final ht = _height(dt!), hs = _height(ds!);
        if (ht > hs) {
          t = whnfCore(_unfold(t)!, cheapProj: true);
        } else if (hs > ht) {
          s = whnfCore(_unfold(s)!, cheapProj: true);
        } else {
          // Same head: try the arguments before unfolding, unless that
          // already failed for this pair (as Lean's kernel does: without
          // the cache, the same failing comparison is retried at every
          // level of a deep unfolding — exponential on `Rat.normalize`).
          if (t is App &&
              s is App &&
              identical(dt, ds) &&
              _sameHeadLevels(t, s) &&
              !_argsFailureCache.contains((t, s))) {
            if (_argsDefEq(t, s)) return (true, t, s);
            _argsFailureCache.add((t, s));
          }
          t = whnfCore(_unfold(t)!, cheapProj: true);
          s = whnfCore(_unfold(s)!, cheapProj: true);
        }
      }
      final q = _quick(t, s);
      if (q != null) return (q, t, s);
    }
  }

  bool _sameHeadLevels(Expr t, Expr s) {
    final a = appHead(t) as Const, b = appHead(s) as Const;
    return _levelsEquiv(a.levels, b.levels);
  }

  bool _argsDefEq(Expr t, Expr s) {
    final (_, ta) = appSpine(t);
    final (_, sa) = appSpine(s);
    if (ta.length != sa.length) return false;
    for (var i = 0; i < ta.length; i++) {
      if (!isDefEq(ta[i], sa[i])) return false;
    }
    return true;
  }

  /// A literal against a constructor form, compared part by part:
  /// `n ≡ Nat.succ x` iff n > 0 and `n - 1 ≡ x`; `n ≡ Nat.zero` iff n = 0.
  /// (Rewriting the literal as `Nat.succ (n - 1)` instead would loop:
  /// literal arithmetic folds that straight back into `n`.)
  bool? _natLitEq(Expr t, Expr s) {
    bool? against(NatLit n, Expr e) {
      if (e is Const && identical(e.name, KNames.natZero)) {
        return n.value == BigInt.zero;
      }
      if (e is App &&
          e.fn is Const &&
          identical((e.fn as Const).name, KNames.natSucc)) {
        if (n.value == BigInt.zero) return false;
        return isDefEq(NatLit(n.value - BigInt.one), e.arg);
      }
      return null;
    }

    if (t is NatLit) return against(t, s);
    if (s is NatLit) return against(s, t);
    return null;
  }

  bool _isDefEqApp(Expr t, Expr s) {
    if (t is! App || s is! App) return false;
    final (th, ta) = appSpine(t);
    final (sh, sa) = appSpine(s);
    if (ta.length != sa.length || !isDefEq(th, sh)) return false;
    for (var i = 0; i < ta.length; i++) {
      if (!isDefEq(ta[i], sa[i])) return false;
    }
    return true;
  }

  /// η: `λ x, f x` against `f`.
  bool _tryEta(Expr t, Expr s) {
    if (t is! Lam || s is Lam) return false;
    final st = whnf(infer(s, inferOnly: true));
    if (st is! Pi) return false;
    return isDefEq(t, Lam(st.name, st.type, App(s, BVar(0))));
  }

  /// Structure η: `mk a₁ … aₙ` against `x` when each aᵢ is `x.i`.
  bool _tryEtaStruct(Expr t, Expr s) {
    final (sh, sargs) = appSpine(s);
    if (sh is! Const) return false;
    final c = lookup(sh.name);
    if (c is! ConstructorDecl) return false;
    final ind = lookup(c.induct);
    if (ind is! InductiveDecl || !_structureLike(ind)) return false;
    if (sargs.length != c.numParams + c.numFields) return false;
    if (!isDefEq(infer(t, inferOnly: true), infer(s, inferOnly: true))) {
      return false;
    }
    for (var i = 0; i < c.numFields; i++) {
      if (!isDefEq(Proj(c.induct, i, t), sargs[c.numParams + i])) return false;
    }
    return true;
  }

  /// Values of a type with one field-less constructor are all equal.
  bool _isDefEqUnitLike(Expr t, Expr s) {
    final tt = whnf(infer(t, inferOnly: true));
    final (head, _) = appSpine(tt);
    if (head is! Const) return false;
    final d = lookup(head.name);
    if (d is! InductiveDecl || d.ctors.length != 1 || d.numIndices != 0) {
      return false;
    }
    final c = lookup(d.ctors.single);
    if (c is! ConstructorDecl || c.numFields != 0) return false;
    return isDefEq(tt, infer(s, inferOnly: true));
  }
}
