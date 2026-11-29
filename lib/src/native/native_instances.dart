// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_name.dart';

/// Type-class instances, found without Lean's instance attributes (which
/// the kernel's environment does not carry), for the native elaborator
/// and tactics: a breadth-first search from the instances at hand
/// through the classes' *parent projections*.
///
/// - **Local instances**: the hypotheses whose type is a class applied to
///   arguments (`inst : Group G`), given by the caller.
/// - **Global instances** for a concrete type: the definitions of the
///   environment whose type is a class applied to closed arguments
///   (`Nat.instCommMonoid : CommMonoid ℕ`).
/// - **Parent projections**: the definitions `C.toD : {α} → [C α] → D α`
///   (`Group.toDivInvMonoid`, `MulOneClass.toMul`, …), by which an instance
///   of a class gives one of each class it extends.
///
/// The path found may differ from the one Lean's search takes; it is
/// definitionally equal, and nothing here is trusted: what uses it goes
/// to the kernel. Statements link to the Lean ones by semantic hash,
/// which leaves instances out.
final class NativeInstances {
  final KernelEnv env;

  NativeInstances._(this.env);

  /// The resolver of [env], shared: its indexes are built once per
  /// environment, not once per elaboration or tactic run.
  factory NativeInstances.of(KernelEnv env) =>
      _byEnvCache[env] ??= NativeInstances._(env);

  /// The resolver of each environment seen ([NativeInstances.of]), kept as
  /// long as the environment is.
  static final Expando<NativeInstances> _byEnvCache = Expando();

  /// The names of the parent projections of each class, by the class's
  /// name (`Group` → `Group.toDivInvMonoid`, …); [_project] reads each
  /// one's arity and the class it gives from its type. Built once from
  /// [env], lazily.
  late final Map<KName, List<KName>> _parentsCache = _indexParents();

  /// The global instances at closed arguments, by their first argument
  /// (`ℕ` → `Nat.instCommMonoid`, …): where a search at a concrete type
  /// starts. Built once from [env], lazily.
  late final Map<Expr, List<KName>> _globalsCache = _indexGlobals();

  /// An instance of [goal] (a class applied to its arguments, `Mul G`),
  /// from [locals] (each an instance and its type) and the global
  /// instances, through parent projections; null when none is found
  /// within [maxDepth] projections.
  Expr? resolve(Expr goal, List<(Expr, Expr)> locals, {int maxDepth = 8}) {
    final (target, targetArgs) = appSpine(goal);
    if (target is! Const) return null;
    // The frontier: (instance, its type), breadth first.
    var frontier = <(Expr, Expr)>[
      ...locals,
      for (final (inst, type) in _globalsAt(targetArgs)) (inst, type),
    ];
    final seen = <Expr>{};
    for (var depth = 0; depth <= maxDepth && frontier.isNotEmpty; depth++) {
      final next = <(Expr, Expr)>[];
      for (final (inst, type) in frontier) {
        if (!seen.add(type)) continue;
        final (head, args) = appSpine(type);
        if (head is! Const) continue;
        if (identical(head.name, target.name) && _sameArgs(args, targetArgs)) {
          return inst;
        }
        for (final p in _parentsCache[head.name] ?? const <KName>[]) {
          final step = _project(p, head, args, inst);
          if (step != null) next.add(step);
        }
      }
      frontier = next;
    }
    return null;
  }

  /// `p args inst` and its type (`D args'`), for the parent projection [p]
  /// of the class [head] (at its universe levels) applied to [args], or
  /// null when its shape does not fit.
  (Expr, Expr)? _project(KName p, Const head, List<Expr> args, Expr inst) {
    final d = env[p];
    if (d == null || d.levelParams.length != head.levels.length) return null;
    var type = instantiateLevels(d.type, d.levelParams, head.levels);
    final applied = <Expr>[];
    // The class's arguments, then the instance. They may be open (the
    // native elaborator's carrier is a variable of the statement's scope):
    // instantiated so, lifted past the binders they go under.
    for (final a in args) {
      if (type is! Pi) return null;
      applied.add(a);
      type = instantiate1Open(type.body, a);
    }
    if (type is! Pi || type.info != BinderInfo.instImplicit) return null;
    applied.add(inst);
    type = instantiate1Open(type.body, inst);
    return (mkApp(Const(p, head.levels), applied), type);
  }

  /// The global instances whose arguments are [args] (closed ones only:
  /// `CommMonoid ℕ`), each with its type.
  Iterable<(Expr, Expr)> _globalsAt(List<Expr> args) sync* {
    if (args.isEmpty || args.any((a) => a.hasFVar || a.hasLooseBVars)) {
      return;
    }
    for (final n in _globalsCache[args.first] ?? const <KName>[]) {
      final d = env[n]!;
      final (_, xs) = appSpine(d.type);
      if (_sameArgs(xs, args)) yield (Const(n, const []), d.type);
    }
  }

  static bool _sameArgs(List<Expr> a, List<Expr> b) {
    if (a.length != b.length) return false;
    for (var i = 0; i < a.length; i++) {
      if (a[i] != b[i]) return false;
    }
    return true;
  }

  /// The parent projections in [env]: definitions named `C.toD` whose
  /// type is `Π (class arguments…) [self : C …], D …`. For [_parentsCache].
  Map<KName, List<KName>> _indexParents() {
    final out = <KName, List<KName>>{};
    for (final d in env.decls) {
      if (d is! DefinitionDecl) continue;
      final last = d.name.toString().split('.').last;
      if (!last.startsWith('to') || last.length < 3) continue;
      // The binders before the instance, then the instance's class.
      var type = d.type;
      while (type is Pi && type.info != BinderInfo.instImplicit) {
        type = type.body;
      }
      if (type is! Pi) continue;
      final (cls, _) = appSpine(type.type);
      if (cls is! Const) continue;
      final (result, _) = appSpine(_codomain(type.body));
      if (result is! Const) continue;
      (out[cls.name] ??= []).add(d.name);
    }
    return out;
  }

  /// The global instances in [env]: definitions without binders, no
  /// universe parameters, whose type is a constant applied to closed
  /// arguments, the constant an inductive type (a class). For
  /// [_globalsCache].
  Map<Expr, List<KName>> _indexGlobals() {
    final out = <Expr, List<KName>>{};
    for (final d in env.decls) {
      if (d is! DefinitionDecl || d.levelParams.isNotEmpty) continue;
      final (cls, args) = appSpine(d.type);
      if (cls is! Const || args.isEmpty) continue;
      if (env[cls.name] is! InductiveDecl) continue;
      if (args.any((a) => a.hasLooseBVars || a.hasFVar)) continue;
      (out[args.first] ??= []).add(d.name);
    }
    return out;
  }

  /// [type] without its leading Πs.
  static Expr _codomain(Expr type) {
    while (type is Pi) {
      type = type.body;
    }
    return type;
  }
}
