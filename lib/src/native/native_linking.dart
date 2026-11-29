// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../kernel/kernel_check.dart';
import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_type_checker.dart';

/// `Eq.refl`, the case of a proof with no hypothesis.
final _eqRefl = KName.parse('Eq.refl');

/// Whether the certified definition [theirs] (Lean's compilation of a
/// ProofLang definition: `brecOn`, matchers, …) equals [native] (ProofLang's
/// own compilation of it, `native_elaborator.dart`) at every argument,
/// *proved* in [env] and checked by the kernel. Offline verification then
/// takes [theirs] to mean the ProofLang definition, as [native] does.
///
/// The proof is built from [native]'s shape, not searched for:
/// - a plain definition: `Eq.refl`, the two values being definitionally
///   equal;
/// - structural recursion (`T.rec … x` on a parameter `x`): `T.rec` into
///   `λ x, theirs … x … = native … x …`. Each constructor case is the
///   native case body, a function of the recursive results, applied by
///   `congr` to the induction hypotheses. Each step holds definitionally:
///   Lean's step, with its recursive calls replaced by those results, is
///   the native step.
///
/// The theorem is added to [env] under a fresh name ([freshName]). False
/// when the types differ, a universe parameter is involved, the kernel
/// rejects the proof, or the proof depends on an axiom outside
/// [allowedAxioms].
///
/// That last check is what makes the link sound against a hostile
/// certificate: the proof uses the certificate's `congr`, and a
/// certificate could declare its own `congr` as an *axiom* with a forged
/// statement (`f₁ a₁ + 1 = f₂ a₂`), letting a wrong step through. A
/// genuine theorem, whatever it states, is proved, so only axioms can
/// make the link false.
bool linkDefinitionByProof(
  KernelEnv env,
  DefinitionDecl theirs,
  DefinitionDecl native, {
  required Set<String> allowedAxioms,
}) {
  if (theirs.levelParams.isNotEmpty || native.levelParams.isNotEmpty) {
    return false;
  }
  final tc = TypeChecker(env);
  try {
    if (!tc.isDefEq(theirs.type, native.type)) return false;
    final built = _statementAndProof(tc, env, theirs, native);
    if (built == null) return false;
    final (statement, proof) = built;
    final theorem = TheoremDecl(
      freshName(env, '_prooflang.linked.${native.name}'),
      const [],
      statement,
      proof,
    );
    Kernel(env).add(theorem);
    return axiomsOf(env, theorem).every(allowedAxioms.contains);
  } on KernelError {
    return false;
  } on StackOverflowError {
    return false;
  }
}

/// [base], or `base_1`, `base_2`, … : the first name [env] does not
/// declare. For declarations the verifier adds to a certificate's
/// environment, which a certificate must not be able to pre-empt (a
/// clash would make the link fail obscurely).
KName freshName(KernelEnv env, String base) {
  var name = KName.parse(base);
  for (var i = 1; env[name] != null; i++) {
    name = KName.parse('${base}_$i');
  }
  return name;
}

/// The axioms [decl] depends on, transitively (through types, values,
/// constructors and recursor rules), by name. For
/// [linkDefinitionByProof]'s axiom check.
Set<String> axiomsOf(KernelEnv env, Decl decl) {
  final out = <String>{};
  final seenDecls = <KName>{};
  final seenTerms = <Expr>{};
  final decls = <Decl>[decl];
  void constants(Expr e) {
    final todo = [e];
    while (todo.isNotEmpty) {
      final x = todo.removeLast();
      if (!seenTerms.add(x)) continue;
      switch (x) {
        case Const(:final name):
          if (seenDecls.add(name)) {
            final d = env[name];
            if (d != null) decls.add(d);
          }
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
        case Proj(:final of):
          todo.add(of);
        default:
      }
    }
  }

  while (decls.isNotEmpty) {
    final d = decls.removeLast();
    if (d is AxiomDecl) out.add('${d.name}');
    constants(d.type);
    switch (d) {
      case DefinitionDecl(:final value) ||
          TheoremDecl(:final value) ||
          OpaqueDecl(:final value):
        constants(value);
      case RecursorDecl(:final rules):
        for (final r in rules) {
          constants(r.rhs);
        }
      case InductiveDecl(:final ctors):
        for (final c in ctors) {
          constants(Const(c, const []));
        }
      case ConstructorDecl(:final induct):
        constants(Const(induct, const []));
      default:
    }
  }
  return out;
}

/// `∀ xs, theirs xs = native xs` and its proof (see
/// [linkDefinitionByProof]), or null when [native] has no shape it
/// handles.
(Expr, Expr)? _statementAndProof(
  TypeChecker tc,
  KernelEnv env,
  DefinitionDecl theirs,
  DefinitionDecl native,
) {
  // The parameters, as locals, and the result type R.
  final xs = <FVar>[];
  var type = native.type;
  var value = native.value;
  while (true) {
    final w = tc.whnf(type);
    if (w is! Pi || value is! Lam) break;
    final x = tc.mkLocal(w.name, w.type);
    xs.add(x);
    type = instantiate1(w.body, x);
    value = instantiate1(value.body, x);
  }
  final result = type;
  final level = _levelOf(tc, result);
  Expr apply(KName f, List<Expr> args) => mkApp(Const(f, const []), args);
  Expr eqAt(List<Expr> args) => mkApp(Const(KNames.eq, [level]), [
    result,
    apply(theirs.name, args),
    apply(native.name, args),
  ]);
  final statement = tc.piOver(xs, eqAt(xs));

  final (head, args) = appSpine(value);
  final rec = head is Const ? env[head.name] : null;
  if (rec is! RecursorDecl) {
    // Not recursive: the values are definitionally equal.
    final refl = mkApp(Const(_eqRefl, [level]), [
      result,
      apply(native.name, xs),
    ]);
    return (statement, tc.lamOver(xs, refl));
  }
  // Structural recursion on one parameter, as native compilation writes
  // it: params, one motive, the minors, no indices, the major.
  if (rec.numMotives != 1 ||
      rec.numIndices != 0 ||
      args.length != rec.majorIndex + 1) {
    return null;
  }
  final major = args[rec.majorIndex];
  final m = xs.indexWhere((x) => identical(x, major));
  if (m < 0 || rec.all.length != 1) return null;
  final ind = env[rec.all.single];
  if (ind is! InductiveDecl) return null;
  final tyArgs = args.sublist(0, rec.numParams);
  final minors = args.sublist(
    rec.numParams + 1,
    rec.numParams + 1 + rec.numMinors,
  );
  List<Expr> at(Expr t) => [...xs.sublist(0, m), t, ...xs.sublist(m + 1)];

  // The motive: λ t, theirs xs[m := t] = native xs[m := t].
  final t = tc.mkLocal(KName.parse('t'), tc.localOf(xs[m]).type);
  final motive = tc.lamOver([t], eqAt(at(t)));

  final cases = <Expr>[];
  for (final (i, ctorName) in ind.ctors.indexed) {
    final ctor = env[ctorName];
    if (ctor is! ConstructorDecl) return null;
    // The constructor's fields, at the type's parameters.
    final recLevels = (head as Const).levels;
    final indLevels = rec.levelParams.length == ind.levelParams.length + 1
        ? recLevels.skip(1).toList()
        : recLevels;
    var ctorType = instantiateLevels(ctor.type, ctor.levelParams, indLevels);
    for (final p in tyArgs) {
      final w = tc.whnf(ctorType);
      if (w is! Pi) return null;
      ctorType = instantiate1(w.body, p);
    }
    final fields = <FVar>[];
    for (var f = 0; f < ctor.numFields; f++) {
      final w = tc.whnf(ctorType);
      if (w is! Pi) return null;
      final field = tc.mkLocal(w.name, w.type);
      fields.add(field);
      ctorType = instantiate1(w.body, field);
    }
    final recursive = [
      for (final field in fields)
        if (appSpine(tc.whnf(tc.localOf(field).type)).$1 case Const(:final name)
            when identical(name, ind.name))
          field,
    ];
    // The induction hypotheses: theirs xs[m := r] = native xs[m := r].
    final hyps = [
      for (final r in recursive) tc.mkLocal(KName.parse('ih'), eqAt(at(r))),
    ];
    // f = the native case body, a function of the recursive results;
    // congr applies it to both sides of each hypothesis in turn.
    final f = mkApp(minors[i], fields);
    Expr fx = f, fy = f;
    var proof = mkApp(Const(_eqRefl, [_sortOf(tc, f)]), [tc.infer(f), f]);
    for (final (q, r) in recursive.indexed) {
      final fnType = tc.whnf(tc.infer(fx));
      if (fnType is! Pi || fnType.body.hasLooseBVars) return null;
      final a = apply(theirs.name, at(r)), b = apply(native.name, at(r));
      proof = mkApp(
        Const(KName.parse('congr'), [level, _levelOf(tc, fnType.body)]),
        [result, fnType.body, fx, fy, a, b, proof, hyps[q]],
      );
      fx = App(fx, a);
      fy = App(fy, b);
    }
    cases.add(tc.lamOver([...fields, ...hyps], proof));
  }
  // Into Prop: the elimination level, if the recursor has one, is 0.
  final recConst = head as Const;
  final levels = rec.levelParams.length == ind.levelParams.length + 1
      ? [Level.zero, ...recConst.levels.skip(1)]
      : recConst.levels;
  final proof = mkApp(Const(rec.name, levels), [
    ...tyArgs,
    motive,
    ...cases,
    xs[m],
  ]);
  return (statement, tc.lamOver(xs, proof));
}

/// The level `u` of the type [type] (`type : Sort u`), for `Eq` and
/// `congr` in [_statementAndProof].
Level _levelOf(TypeChecker tc, Expr type) {
  final s = tc.whnf(tc.infer(type));
  if (s is! Sort) throw KernelError('not a type');
  return s.level;
}

/// The level of the sort of [e]'s type (`e : α : Sort u`), for `Eq.refl`
/// in [_statementAndProof].
Level _sortOf(TypeChecker tc, Expr e) => _levelOf(tc, tc.infer(e));
