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

/// `funext`, for a reflexive field's case (since 0.49.0): its hypothesis
/// `∀ y, theirs (f y) = native (f y)` as an equation of the functions. A
/// certificate's own (an axiom, forged) fails [linkDefinitionByProof]'s
/// axiom check, as its `congr` would.
final _funext = KName.parse('funext');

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
///   the native step. On an indexed family (since 0.48.0: `x : Vec α n`,
///   `n` a parameter too), the motive generalizes the indices as well,
///   and each case and hypothesis takes its constructor's or field's.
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

/// Whether each certified definition of [theirs] (Lean's compilation of a
/// `mutual definition` group: `brecOn` over the block) equals the native
/// compilation at the same position of [natives] at every argument (since
/// 0.53.0), *proved* in [env] as [linkDefinitionByProof] proves one
/// definition: the block recursor into `λ t, theirsₖ t = nativeₖ t` per
/// motive (a type of the block, or since 0.56.0 a nested occurrence,
/// `Seq Rose`), each constructor case the native minor premise applied by
/// `congr` to the hypotheses (a field of a motive's domain `Dⱼ` gives
/// `theirsⱼ r = nativeⱼ r`). [natives] are what
/// `NativeElaborator.mutualDefinitions` makes: `λ x, rec motives minors
/// x`, one per motive, each at its own recursor (`Tᵢ.rec`, `T₀.rec_k`). All
/// or nothing: false when any member's proof fails, the shapes differ, or
/// a proof depends on an axiom outside [allowedAxioms].
bool linkMutualDefinitionsByProof(
  KernelEnv env,
  List<DefinitionDecl> theirs,
  List<DefinitionDecl> natives, {
  required Set<String> allowedAxioms,
}) {
  if (theirs.length != natives.length || natives.isEmpty) return false;
  if ([...theirs, ...natives].any((d) => d.levelParams.isNotEmpty)) {
    return false;
  }
  final tc = TypeChecker(env);
  try {
    for (var i = 0; i < theirs.length; i++) {
      if (!tc.isDefEq(theirs[i].type, natives[i].type)) return false;
    }
    // The members' shared parameters (since 0.62.0: `size(α: Type, r:
    // Rose(α))`), as locals: every member's type and value is opened at
    // them, each being `Π params, Π x, R` and `λ params x, rec …`.
    // Counted from each native value's leading λs (`λ params x, rec …`),
    // not its type's Πs, which include a function result's own (`→ ℕ →
    // ℕ`).
    var p = -1;
    for (final n in natives) {
      var count = 0;
      for (var v = n.value; v is Lam; v = v.body) {
        count++;
      }
      if (count == 0 || (p >= 0 && count != p + 1)) return false;
      p = count - 1;
    }
    final ps = <FVar>[];
    {
      var t = natives.first.type;
      for (var i = 0; i < p; i++) {
        final w = tc.whnf(t) as Pi;
        final x = tc.mkLocal(w.name, w.type);
        ps.add(x);
        t = instantiate1(w.body, x);
      }
    }
    Expr openType(Expr t) {
      for (final x in ps) {
        final w = tc.whnf(t);
        if (w is! Pi) throw KernelError('a member without the params');
        t = instantiate1(w.body, x);
      }
      return t;
    }

    Expr openValue(Expr v) {
      for (final x in ps) {
        if (v is! Lam) throw KernelError('a member without the params');
        v = instantiate1(v.body, x);
      }
      return v;
    }

    // Each member: its domain `Dᵢ` (a type of the block, or since 0.56.0 a
    // nested occurrence, `Seq Rose`) and result `Rᵢ`, not depending on the
    // matched value, from its type.
    final domains = <Expr>[];
    final results = <Expr>[];
    for (final n in natives) {
      final t = tc.whnf(openType(n.type));
      if (t is! Pi || t.body.hasLooseBVars) return false;
      domains.add(tc.whnf(t.type));
      results.add(t.body);
    }
    // The block's minors, from the first member's value: the recursor's
    // motives' domains (the block's types, then its nested occurrences),
    // each with its member.
    final first = openValue(natives.first.value);
    if (first is! Lam) return false;
    final (recHead, recArgs) = appSpine(first.body);
    final rec = recHead is Const ? env[recHead.name] : null;
    if (rec is! RecursorDecl ||
        rec.numIndices != 0 ||
        rec.numMotives != natives.length ||
        recArgs.length != rec.numParams + rec.numMotives + rec.numMinors + 1) {
      return false;
    }
    // The block's parameters (since 0.59.0: `Rose(ℕ)`'s `ℕ`), closed: the
    // recursor is at them, as the native compilation applies it.
    final np = rec.numParams;
    final blockParams = recArgs.sublist(0, np);
    if (blockParams.any((p) => p.hasLooseBVars)) return false;
    // At the native value's universes (the motive's, then a prelude block
    // type's own: `List.rec.{1, 0}`), so the motives' domains compare with
    // the members' (`List.{0} (Rose ℕ)`).
    final recLevels = (recHead as Const).levels;
    if (recLevels.length != rec.levelParams.length) return false;
    Expr raw = instantiateLevels(rec.type, rec.levelParams, recLevels);
    for (final p in blockParams) {
      if (raw is! Pi) return false;
      raw = instantiate1(raw.body, p);
    }
    final motiveDomains = <Expr>[];
    while (motiveDomains.length < rec.numMotives) {
      if (raw is! Pi || raw.type is! Pi) return false;
      motiveDomains.add((raw.type as Pi).type);
      raw = raw.body;
    }
    // The member at each motive.
    final memberAtMotive = <int, int>{};
    for (var k = 0; k < motiveDomains.length; k++) {
      final i = domains.indexWhere((d) => d == motiveDomains[k]);
      if (i < 0) return false;
      memberAtMotive[k] = i;
    }
    final minors = recArgs.sublist(
      np + rec.numMotives,
      np + rec.numMotives + rec.numMinors,
    );
    final levels = [for (final r in results) _levelOf(tc, r)];
    Expr apply(KName f, Expr arg) => mkApp(Const(f, const []), [...ps, arg]);
    // `theirsᵢ params a = nativeᵢ params a`.
    Expr eqAt(int i, Expr a) => mkApp(Const(KNames.eq, [levels[i]]), [
      results[i],
      apply(theirs[i].name, a),
      apply(natives[i].name, a),
    ]);
    final motives = [
      for (var k = 0; k < motiveDomains.length; k++)
        () {
          final x = tc.mkLocal(KName.parse('t'), motiveDomains[k]);
          return tc.lamOver([x], eqAt(memberAtMotive[k]!, x));
        }(),
    ];
    final cases = <Expr>[];
    var minorIndex = 0;
    for (final domain in motiveDomains) {
      final (head, params) = appSpine(domain);
      final ind = head is Const ? env[head.name] : null;
      if (ind is! InductiveDecl || head is! Const) return false;
      for (final ctorName in ind.ctors) {
        final ctor = env[ctorName];
        if (ctor is! ConstructorDecl) return false;
        // The constructor at the domain's parameters (`Seq.more` at Rose).
        var ctorType = instantiateLevels(
          ctor.type,
          ctor.levelParams,
          head.levels,
        );
        for (final p in params) {
          final w = tc.whnf(ctorType);
          if (w is! Pi) return false;
          ctorType = instantiate1(w.body, p);
        }
        final fields = <FVar>[];
        for (var f = 0; f < ctor.numFields; f++) {
          final w = tc.whnf(ctorType);
          if (w is! Pi) return false;
          final field = tc.mkLocal(w.name, w.type);
          fields.add(field);
          ctorType = instantiate1(w.body, field);
        }
        // The recursive fields, each with the member about its type.
        final recursive = <(FVar, int)>[];
        for (final field in fields) {
          final type = tc.whnf(tc.localOf(field).type);
          if (type is Pi) {
            // A reflexive field of a block type is not handled.
            if (motiveDomains.contains(type.body)) return false;
            continue;
          }
          final k = motiveDomains.indexOf(type);
          if (k >= 0) recursive.add((field, memberAtMotive[k]!));
        }
        final hyps = [
          for (final (r, j) in recursive)
            tc.mkLocal(KName.parse('ih'), eqAt(j, r)),
        ];
        final f = mkApp(minors[minorIndex++], fields);
        Expr fx = f, fy = f;
        var proof = mkApp(Const(_eqRefl, [_sortOf(tc, f)]), [tc.infer(f), f]);
        for (final (q, (r, j)) in recursive.indexed) {
          final fnType = tc.whnf(tc.infer(fx));
          if (fnType is! Pi || fnType.body.hasLooseBVars) return false;
          final a = apply(theirs[j].name, r);
          final b = apply(natives[j].name, r);
          proof = mkApp(
            Const(KName.parse('congr'), [
              _levelOf(tc, fnType.type),
              _levelOf(tc, fnType.body),
            ]),
            [fnType.type, fnType.body, fx, fy, a, b, proof, hyps[q]],
          );
          fx = App(fx, a);
          fy = App(fy, b);
        }
        cases.add(tc.lamOver([...fields, ...hyps], proof));
      }
    }
    // Into Prop: the elimination level, if the recursor has one, is 0; a
    // block type's own universes stay. (A recursor that defines data has
    // the motive's level, first: the native value is at [recLevels].)
    final propLevels = recLevels.isEmpty
        ? const <Level>[]
        : [Level.zero, ...recLevels.skip(1)];
    for (final (i, n) in natives.indexed) {
      final t = tc.whnf(openType(n.type)) as Pi;
      final x = tc.mkLocal(t.name, t.type);
      // The member's own recursor, as its native value has it (`T.rec`, or
      // a nested occurrence's `T₀.rec_1`).
      final value = openValue(n.value);
      if (value is! Lam) return false;
      final ownRec = appHead(value.body);
      if (ownRec is! Const) return false;
      final proof = tc.lamOver(
        [...ps, x],
        mkApp(Const(ownRec.name, propLevels), [
          ...blockParams,
          ...motives,
          ...cases,
          x,
        ]),
      );
      final theorem = TheoremDecl(
        freshName(env, '_prooflang.linked.${n.name}'),
        const [],
        tc.piOver([...ps, x], eqAt(i, x)),
        proof,
      );
      Kernel(env).add(theorem);
      if (!axiomsOf(env, theorem).every(allowedAxioms.contains)) return false;
    }
    return true;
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

/// The proof of `∀ xs, theirs xs = native xs` for a native value `rec
/// params motives minors x` with several motives (a non-recursive `match`
/// on a mutual or nested type, since 0.62.0): the same recursor into
/// `Prop`, the matched type's motive `λ t, theirs xs[x := t] = native
/// xs[x := t]`, every other `λ _, PUnit.{0}` (the certificate declares
/// `PUnit`, which the native value uses, but may not declare `True`). A
/// case of the matched type is `Eq.refl`: both sides reduce to its arm at
/// the constructor (Lean's matcher by `casesOn`, the native value by the
/// recursor's ι-rule); any other is `PUnit.unit`. Null when the shapes
/// differ; the kernel checks the rest. For [_statementAndProof].
Expr? _casesProof(
  TypeChecker tc,
  KernelEnv env,
  List<FVar> xs,
  RecursorDecl rec,
  Const head,
  List<Expr> args,
  Expr Function(List<Expr> args) eqAt,
) {
  if (rec.numIndices != 0) return null;
  final major = args[rec.majorIndex];
  final m = xs.indexWhere((x) => identical(x, major));
  if (m < 0) return null;
  final params = args.sublist(0, rec.numParams);
  // Into Prop: the motive's universe 0, the type's own as the value has
  // them.
  final levels = head.levels.isEmpty
      ? const <Level>[]
      : [Level.zero, ...head.levels.skip(1)];
  var recType = instantiateLevels(rec.type, rec.levelParams, levels);
  for (final p in params) {
    final w = tc.whnf(recType);
    if (w is! Pi) return null;
    recType = instantiate1(w.body, p);
  }
  final majorType = tc.whnf(tc.localOf(xs[m]).type);
  // `PUnit.{0}`, a proposition with one proof: what the native value's
  // other motives use, so the certificate declares it (it may well not
  // declare `True`).
  final trueProp = Const(KName.parse('PUnit'), [Level.zero]);
  final trueIntro = Const(KName.parse('PUnit.unit'), [Level.zero]);
  final motiveDomains = <Expr>[];
  final motives = <Expr>[];
  var own = -1;
  for (var k = 0; k < rec.numMotives; k++) {
    final w = tc.whnf(recType);
    if (w is! Pi || w.type is! Pi) return null;
    final domain = (w.type as Pi).type;
    motiveDomains.add(domain);
    final Expr motive;
    if (own < 0 && tc.isDefEq(domain, majorType)) {
      own = k;
      final t = tc.mkLocal(KName.parse('t'), domain);
      motive = tc.lamOver([
        t,
      ], eqAt([for (var i = 0; i < xs.length; i++) i == m ? t : xs[i]]));
    } else {
      motive = Lam(KName.parse('t'), domain, trueProp);
    }
    motives.add(motive);
    recType = instantiate1(w.body, motive);
  }
  if (own < 0) return null;
  final cases = <Expr>[];
  for (var k = 0; k < motiveDomains.length; k++) {
    final typeHead = appHead(motiveDomains[k]);
    final type = typeHead is Const ? env[typeHead.name] : null;
    if (type is! InductiveDecl) return null;
    for (var c = 0; c < type.ctors.length; c++) {
      final w = tc.whnf(recType);
      if (w is! Pi) return null;
      // The case's binders, as locals, and what it must prove.
      final binders = <FVar>[];
      var goal = w.type;
      while (true) {
        final g = tc.whnf(goal);
        if (g is! Pi) break;
        final b = tc.mkLocal(g.name, g.type);
        binders.add(b);
        goal = instantiate1(g.body, b);
      }
      final Expr body;
      if (k == own) {
        final eq = tc.whnf(goal);
        final (eqHead, eqArgs) = appSpine(eq);
        if (eqHead is! Const || eqArgs.length != 3) return null;
        body = mkApp(Const(_eqRefl, eqHead.levels), [eqArgs[0], eqArgs[1]]);
      } else {
        body = trueIntro;
      }
      final minor = tc.lamOver(binders, body);
      cases.add(minor);
      recType = instantiate1(w.body, minor);
    }
  }
  return tc.lamOver(
    xs,
    mkApp(Const(head.name, levels), [...params, ...motives, ...cases, major]),
  );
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
  // Course-of-values recursion by a window (since 0.32.0: `fib`); any other
  // `Prod.fst` goes on to the paths below.
  if (head is Const && '${head.name}' == 'Prod.fst') {
    final proof = _windowProof(tc, theirs, xs, value, result, level);
    if (proof != null) return (statement, proof);
  }
  final rec = head is Const ? env[head.name] : null;
  // The index equation carried through the cases (since 0.54.0: `head`
  // on `Vec ℕ (n + 1)`): `T.rec … I x (Eq.refl I)`.
  if (rec is RecursorDecl && args.length == rec.majorIndex + 2) {
    final proof = _indexEquationProof(
      tc,
      env,
      theirs,
      native,
      xs,
      rec,
      head as Const,
      args,
      eqAt,
    );
    return proof == null ? null : (statement, proof);
  }
  if (rec is! RecursorDecl) {
    // Not recursive: the values are definitionally equal.
    final refl = mkApp(Const(_eqRefl, [level]), [
      result,
      apply(native.name, xs),
    ]);
    return (statement, tc.lamOver(xs, refl));
  }
  // A match that does not recurse, on a mutual or nested type (since
  // 0.62.0, `NativeElaborator._casesRec`): the recursor's other motives
  // are `PUnit`.
  if (rec.numMotives > 1 && args.length == rec.majorIndex + 1) {
    final proof = _casesProof(tc, env, xs, rec, head as Const, args, eqAt);
    return proof == null ? null : (statement, proof);
  }
  // Structural recursion on one parameter, as native compilation writes
  // it: params, one motive, the minors, the indices (an indexed family's,
  // since 0.48.0: parameters of the definition), the major.
  if (rec.numMotives != 1 || args.length != rec.majorIndex + 1) {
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
  // The indices: distinct parameters, each one's position among [xs].
  final indexArgs = args.sublist(
    rec.majorIndex - rec.numIndices,
    rec.majorIndex,
  );
  final indexPositions = <int>[];
  for (final a in indexArgs) {
    final i = xs.indexWhere((x) => identical(x, a));
    if (i < 0 || i == m || indexPositions.contains(i)) return null;
    indexPositions.add(i);
  }
  final indices = [for (final i in indexPositions) xs[i]];
  // [xs] with the indices at [idx] and the major at [t].
  List<Expr> at(List<Expr> idx, Expr t) => [
    for (var i = 0; i < xs.length; i++)
      i == m
          ? t
          : indexPositions.contains(i)
          ? idx[indexPositions.indexOf(i)]
          : xs[i],
  ];

  // The motive: λ k₁ … kₘ t, theirs xs[idx := k, m := t] = native …, the
  // binders typed as the variables they abstract.
  final motiveBody = abstractFVars(eqAt(xs), [...indices, xs[m]]);
  Expr motive = Lam(
    KName.parse('t'),
    abstractFVars(tc.localOf(xs[m]).type, indices),
    motiveBody,
  );
  for (var k = indices.length - 1; k >= 0; k--) {
    motive = Lam(
      KName.parse('k'),
      abstractFVars(tc.localOf(indices[k]).type, indices.sublist(0, k)),
      motive,
    );
  }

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
    // The recursive fields, each with its own indices (`xs : Vec α n`),
    // and (a reflexive field, since 0.49.0: `f : ℕ → Ord`) the argument
    // it is applied to: one, `y`, else none.
    final recursive = <(FVar, List<Expr>, FVar?)>[];
    for (final field in fields) {
      var type = tc.whnf(tc.localOf(field).type);
      final ys = <FVar>[];
      while (type is Pi) {
        final y = tc.mkLocal(type.name, type.type);
        ys.add(y);
        type = tc.whnf(instantiate1(type.body, y));
      }
      final (fh, fieldArgs) = appSpine(type);
      // A field of another type (`op : ℕ → ℕ → ℕ`, a proof) is no
      // recursive field, whatever its arguments.
      if (fh is! Const || !identical(fh.name, ind.name)) continue;
      // A recursive one of two arguments or more would need nested
      // `funext`s.
      if (ys.length > 1) return null;
      recursive.add((
        field,
        fieldArgs.sublist(rec.numParams),
        ys.isEmpty ? null : ys.single,
      ));
    }
    // [r] itself, or applied to its argument.
    Expr valueOf(FVar r, FVar? y) => y == null ? r : App(r, y);
    // The induction hypotheses: theirs xs[idx := r's, m := r] = native …,
    // under `∀ y` for a reflexive field.
    final hyps = [
      for (final (r, idx, y) in recursive)
        tc.mkLocal(
          KName.parse('ih'),
          tc.piOver([?y], eqAt(at(idx, valueOf(r, y)))),
        ),
    ];
    // f = the native case body, a function of the recursive results (a
    // reflexive field's: a function of its argument); congr applies it to
    // both sides of each hypothesis in turn, a reflexive one's by `funext`.
    final f = mkApp(minors[i], fields);
    Expr fx = f, fy = f;
    var proof = mkApp(Const(_eqRefl, [_sortOf(tc, f)]), [tc.infer(f), f]);
    for (final (q, (r, idx, y)) in recursive.indexed) {
      final fnType = tc.whnf(tc.infer(fx));
      if (fnType is! Pi || fnType.body.hasLooseBVars) return null;
      final Expr a, b, equal;
      if (y == null) {
        a = apply(theirs.name, at(idx, r));
        b = apply(native.name, at(idx, r));
        equal = hyps[q];
      } else {
        a = tc.lamOver([y], apply(theirs.name, at(idx, App(r, y))));
        b = tc.lamOver([y], apply(native.name, at(idx, App(r, y))));
        final domain = tc.localOf(y).type;
        // funext {α} {β := λ _, R} {a} {b} ih : a = b.
        equal = mkApp(Const(_funext, [_levelOf(tc, domain), level]), [
          domain,
          Lam(KName.parse('_'), domain, result),
          a,
          b,
          hyps[q],
        ]);
      }
      proof = mkApp(
        Const(KName.parse('congr'), [
          _levelOf(tc, fnType.type),
          _levelOf(tc, fnType.body),
        ]),
        [fnType.type, fnType.body, fx, fy, a, b, proof, equal],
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
    ...indices,
    xs[m],
  ]);
  return (statement, tc.lamOver(xs, proof));
}

/// The proof of `∀ xs, theirs xs = native xs` (over the locals [xs]) when
/// native's body is `T.rec params motive minors I x (Eq.refl I)` ([args]
/// of [recHead], the recursor [rec]): a match on an indexed family at an
/// index `I` of its own, its equation carried through the cases
/// (`native_elaborator.dart`'s `_indexEquationRec`, since 0.54.0). Null for
/// any other shape.
///
/// By `T.rec` into `λ k w, ∀ (h : k = I), theirs xs[x := h ▸ w] = native
/// xs[x := h ▸ w]`, at `I x (Eq.refl I)`, where `Eq.rfl ▸ x` is `x`. Each
/// constructor case, under its fields, hypotheses and equation `h : J = I`:
/// - an impossible one (native's minor is `Nat.noConfusion`): the same;
/// - one whose index is `I` itself: `Eq.refl`, both sides computing (the
///   cast is the identity by K);
/// - one with `J = q + 1`, `I = p + 1`, `q` a field and `p` a parameter
///   nothing else depends on: `q = p` by `Nat.succ.inj h`, and `Eq.rec`
///   along it from the case `p := q`, which is the one before. The kernel
///   checks every step.
Expr? _indexEquationProof(
  TypeChecker tc,
  KernelEnv env,
  DefinitionDecl theirs,
  DefinitionDecl native,
  List<FVar> xs,
  RecursorDecl rec,
  Const recHead,
  List<Expr> args,
  Expr Function(List<Expr> args) eqAt,
) {
  if (rec.numMotives != 1 || rec.numIndices != 1 || rec.all.length != 1) {
    return null;
  }
  final np = rec.numParams;
  final major = args[rec.majorIndex];
  final m = xs.indexWhere((x) => identical(x, major));
  final refl = args[rec.majorIndex + 1];
  final index = args[rec.majorIndex - 1];
  final reflHead = appHead(refl);
  if (m < 0 || reflHead is! Const || '${reflHead.name}' != 'Eq.refl') {
    return null;
  }
  final eqRec = env[KName.parse('Eq.rec')];
  if (eqRec is! RecursorDecl || eqRec.levelParams.length != 2) return null;
  final tyArgs = args.sublist(0, np);
  final minors = args.sublist(np + 1, np + 1 + rec.numMinors);
  final nat = Const(KName.parse('Nat'), const []);
  final typeName = rec.all.single;
  Expr family(Expr k) => mkApp(Const(typeName, const []), [...tyArgs, k]);
  final familyLevel = _levelOf(tc, family(index));
  // `h ▸ w`, from `T params k` to `T params I`.
  Expr cast(Expr k, Expr h, Expr w) {
    final kk = tc.mkLocal(KName.parse('k'), nat);
    final hh = tc.mkLocal(
      KName.parse('h'),
      mkApp(Const(KNames.eq, [Level.zero.succ()]), [nat, k, kk]),
    );
    return mkApp(Const(eqRec.name, [familyLevel, Level.zero.succ()]), [
      nat,
      k,
      tc.lamOver([kk, hh], family(kk)),
      w,
      index,
      h,
    ]);
  }

  List<Expr> at(Expr t) => [
    for (var i = 0; i < xs.length; i++) i == m ? t : xs[i],
  ];
  Expr eqNat(Expr a, Expr b) =>
      mkApp(Const(KNames.eq, [Level.zero.succ()]), [nat, a, b]);
  // The motive.
  final k = tc.mkLocal(KName.parse('k'), nat);
  final w = tc.mkLocal(KName.parse('w'), family(k));
  final h = tc.mkLocal(KName.parse('h'), eqNat(k, index));
  final motive = tc.lamOver([k, w], tc.piOver([h], eqAt(at(cast(k, h, w)))));
  // Into Prop: the elimination level, if the recursor has one, is 0.
  // The recursor has an elimination level when it has one more level than
  // its type (`Le.rec`, into Prop only, has none): that one is 0.
  final ind = env[typeName];
  if (ind is! InductiveDecl) return null;
  final levels = rec.levelParams.length == ind.levelParams.length + 1
      ? [Level.zero, ...recHead.levels.skip(1)]
      : recHead.levels;
  var recType = instantiateLevels(rec.type, rec.levelParams, levels);
  for (final p in tyArgs) {
    recType = instantiate1((tc.whnf(recType) as Pi).body, p);
  }
  recType = instantiate1((tc.whnf(recType) as Pi).body, motive);
  final cases = <Expr>[];
  for (final nativeMinor in minors) {
    final pi = tc.whnf(recType);
    if (pi is! Pi) return null;
    // The minor's binders: fields and hypotheses, then the equation.
    var minorType = pi.type;
    final binders = <FVar>[];
    while (true) {
      final wt = tc.whnf(minorType);
      if (wt is! Pi) break;
      final x = tc.mkLocal(wt.name, wt.type);
      binders.add(x);
      minorType = instantiate1(wt.body, x);
    }
    if (binders.isEmpty) return null;
    final eq = binders.last;
    final goal = minorType;
    // Native's minor at the same binders: impossible when its body is
    // `Nat.noConfusion`.
    var body = nativeMinor;
    for (final x in binders) {
      if (body is! Lam) return null;
      body = instantiate1(body.body, x);
    }
    final (eqHead, eqArgs) = appSpine(tc.whnf(tc.localOf(eq).type));
    if (eqHead is! Const || eqArgs.length != 3) return null;
    final ctorIndex = eqArgs[1];
    final Expr proof;
    if (appHead(body) case Const(:final name)
        when '$name' == 'Nat.noConfusion') {
      proof = mkApp(Const(KName.parse('Nat.noConfusion'), [Level.zero]), [
        goal,
        ctorIndex,
        index,
        eq,
      ]);
    } else {
      final (goalHead, goalArgs) = appSpine(tc.whnf(goal));
      if (goalHead is! Const || goalArgs.length != 3) return null;
      final reflAt = mkApp(Const(KName.parse('Eq.refl'), (goalHead).levels), [
        goalArgs[0],
        goalArgs[1],
      ]);
      if (tc.isDefEq(ctorIndex, index)) {
        proof = reflAt;
      } else {
        // `q + 1 = p + 1`: `p` a parameter, `q` a field.
        final (jh, ja) = appSpine(tc.whnf(ctorIndex));
        final (ih, ia) = appSpine(tc.whnf(index));
        if (jh is! Const ||
            ih is! Const ||
            '${jh.name}' != 'Nat.succ' ||
            '${ih.name}' != 'Nat.succ' ||
            ja.length != 1 ||
            ia.length != 1) {
          return null;
        }
        // `m + 1` unfolds to `Nat.succ (m + 0)`: the arguments normalized.
        final q = tc.whnf(ja.single);
        final pRaw = tc.whnf(ia.single);
        final pos = xs.indexWhere((x) => identical(x, pRaw) || x == pRaw);
        if (q is! FVar || pos < 0 || !binders.contains(q)) return null;
        final p = xs[pos];
        // Nothing else among the parameters may depend on `p`.
        for (var i = pos + 1; i < xs.length; i++) {
          if (i != m && _mentions(tc.localOf(xs[i]).type, xs[pos])) {
            return null;
          }
        }
        // `Π (h : J = I), goal`, abstracted over `p`.
        final general = tc.piOver([eq], goal);
        final p2 = tc.mkLocal(KName.parse('p'), nat);
        final e2 = tc.mkLocal(KName.parse('e'), eqNat(q, p2));
        final generalAt = instantiate1(abstractFVars(general, [p]), p2);
        final eqMotive = tc.lamOver([p2, e2], generalAt);
        // The case `p := q`: `λ h, Eq.refl _`.
        final atQ = instantiate1(abstractFVars(general, [p]), q);
        final atQPi = tc.whnf(atQ);
        if (atQPi is! Pi) return null;
        final h2 = tc.mkLocal(atQPi.name, atQPi.type);
        final atQGoal = tc.whnf(instantiate1(atQPi.body, h2));
        final (_, atQArgs) = appSpine(atQGoal);
        if (atQArgs.length != 3) return null;
        final base = tc.lamOver(
          [h2],
          mkApp(Const(KName.parse('Eq.refl'), goalHead.levels), [
            atQArgs[0],
            atQArgs[1],
          ]),
        );
        final inj = mkApp(Const(KName.parse('Nat.succ.inj'), const []), [
          q,
          p,
          eq,
        ]);
        proof = App(
          mkApp(Const(eqRec.name, [Level.zero, Level.zero.succ()]), [
            nat,
            q,
            eqMotive,
            base,
            p,
            inj,
          ]),
          eq,
        );
      }
    }
    final minor = tc.lamOver(binders, proof);
    cases.add(minor);
    recType = instantiate1(pi.body, minor);
  }
  return tc.lamOver(
    xs,
    mkApp(Const(rec.name, levels), [
      ...tyArgs,
      motive,
      ...cases,
      index,
      major,
      refl,
    ]),
  );
}

/// Whether [e] mentions the local [x]. For [_indexEquationProof].
bool _mentions(Expr e, FVar x) {
  var found = false;
  void go(Expr t) {
    if (found) return;
    switch (t) {
      case FVar() when identical(t, x) || t == x:
        found = true;
      case App(:final fn, :final arg):
        go(fn);
        go(arg);
      case Lam(:final type, :final body) || Pi(:final type, :final body):
        go(type);
        go(body);
      default:
    }
  }

  go(e);
  return found;
}

/// The proof of `∀ xs, theirs xs = native xs` (over the locals [xs]) when
/// [value], native's body, is course-of-values recursion by a window
/// (`native_elaborator.dart`'s `_natCourseOfValues`, since 0.32.0):
/// `(Nat.rec (λ _, W) base step n).1`, `W = R × (R × … R)` holding `c`
/// consecutive values. Null for any other shape.
///
/// By `Nat.rec` on `n`, the window at `k` is the tuple `(theirs(k), …,
/// theirs(k + c − 1))` (`P k`):
/// - at 0, both sides compute (`base`, and Lean's `theirs` at numerals);
/// - at `k + 1`, `congrArg (step k) ih`: its left side unfolds to the
///   window at `k + 1`, its right side to `(theirs(k + 1), …, body(theirs
///   k, …))`, whose last component is `theirs(k + c)` by Lean's own
///   equation (a definitional one: Lean compiles it by structural
///   recursion).
///
/// Then `theirs n = (tuple n).1 = (window n).1 = native n`: `Eq.symm` of
/// `congrArg Prod.fst (P n)`. The kernel checks every unfolding. For
/// [_statementAndProof], when native's body has `Prod.fst` at its head.
Expr? _windowProof(
  TypeChecker tc,
  DefinitionDecl theirs,
  List<FVar> xs,
  Expr value,
  Expr result,
  Level level,
) {
  final (fst, fstArgs) = appSpine(value);
  if (fst is! Const || fstArgs.length != 3) return null;
  final (rec, recArgs) = appSpine(fstArgs[2]);
  if (rec is! Const || '${rec.name}' != 'Nat.rec' || recArgs.length != 4) {
    return null;
  }
  final [motive, base, step, major] = recArgs;
  final m = xs.indexWhere((x) => identical(x, major));
  if (m < 0 || motive is! Lam || motive.body.hasLooseBVars) return null;
  final window = motive.body;
  // The window's component types `R`, and its suffixes `W_c … W_1`.
  final suffixes = <Expr>[];
  for (var w = window; ;) {
    suffixes.add(w);
    final (p, ps) = appSpine(w);
    if (p is Const && '${p.name}' == 'Prod' && ps.length == 2) {
      w = ps[1];
    } else {
      break;
    }
  }
  final c = suffixes.length;
  if (c < 2) return null;
  final nat = Const(KName.parse('Nat'), const []);
  Expr plus(Expr k, int i) => i == 0
      ? k
      : mkApp(
          Const(KName.parse('HAdd.hAdd'), const [
            Level.zero,
            Level.zero,
            Level.zero,
          ]),
          [
            nat,
            nat,
            nat,
            mkApp(Const(KName.parse('instHAdd'), const [Level.zero]), [
              nat,
              Const(KName.parse('instAddNat'), const []),
            ]),
            k,
            mkApp(Const(KName.parse('OfNat.ofNat'), const [Level.zero]), [
              nat,
              NatLit(BigInt.from(i)),
              App(
                Const(KName.parse('instOfNatNat'), const []),
                NatLit(BigInt.from(i)),
              ),
            ]),
          ],
        );
  List<Expr> at(Expr t) => [...xs.sublist(0, m), t, ...xs.sublist(m + 1)];
  Expr their(Expr k, int i) =>
      mkApp(Const(theirs.name, const []), at(plus(k, i)));
  // `(theirs(k), …, theirs(k + c − 1))`, nested as the window.
  Expr tuple(Expr k) {
    var acc = their(k, c - 1);
    for (var i = c - 2; i >= 0; i--) {
      acc = mkApp(Const(KName.parse('Prod.mk'), fst.levels), [
        result,
        suffixes[i + 1],
        their(k, i),
        acc,
      ]);
    }
    return acc;
  }

  final windowLevel = _levelOf(tc, window);
  Expr aux(Expr k) =>
      mkApp(Const(rec.name, rec.levels), [motive, base, step, k]);
  Expr p(Expr k) =>
      mkApp(Const(KNames.eq, [windowLevel]), [window, aux(k), tuple(k)]);
  final k = tc.mkLocal(KName.parse('k'), nat);
  final ih = tc.mkLocal(KName.parse('ih'), p(k));
  final baseProof = mkApp(Const(_eqRefl, [windowLevel]), [window, base]);
  final stepProof = tc.lamOver(
    [k, ih],
    mkApp(Const(KName.parse('congrArg'), [windowLevel, windowLevel]), [
      window,
      window,
      aux(k),
      tuple(k),
      App(step, k),
      ih,
    ]),
  );
  final j = tc.mkLocal(KName.parse('n'), nat);
  final windows = mkApp(Const(KName.parse('Nat.rec'), const [Level.zero]), [
    tc.lamOver([j], p(j)),
    baseProof,
    stepProof,
    xs[m],
  ]);
  // `Prod.fst` at the window: the first component.
  final first = mkApp(Const(fst.name, fst.levels), [result, suffixes[1]]);
  final projected = mkApp(
    Const(KName.parse('congrArg'), [windowLevel, level]),
    [window, result, aux(xs[m]), tuple(xs[m]), first, windows],
  );
  final proof = mkApp(Const(KName.parse('Eq.symm'), [level]), [
    result,
    App(first, aux(xs[m])),
    App(first, tuple(xs[m])),
    projected,
  ]);
  return tc.lamOver(xs, proof);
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
