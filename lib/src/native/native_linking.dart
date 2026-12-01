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
/// type, each constructor case the native minor premise applied by
/// `congr` to the hypotheses (a field of type `Tⱼ` gives `theirsⱼ r =
/// nativeⱼ r`). [natives] are what `NativeElaborator.mutualDefinitions`
/// makes: `λ x, Tᵢ.rec motives minors x`, one per type of the block. All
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
    // Each member: its type `Tᵢ` and closed result `Rᵢ`, from its type.
    final typeOf = <KName, int>{};
    final results = <Expr>[];
    for (final (i, n) in natives.indexed) {
      final t = tc.whnf(n.type);
      if (t is! Pi || t.body.hasLooseBVars) return false;
      final head = appHead(tc.whnf(t.type));
      if (head is! Const) return false;
      typeOf[head.name] = i;
      results.add(t.body);
    }
    // The block's minors, from the first member's value.
    final first = natives.first.value;
    if (first is! Lam) return false;
    final (recHead, recArgs) = appSpine(first.body);
    final rec = recHead is Const ? env[recHead.name] : null;
    if (rec is! RecursorDecl ||
        rec.numParams != 0 ||
        rec.numIndices != 0 ||
        rec.numMotives != natives.length ||
        recArgs.length != rec.numMotives + rec.numMinors + 1 ||
        !rec.all.every(typeOf.containsKey)) {
      return false;
    }
    final minors = recArgs.sublist(
      rec.numMotives,
      rec.numMotives + rec.numMinors,
    );
    final levels = [for (final r in results) _levelOf(tc, r)];
    Expr apply(KName f, Expr arg) => App(Const(f, const []), arg);
    // `theirsᵢ a = nativeᵢ a`.
    Expr eqAt(int i, Expr a) => mkApp(Const(KNames.eq, [levels[i]]), [
      results[i],
      apply(theirs[i].name, a),
      apply(natives[i].name, a),
    ]);
    final motives = [
      for (final t in rec.all)
        () {
          final i = typeOf[t]!;
          final x = tc.mkLocal(KName.parse('t'), Const(t, const []));
          return tc.lamOver([x], eqAt(i, x));
        }(),
    ];
    final cases = <Expr>[];
    var minorIndex = 0;
    for (final t in rec.all) {
      final ind = env[t];
      if (ind is! InductiveDecl) return false;
      for (final ctorName in ind.ctors) {
        final ctor = env[ctorName];
        if (ctor is! ConstructorDecl) return false;
        var ctorType = ctor.type;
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
          final head = appHead(type);
          if (type is Pi) {
            // A reflexive field of a block type is not handled.
            final inner = appHead(type.body);
            if (inner is Const && typeOf.containsKey(inner.name)) return false;
            continue;
          }
          if (head is Const && typeOf.containsKey(head.name)) {
            recursive.add((field, typeOf[head.name]!));
          }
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
    // Into Prop: the elimination level, if the recursor has one, is 0.
    final propLevels = rec.levelParams.isEmpty ? const <Level>[] : [Level.zero];
    for (final (i, n) in natives.indexed) {
      final t = tc.whnf(n.type) as Pi;
      final x = tc.mkLocal(t.name, t.type);
      final typeName = (appHead(tc.whnf(t.type)) as Const).name;
      final proof = tc.lamOver(
        [x],
        mkApp(Const(typeName.str('rec'), propLevels), [
          ...motives,
          ...cases,
          x,
        ]),
      );
      final theorem = TheoremDecl(
        freshName(env, '_prooflang.linked.${n.name}'),
        const [],
        tc.piOver([x], eqAt(i, x)),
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
  if (rec is! RecursorDecl) {
    // Not recursive: the values are definitionally equal.
    final refl = mkApp(Const(_eqRefl, [level]), [
      result,
      apply(native.name, xs),
    ]);
    return (statement, tc.lamOver(xs, refl));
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
