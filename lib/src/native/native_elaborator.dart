// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart' as ir;
import '../ir/ir_term.dart' hide BinderInfo;
import '../ir/ir_term.dart' as irt show BinderInfo;
import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_type_checker.dart';
import '../lean/lean_names.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../std/prelude.dart';
import 'native_instances.dart';

/// Not in the native fragment: the obligation needs Lean.
final class NativeUnsupported implements Exception {
  final String reason;

  const NativeUnsupported(this.reason);

  @override
  String toString() => reason;
}

/// ProofLang IR → kernel terms, without Lean, for the *native fragment*:
/// - natural numbers with `+ - * / % ^`, `= ≠ < ≤ > ≥`;
/// - propositions: `∧ ∨ ¬ → ↔`, `true`/`false`, `Prop` variables, `∀`/`∃`
///   over ℕ;
/// - the project's inductive types ([inductiveBlock]): parameterised,
///   indexed, mutual and nested ones;
/// - the project's structures and classes ([structure]), parents
///   included, for offline linking;
/// - the project's definitions ([definition]): plain ones, and structural
///   recursion on a natural number (`match n: 0 ↦ … k + 1 ↦ …`, compiled
///   to `Nat.rec`) or on a value of a project inductive type (`match t:`
///   one arm per constructor, compiled to its recursor), an indexed family
///   included since 0.48.0 ([_indexedRec]);
/// - equality at any of these types, its carrier inferred by the kernel.
///
/// Instances are `Init`'s (`instAddNat`, `instLENat`, …), held by the
/// native snapshot. Anything else throws [NativeUnsupported]: the
/// obligation is left to Lean, never approximated.
///
/// The result need not be Lean's own elaboration: offline verification
/// links statements back to ProofLang by semantic hash, and definitions
/// and inductive types by compiling them again (compilation is
/// deterministic) and comparing.
final class NativeElaborator {
  /// The project constants compiled so far, by ProofLang reference: the
  /// constants statements may mention (definitions, inductive types and
  /// their constructors).
  final Map<ConstRef, KName> constants;

  /// The project inductive types compiled so far: what a `match` on one
  /// of their values compiles against.
  final Map<ConstRef, IrInductive> inductives;

  /// The kernel names of [inductives] (since 0.34.0): the types whose
  /// `induction … with` the native tactics run by their recursor
  /// ([NativeTactics.projectInductives]).
  Set<KName> get inductiveNames => {
    for (final ref in inductives.keys) ?constants[ref],
  };

  /// The environment the compiled constants are in, for inferring the
  /// carrier of an equation ([_carrier]). Without it, equations are at ℕ.
  final KernelEnv? env;

  /// The externs whose library constant takes implicit arguments (since
  /// 0.36.0: `extern Sup(S: Set(ℝ)) → ℝ = sSup`), by ProofLang reference:
  /// the constant at them, as Lean elaborates it (`@sSup ℝ
  /// Real.instSupSet`), which the explicit arguments then follow. Checked
  /// before [constants].
  final Map<ConstRef, Expr> externTerms = {};

  /// Why each project declaration that failed to compile natively failed:
  /// reported with every obligation that mentions it, which would otherwise
  /// only say it is not compiled.
  final Map<ConstRef, String> failures = {};

  /// The sort of each type of the inductive block being compiled, by its
  /// kernel name, while [inductiveBlock] runs: those types are not in
  /// [env] yet, so [_sortLevel] cannot type them (the universe of
  /// `List(Rose)` inside `Rose`'s own declaration).
  final Map<KName, Level> _blockSortsCache = {};

  /// The project's structures, by reference: what [structure] reads a
  /// parent's (flattened) field count from, to tell the inherited fields
  /// from a structure's own.
  final Map<ConstRef, IrStructure> structures;

  NativeElaborator([
    Map<ConstRef, KName>? constants,
    this.env,
    Map<ConstRef, IrInductive>? inductives,
    Map<ConstRef, IrStructure>? structures,
  ]) : constants = constants ?? {},
       inductives = inductives ?? {},
       structures = structures ?? {};

  /// The kernel types of the binders the term being elaborated is under,
  /// outermost first, each under the ones before it (as the binders of a
  /// λ-telescope). Pushed and popped around every binder, so [_carrier]
  /// can type an open term.
  final List<Expr> _scope = [];

  /// The placeholders standing for recursive calls while a recursive
  /// definition is compiled ([_natRec], [_inductiveRec]), each with its
  /// type (the definition's result type, under the first `n` entries of
  /// [_scope], its parameters). [_typeOf] binds them, so an equation
  /// around a recursive call (`alt(k) = false`) can still be typed.
  final List<(FVar, Expr, int)> _placeholders = [];

  /// [build] with [placeholders] registered in [_placeholders] for its
  /// duration (removed even if it throws: one elaborator compiles many
  /// definitions). Used by [_natRec] and [_inductiveRec] around the
  /// elaboration of a recursive step.
  T _withPlaceholders<T>(
    List<(FVar, Expr, int)> placeholders,
    T Function() build,
  ) {
    final saved = _placeholders.length;
    _placeholders.addAll(placeholders);
    try {
      return build();
    } finally {
      _placeholders.length = saved;
    }
  }

  /// The members of the mutual definition group [mutualDefinitions] is
  /// compiling (since 0.53.0), empty otherwise: a call to one of them is
  /// rewritten by [_groupCall], in [_t].
  final Set<ConstRef> _groupMembersResolved = {};

  /// While [mutualDefinitions] compiles an arm: the rewriting of a call
  /// `g(a)` to a group member (`ref`, its arguments, the binder depth), to
  /// that field's induction hypothesis, or null when it is no such call.
  Expr? Function(ConstRef ref, List<IrTerm> args, int depth)? _groupCall;

  /// [build] with [types] pushed onto [_scope] for its duration. Used
  /// around every binder the elaborator descends under (statement
  /// contexts, parameters, quantifiers, match arms), so [_typeOf] sees the
  /// binders in scope.
  T _under<T>(List<Expr> types, T Function() build) {
    final saved = _scope.length;
    _scope.addAll(types);
    try {
      return build();
    } finally {
      _scope.length = saved;
    }
  }

  static final _one = [Level.zero.succ()];
  static Expr _c(String n, [List<Level> ls = const []]) =>
      Const(KName.parse(n), ls);
  static final nat = _c('Nat');

  /// `∀ context, goal` as a closed kernel term. Each binder keeps its IR
  /// binder info (since 0.48.0): `{n ∈ ℕ}` implicit, as Lean states it,
  /// but an instance entry explicit, as the IR keeps it (Lean's is
  /// `[inst : …]`). The statement links back by a hash that includes the
  /// infos, through `LeanToIr`, which reads instance binders as explicit
  /// entries too.
  Expr statement(List<IrContextEntry> context, IrTerm goal) {
    final types = _telescope(context);
    final body = _under(types, () => term(goal));
    return _wrapEntries(context, types, body);
  }

  /// The kernel types of [entries], each elaborated under the ones before
  /// it (pushed onto [_scope] as it goes, popped before returning). Used
  /// for statement contexts, definition parameters and inductive
  /// parameters and fields.
  List<Expr> _telescope(List<IrContextEntry> entries) {
    final types = <Expr>[];
    final saved = _scope.length;
    try {
      for (final e in entries) {
        // An instance parameter (`inst: Group(G)`) is a binder of its
        // class, which class operations under it resolve to ([_resolve]).
        final t = _type(e.binder.type);
        if (e.kind == ContextKind.instance) _instanceTypes.add(t);
        types.add(t);
        _scope.add(t);
      }
    } finally {
      _scope.length = saved;
    }
    return types;
  }

  /// [body] under binders named as [entries], of [types] ([Pi.new] or
  /// [Lam.new] as [binder]). Used with [_telescope]'s types by [statement]
  /// (Πs), [definition] (Πs for the type, λs for the value) and
  /// [inductive] (the type and its constructors' types).
  static Expr _wrap(
    List<IrContextEntry> entries,
    List<Expr> types,
    Expr body,
    Expr Function(KName, Expr, Expr) binder,
  ) {
    for (var i = entries.length - 1; i >= 0; i--) {
      body = binder(KName.parse(entries[i].binder.name), types[i], body);
    }
    return body;
  }

  /// The kernel type and value of a project definition [d] (see the class
  /// comment for what is supported). [self] is its kernel name, for the
  /// recursive calls of a `match`.
  (Expr, Expr) definition(IrDefinition d, KName self) {
    final paramTypes = _telescope(d.params);
    return _under(paramTypes, () {
      final result = _type(d.type);
      final type = _wrap(d.params, paramTypes, result, Pi.new);
      final Expr body;
      if (d.value
          case IrMatch(scrutinees: [IrBVar(index: final j)], :final arms)
          when arms.isNotEmpty) {
        // The matched parameter: de Bruijn index j counts from the last.
        final matchedType = d.params[d.params.length - 1 - j].binder.type;
        final (head, _) = ir.appSpine(matchedType);
        // Recursive or not: a step without recursive calls just leaves its
        // hypothesis unused (`pred0`: `0 ↦ 0, k + 1 ↦ k`).
        if (_isNat(matchedType)) {
          body = _natRec(d, self, j, arms, result);
        } else if (head is IrConst &&
            _inductiveOf(head.ref) != null &&
            _simplyRecursive(_inductiveOf(head.ref)!)) {
          final ind = _inductiveOf(head.ref)!;
          if (!ind.indexed) {
            body = _inductiveRec(d, self, j, arms, result, ind);
          } else {
            // At an index of its own (since 0.54.0: `Vec(ℕ, n + 1)`), the
            // index equation carried through the cases.
            Expr compiled;
            try {
              compiled = _indexedRec(d, j, arms, result, ind);
            } on NativeUnsupported catch (general) {
              try {
                compiled = _indexEquationRec(d, j, arms, result, ind);
              } on NativeUnsupported {
                throw general;
              }
            }
            body = compiled;
          }
        } else if (head is IrConst &&
            inductives[head.ref] != null &&
            !inductives[head.ref]!.indexed &&
            !_mentions(d.value, d.ref)) {
          // A match that does not recurse, on a mutual or nested type
          // (since 0.62.0): its recursor, the other motives unit.
          body = _casesRec(d, j, arms, result, inductives[head.ref]!);
        } else {
          throw const NativeUnsupported(
            'a match on something other than ℕ or a native inductive type '
            '(not mutual or nested, unless the match does not recurse)',
          );
        }
      } else {
        if (_mentions(d.value, d.ref)) {
          throw const NativeUnsupported('this form of recursion');
        }
        body = term(d.value);
      }
      return (type, _wrap(d.params, paramTypes, body, Lam.new));
    });
  }

  /// The kernel types and values of a `mutual definition` group [group]
  /// (since 0.53.0): one function per motive of the block's recursor (a
  /// type of the block, `size` on trees and `sizeF` on forests; since
  /// 0.56.0 also a nested occurrence, `sizes` on `Seq(Rose)`), each `f(x:
  /// D) → R` a `match x:` with one arm `ctor(fields) ↦ …` per
  /// constructor, `R` not mentioning `x`. Each is the recursor at its
  /// motive (`T.rec`, or `T₀.rec_k` for a nested occurrence), `rec motives
  /// minors x`, the same motives (`λ t, R` per domain) and minors
  /// (every constructor's arm, a call `g(field)` to the member about the
  /// field's type being that field's induction hypothesis) for all. The
  /// kernel checks the result; anything else is [NativeUnsupported].
  ///
  /// Since 0.62.0 the members may share leading parameters (`size(α: Type,
  /// r: Rose(α))`, `sizes(α: Type, ks: List(Rose(α)))`): the same ones,
  /// with the same types, before the matched `x`. Everything is compiled
  /// under them, each member `λ params x, rec …`, and a call of a member
  /// passes them on unchanged.
  List<(Expr, Expr)> mutualDefinitions(List<IrDefinition> group) {
    final kernel = env;
    if (kernel == null) {
      throw const NativeUnsupported('a mutual block not in the kernel');
    }
    const notOfTheBlock = NativeUnsupported(
      'a mutual definition other than `f(params, x: T) → R: match x:` on a '
      'type of the block, every member with the same parameters',
    );
    final first = group.first;
    if (first.params.isEmpty) throw notOfTheBlock;
    final p = first.params.length - 1;
    final shared = first.params.take(p).toList();
    for (final d in group) {
      final value = d.value;
      if (d.params.length != p + 1 ||
          value is! IrMatch ||
          value.scrutinees.length != 1 ||
          value.scrutinees.single is! IrBVar ||
          (value.scrutinees.single as IrBVar).index != 0 ||
          _mentionsBVarIr(d.type, 0)) {
        throw notOfTheBlock;
      }
      for (var i = 0; i < p; i++) {
        final a = d.params[i], b = shared[i];
        if (a.kind != b.kind ||
            a.binder.type != b.binder.type ||
            a.binder.info != b.binder.info) {
          throw notOfTheBlock;
        }
      }
    }
    final paramTypes = _telescope(shared);
    final members = _under(paramTypes, () => _mutualMembers(group, p, kernel));
    return [
      for (final (type, value) in members)
        (
          _wrap(shared, paramTypes, type, Pi.new),
          _wrap(shared, paramTypes, value, Lam.new),
        ),
    ];
  }

  /// [mutualDefinitions] under the members' [p] shared parameters (pushed
  /// onto [_scope]): each member's type and value after them, `Π x, R` and
  /// `λ x, rec …`, open over them.
  List<(Expr, Expr)> _mutualMembers(
    List<IrDefinition> group,
    int p,
    KernelEnv kernel,
  ) {
    // Each member: `f(params, x: D) → R: match x:`, its domain `D` (a type
    // of the block, or since 0.56.0 a nested occurrence of one,
    // `Seq(Rose)`), open over the parameters.
    final domains = <Expr>[];
    final matchOf = <IrMatch>[];
    for (final d in group) {
      domains.add(_type(d.params.last.binder.type));
      matchOf.add(d.value as IrMatch);
    }
    // The block's first type (a member's domain that is a project type
    // itself), and its recursor's motives' domains, in order: the block's
    // types, then its nested occurrences. Found at stand-ins for the
    // parameters (the kernel's terms are closed), then opened back.
    final standIns = [for (var i = 0; i < p; i++) FVar(_standInBase - i)];
    final block = mutualBlockOf(kernel, [
      for (final d in domains) instantiateRev(d, standIns),
    ]);
    if (block == null) {
      throw const NativeUnsupported('a mutual block not compiled natively');
    }
    final root = block.root, rec0 = block.rec, typeLevels = block.typeLevels;
    final rootParams = [
      for (final x in block.params) abstractFVars(x, standIns),
    ];
    final motiveDomains = [
      for (final x in block.motiveDomains) abstractFVars(x, standIns),
    ];
    Expr atParams(Expr recType) {
      for (final x in rootParams) {
        recType = instantiate1Open((recType as Pi).body, x);
      }
      return recType;
    }

    // The member for each motive: one each.
    final memberOf = <int, int>{};
    for (var k = 0; k < motiveDomains.length; k++) {
      final i = domains.indexWhere((d) => d == motiveDomains[k]);
      if (i < 0 || memberOf.containsValue(i)) break;
      memberOf[k] = i;
    }
    if (memberOf.length != motiveDomains.length ||
        group.length != motiveDomains.length) {
      throw const NativeUnsupported(
        'a mutual group without exactly one definition per type of the block',
      );
    }
    // Each member's result type, closed (it does not mention `x`).
    final results = [
      for (final (i, d) in group.indexed)
        _under([domains[i]], () => _dropBVar0(_type(d.type))),
    ];
    final levels = {for (final r in results) _sortLevel(r)};
    if (levels.length != 1) {
      throw const NativeUnsupported(
        'mutual definitions whose results are in different universes',
      );
    }
    final level = levels.single;
    final motives = [
      for (var k = 0; k < motiveDomains.length; k++)
        Lam(
          KName.parse('t'),
          motiveDomains[k],
          liftLooseBVars(results[memberOf[k]!], 1),
        ),
    ];
    // The motive's universe, then the block type's own (`List.rec.{u_1,
    // u}` for a group over `List(Rose(ℕ))` alone; none for a project type).
    final recLevels = rec0.levelParams.length == typeLevels.length
        ? typeLevels
        : [level, ...typeLevels];
    // The minors' types: the recursor's at the motives.
    var recType = atParams(
      instantiateLevels(rec0.type, rec0.levelParams, recLevels),
    );
    for (final m in motives) {
      recType = instantiate1Open((recType as Pi).body, m);
    }
    final refOf = {
      for (final e in constants.entries) e.value: e.key,
      // A nested occurrence's constructors may be a prelude type's (since
      // 0.59.0: `List(Rose)`'s `List.cons`).
      for (final ctor in Prelude.inductiveConstructors.keys)
        ?_stdKernelName(ctor): ctor,
    };
    _groupMembersResolved
      ..clear()
      ..addAll([for (final d in group) d.ref]);
    final minors = <Expr>[];
    try {
      // Motive by motive, its type's constructors in order.
      for (var k = 0; k < motiveDomains.length; k++) {
        final head = appHead(motiveDomains[k]);
        final j = head is Const ? kernel[head.name] : null;
        if (j is! InductiveDecl) {
          throw const NativeUnsupported('a mutual block not compiled natively');
        }
        final i = memberOf[k]!;
        final arms = matchOf[i].arms;
        if (arms.length != j.ctors.length) {
          throw const NativeUnsupported(
            'a match other than one arm `ctor(fields) ↦ …` per constructor',
          );
        }
        for (final ctorName in j.ctors) {
          final pi = recType;
          if (pi is! Pi) throw const NativeUnsupported('an ill-formed type');
          final ctorRef = refOf[ctorName];
          final ctor = kernel[ctorName];
          if (ctorRef == null || ctor is! ConstructorDecl) {
            throw const NativeUnsupported('a constructor not compiled');
          }
          minors.add(
            _mutualMinor(
              domains[i],
              ctorRef,
              ctor,
              arms,
              pi.type,
              motiveDomains,
              [
                for (var m = 0; m < motiveDomains.length; m++)
                  group[memberOf[m]!],
              ],
              [
                for (var m = 0; m < motiveDomains.length; m++)
                  results[memberOf[m]!],
              ],
              p,
            ),
          );
          recType = instantiate1(pi.body, Sort(Level.zero));
        }
      }
    } finally {
      _groupMembersResolved.clear();
      _groupCall = null;
    }
    // Member i at motive k: the block's k-th type's recursor, or a nested
    // occurrence's (`T₀.rec_1`, …).
    final types = root.all;
    return [
      for (final (i, d) in group.indexed)
        () {
          final k = memberOf.entries.firstWhere((e) => e.value == i).key;
          final recName = k < types.length
              ? types[k].str('rec')
              : types.first.str('rec_${k - types.length + 1}');
          final name = KName.parse(d.params.last.binder.name);
          final type = Pi(name, domains[i], liftLooseBVars(results[i], 1));
          final value = Lam(
            name,
            domains[i],
            mkApp(Const(recName, recLevels), [
              for (final x in rootParams) liftLooseBVars(x, 1),
              for (final m in motives) liftLooseBVars(m, 1),
              for (final m in minors) liftLooseBVars(m, 1),
              BVar(0),
            ]),
          );
          return (type, value);
        }(),
    ];
  }

  /// The inductive block a mutual group over [domains] (the members' types:
  /// `Rose`, `Seq(Rose)`) is by recursion over, in [kernel]: its first type
  /// [root], whose recursor [rec] has a motive for every domain; the
  /// block's parameters [params], read off a domain that is a type of the
  /// block (since 0.59.0: `Rose(ℕ)` gives `ℕ`, for `Rose(α)`); the type's
  /// own universes [typeLevels] (`List.{0}`'s `0`; none for a project
  /// type), which follow the motive's in the recursor's levels; and the
  /// motives' domains [motiveDomains] at them, in order (the block's types,
  /// then its nested occurrences: `Rose ℕ`, `List (Rose ℕ)`). A domain's
  /// head may be a type of its own outside the block (`List`, a nested
  /// `Seq`), whose recursor lacks the others' motives: so the block is the
  /// one with all of them. Null when there is none, or it has indices.
  /// Shared by [mutualDefinitions] and the native mutual induction
  /// (`NativePlans`), which must agree.
  static ({
    InductiveDecl root,
    RecursorDecl rec,
    List<Expr> params,
    List<Level> typeLevels,
    List<Expr> motiveDomains,
  })?
  mutualBlockOf(KernelEnv kernel, List<Expr> domains) {
    for (final dom in domains) {
      final (head, args) = appSpine(dom);
      final t = head is Const ? kernel[head.name] : null;
      if (t is! InductiveDecl || args.length != t.numParams) continue;
      if (args.any((a) => a.hasLooseBVars)) continue;
      final first = kernel[t.all.first];
      final rec = first is InductiveDecl
          ? kernel[first.all.first.str('rec')]
          : null;
      if (first is! InductiveDecl || rec is! RecursorDecl) continue;
      // The type's own universes, as the domain has them (`List.{0}`): the
      // recursor's level parameters after the motive's (if it has one), set
      // to them, so its motives' domains compare with the members'.
      final typeLevels = (head as Const).levels;
      final lps = rec.levelParams;
      final ownStart = lps.length - typeLevels.length;
      if (ownStart < 0 || ownStart > 1) continue;
      final recType = instantiateLevels(rec.type, lps, [
        for (var i = 0; i < ownStart; i++) LParam(lps[i]),
        ...typeLevels,
      ]);
      final motiveDomains = <Expr>[];
      var raw = _afterParams(recType, args);
      var indexed = false;
      for (var k = 0; k < rec.numMotives; k++) {
        final pi = raw as Pi;
        final motiveType = pi.type;
        if (motiveType is! Pi || motiveType.type.hasLooseBVars) {
          indexed = true;
          break;
        }
        motiveDomains.add(motiveType.type);
        raw = pi.body;
      }
      if (indexed) continue;
      if (domains.every(motiveDomains.contains)) {
        return (
          root: first,
          rec: rec,
          params: args,
          typeLevels: typeLevels,
          motiveDomains: motiveDomains,
        );
      }
    }
    return null;
  }

  /// [recType] (a recursor's type) after its parameters, at [params]
  /// (closed: `instantiate1`). For [mutualBlockOf]; [_mutualMembers], whose
  /// parameters may be open, uses `instantiate1Open` itself.
  static Expr _afterParams(Expr recType, List<Expr> params) {
    for (final p in params) {
      recType = instantiate1((recType as Pi).body, p);
    }
    return recType;
  }

  /// The minor premise of the constructor [ctorRef] ([ctor] in the kernel)
  /// for [mutualDefinitions]: the arm of [arms] for it, as `λ fields ihs,
  /// body`, the binders typed as the recursor's [minorType] has them. A
  /// call `g(field)`, `g` the member about the field's type (the motive
  /// domains [motiveDomains], their members [byMotive] and results
  /// [resultsByMotive]), is that field's hypothesis. [domain] is the arm's
  /// member's own domain, which the arm is compiled under (and must not
  /// mention). Everything is open over the group's [p] shared parameters
  /// (since 0.62.0), the outermost entries of [_scope]; a call passes them
  /// on unchanged (`sizes(α, ks)`).
  Expr _mutualMinor(
    Expr domain,
    ConstRef ctorRef,
    ConstructorDecl ctor,
    List<IrMatchArm> arms,
    Expr minorType,
    List<Expr> motiveDomains,
    List<IrDefinition> byMotive,
    List<Expr> resultsByMotive,
    int p,
  ) {
    final nf = ctor.numFields;
    final np = ctor.numParams;
    // The binders' types: the fields, then the hypotheses. Each is under
    // the shared parameters and the binders before it; the arm is compiled
    // under [domain] too, between the two (dropped at the end), so each is
    // lifted past it (binder b's own binders, below b, stay).
    final types = <Expr>[];
    final names = <KName>[];
    final sharedTypes = <Expr>[];
    for (var t = minorType; t is Pi; t = t.body) {
      sharedTypes.add(t.type);
      types.add(liftLooseBVars(t.type, 1, types.length));
      names.add(t.name);
    }
    if (types.length < nf) throw const NativeUnsupported('an ill-formed type');
    final fieldTypes = types.sublist(0, nf);
    // The fields with a hypothesis (of a motive's domain), in order: a
    // field whose type mentions no earlier field, lowered to the shared
    // parameters (as the motives' domains are) to compare.
    final recursive = <int, (FVar, int)>{};
    for (var q = 0; q < nf; q++) {
      final t = sharedTypes[q];
      final k = _hasLooseBVarBelow(t, q)
          ? -1
          : motiveDomains.indexOf(
              instantiateRev(t, List.filled(q, Sort(Level.zero))),
            );
      if (k >= 0) recursive[q] = (FVar(-1 - recursive.length), k);
    }
    if (recursive.length != types.length - nf) {
      throw const NativeUnsupported(
        'a field of a mutual type other than a value of one of its types',
      );
    }
    final arm = arms.where((a) {
      final (head, args) = ir.appSpine(a.patterns.single);
      if (head is! IrConst || head.ref != ctorRef) return false;
      if (args.length != np + nf || a.vars.length != nf) return false;
      for (var q = 0; q < nf; q++) {
        final x = args[np + q];
        if (x is! IrBVar || x.index != nf - 1 - q) return false;
      }
      return true;
    }).firstOrNull;
    if (arm == null) {
      throw const NativeUnsupported(
        'a match other than one arm `ctor(fields) ↦ …` per constructor',
      );
    }
    _groupCall = (ref, args, depth) {
      if (args.length != p + 1) return null;
      // The shared parameters unchanged: parameter i is, under the arm's
      // fields and the matched value, index nf + p - i.
      for (var i = 0; i < p; i++) {
        final x = args[i];
        if (x is! IrBVar || x.index != depth + nf + p - i) return null;
      }
      final a = args.last;
      if (a is! IrBVar) return null;
      final offset = a.index - depth;
      if (offset < 0 || offset >= nf) return null;
      final hyp = recursive[nf - 1 - offset];
      if (hyp == null || byMotive[hyp.$2].ref != ref) return null;
      return hyp.$1;
    };
    final step = _withPlaceholders(
      [
        for (final (marker, k) in recursive.values)
          (marker, resultsByMotive[k], p),
      ],
      () => _under([
        domain,
      ], () => _under(fieldTypes, () => _t(arm.body, 0, null))),
    );
    // The matched value (index nf under the fields) must not be read.
    if (_mentionsBVar(step, nf)) {
      throw const NativeUnsupported(
        'an arm that mentions the matched value itself, in a mutual group',
      );
    }
    final ihs = [for (final h in recursive.values) h.$1];
    // Fields, then the hypotheses, typed as the recursor's minor has them.
    var minor = abstractFVars(liftLooseBVars(step, ihs.length), ihs);
    for (var b = types.length - 1; b >= 0; b--) {
      final name = b < nf ? KName.parse(arm.vars[b].name) : names[b];
      minor = Lam(name, types[b], minor);
    }
    // Under the matched value: drop that binder (it is not mentioned).
    return _dropBVar0(minor);
  }

  /// [e], built under one binder it does not mention, without it: its
  /// looser variables lowered by one. For [mutualDefinitions], whose
  /// results and minors are compiled under a member's matched value.
  static Expr _dropBVar0(Expr e) => instantiateRev(e, [Sort(Level.zero)]);

  /// The members of the `mutual definition` group [group] that [d] is
  /// compiled with natively ([mutualDefinitions]): those it reaches by
  /// calls in either direction (`size` and `sizeF`, not `sum` and `sumF`
  /// written in the same run), in source order. Lean takes the run as one
  /// block; the block recursor needs one function per type, so each such
  /// component is compiled on its own. For `buildNative` and offline
  /// linking, which must compile alike.
  static List<IrDefinition> mutualComponentOf(
    IrDefinition d,
    List<IrDefinition> group,
  ) {
    final refs = {for (final m in group) m.ref};
    final calls = <ConstRef, Set<ConstRef>>{
      for (final m in group) m.ref: <ConstRef>{},
    };
    for (final m in group) {
      ir.visitTerm(m.value, (t, _) {
        if (t is IrConst && refs.contains(t.ref) && t.ref != m.ref) {
          calls[m.ref]!.add(t.ref);
          calls[t.ref]!.add(m.ref);
        }
      });
    }
    final reached = <ConstRef>{d.ref};
    final pending = [d.ref];
    while (pending.isNotEmpty) {
      for (final next in calls[pending.removeLast()]!) {
        if (reached.add(next)) pending.add(next);
      }
    }
    return [
      for (final m in group)
        if (reached.contains(m.ref)) m,
    ];
  }

  /// Whether the IR term [t] mentions the bound variable [index] (from its
  /// top). For [mutualDefinitions]' check that a result type does not
  /// depend on the matched value.
  static bool _mentionsBVarIr(IrTerm t, int index) {
    var found = false;
    ir.visitTerm(t, (x, depth) {
      if (x is IrBVar && x.index == index + depth) found = true;
    });
    return found;
  }

  /// Whether [_inductiveRec] (or, for an indexed family, [_indexedRec])
  /// can compile a `match` on [ind]: one motive, and every recursive field
  /// the type itself (`left: Tree(α)`, `xs: Vec(α, n)`), whose hypothesis
  /// is a plain value, or (since 0.49.0) a function into it (`f: ℕ → T`,
  /// a reflexive field, whose hypothesis is a function). Not a mutual type
  /// (other motives), nor a nested one (`List(Rose)`: the auxiliary types'
  /// motives and minors). For [definition].
  static bool _simplyRecursive(IrInductive ind) {
    if (ind.mutual) return false;
    for (final c in ind.constructors) {
      for (final f in c.fields) {
        final t = f.binder.type;
        if (!_mentions(t, ind.ref)) continue;
        if (_reflexiveArity(t, ind.ref) == null) return false;
      }
    }
    return true;
  }

  /// For a field type [t] that is the type [ref] itself (`l: Tree(α)`), 0;
  /// for a function into it (since 0.49.0, a reflexive field: `f: ℕ →
  /// Ord`), its number of arguments, their types not mentioning [ref].
  /// Null for any other field (`List(Rose)`: nested). Its hypothesis is a
  /// value, or a function of those arguments. For [_simplyRecursive],
  /// [_inductiveRec], and [_indexedRec] (which refuses a reflexive field).
  static int? _reflexiveArity(IrTerm t, ConstRef ref) {
    var arity = 0;
    while (t is IrPi) {
      if (_mentions(t.binder.type, ref)) return null;
      t = t.body;
      arity++;
    }
    final (head, _) = ir.appSpine(t);
    return head is IrConst && head.ref == ref ? arity : null;
  }

  /// The inductive type [ref] a `match` compiles against: a compiled
  /// project one ([inductives]) or (since 0.59.0) a prelude one, `List`,
  /// when [env] declares its Lean type. For [definition].
  IrInductive? _inductiveOf(ConstRef ref) =>
      inductives[ref] ??
      (Prelude.inductives[ref] != null && _stdKernelName(ref) != null
          ? Prelude.inductives[ref]
          : null);

  /// The kernel name of the prelude constant [ref] (`List.cons`), when
  /// [env] declares it; null otherwise. For prelude inductives and their
  /// constructors, which [constants] (project constants only) leaves out.
  KName? _stdKernelName(ConstRef ref) {
    final entry = ref.isStd ? Prelude.byRef(ref) : null;
    if (entry == null) return null;
    final name = KName.parse(entry.leanConstant);
    return env?[name] == null ? null : name;
  }

  /// The kernel name of the inductive type or constructor [ref]: a project
  /// one's from [constants], a prelude one's from [_stdKernelName]. Used by
  /// [_inductiveRec] for the matched type's recursor (`List.rec`).
  KName? _kernelNameOf(ConstRef ref) => constants[ref] ?? _stdKernelName(ref);

  /// The prelude constructor heading [t] (`cons(x, xs)`'s `List.cons`,
  /// one of [Prelude.inductiveConstructors]), when [env] declares it; null
  /// otherwise. The guard of [_t]'s constructor case, which gives it its
  /// universe (project constructors have none).
  ConstRef? _stdConstructorHead(IrTerm t) {
    final (head, _) = ir.appSpine(t);
    if (head is! IrConst ||
        !Prelude.inductiveConstructors.containsKey(head.ref)) {
      return null;
    }
    return _stdKernelName(head.ref) == null ? null : head.ref;
  }

  /// The kernel declarations of a project inductive type [d] named
  /// [self]: [inductiveBlock] for a block of one.
  (InductiveDecl, List<ConstructorDecl>) inductive(IrInductive d, KName self) {
    final (types, ctors) = inductiveBlock([d], [self]);
    return (types.single, ctors);
  }

  /// The kernel declarations of a block of project inductive types [ds]
  /// named [selves]: one type for an ordinary type, several for a `mutual`
  /// group (in source order, as Lean's `mutual … end`). The types and their
  /// constructors (named as Lean names them) go to
  /// [Kernel.addInductiveBlock]; the kernel then generates the recursors.
  /// Registers them in [constants] and [inductives].
  ///
  /// - **Indexed families** (`Vec(α) → ℕ → Type`): the type former has
  ///   the indices after the parameters, and a constructor with a result
  ///   type (`cons(…) → Vec(α, n + 1)`) builds that.
  /// - **Nested** occurrences (`node(children: List(Rose))`) are left to
  ///   the kernel, which eliminates them into auxiliary types.
  /// - Binder infos are the source's (`{n ∈ ℕ}` is implicit). The type's
  ///   parameters are implicit in its constructors, as Lean makes them
  ///   (`Tree.leaf : {α : Type} → Tree α`): digests include binder infos.
  ///
  /// The derived flags (`isRec`, `isReflexive`, `numNested`) are this
  /// compilation's best guess; the kernel computes and checks them, and
  /// offline linking takes them from the certified type, which the kernel
  /// already checked.
  (List<InductiveDecl>, List<ConstructorDecl>) inductiveBlock(
    List<IrInductive> ds,
    List<KName> selves,
  ) {
    // Inside the try: a later member failing must not leave the earlier
    // members' sorts behind (the elaborator is shared across modules).
    try {
      // The block's sorts, for its constructors' fields
      // ([_blockSortsCache]).
      final paramTypes = _telescope(ds.first.params);
      for (var k = 0; k < ds.length; k++) {
        var s = _under(paramTypes, () => _type(ds[k].type));
        while (s is Pi) {
          s = s.body;
        }
        if (s is Sort) _blockSortsCache[selves[k]] = s.level;
      }
      return _compileBlock(ds, selves);
    } finally {
      for (final s in selves) {
        _blockSortsCache.remove(s);
      }
    }
  }

  /// [inductiveBlock]'s compilation, with the block's sorts registered.
  (List<InductiveDecl>, List<ConstructorDecl>) _compileBlock(
    List<IrInductive> ds,
    List<KName> selves,
  ) {
    final np = ds.first.params.length;
    // Every member is compiled under the first one's parameters, so they
    // must be the same parameters (names, types and binder infos), not
    // just as many: else a member would silently get the first's types.
    // (ProofLang's elaborator does not check that they agree.)
    final firstTypes = _telescope(ds.first.params);
    for (final d in ds.skip(1)) {
      final types = d.params.length == np ? _telescope(d.params) : null;
      var same = types != null;
      for (var p = 0; same && p < np; p++) {
        final ours = ds.first.params[p].binder, theirs = d.params[p].binder;
        same =
            ours.name == theirs.name &&
            ours.info == theirs.info &&
            firstTypes[p] == types![p];
      }
      if (!same) {
        throw const NativeUnsupported(
          'a mutual block whose types have different parameters',
        );
      }
    }
    for (var i = 0; i < ds.length; i++) {
      constants[ds[i].ref] = selves[i];
      inductives[ds[i].ref] = ds[i];
    }
    final params = ds.first.params;
    final paramTypes = _telescope(params);
    final types = <InductiveDecl>[];
    final ctors = <ConstructorDecl>[];
    var isRec = false, isReflexive = false;
    // Whether [t] mentions a type of the block.
    bool mentionsBlock(Expr t) => selves.any((s) => mentionsConst(t, s));
    for (var k = 0; k < ds.length; k++) {
      final d = ds[k], self = selves[k];
      final former = _under(paramTypes, () => _type(d.type));
      final typeExpr = _wrapEntries(params, paramTypes, former);
      final typeCtors = <KName>[];
      _under(paramTypes, () {
        for (var i = 0; i < d.constructors.length; i++) {
          final c = d.constructors[i];
          final ref = ConstRef(d.ref.module, '${d.ref.name}.${c.name}');
          final name = KName.parse(LeanNames.declaration(ref));
          constants[ref] = name;
          typeCtors.add(name);
          final fieldTypes = _telescope(c.fields);
          final nf = fieldTypes.length;
          for (final t in fieldTypes) {
            if (!mentionsBlock(t)) continue;
            isRec = true;
            // A function returning the type (`f: ℕ → T`): reflexive.
            if (t is Pi) isReflexive = true;
          }
          final result = c.result == null
              ? mkApp(Const(self, const []), [
                  for (var p = 0; p < np; p++) BVar(nf + np - 1 - p),
                ])
              : _under(fieldTypes, () => _type(c.result!));
          ctors.add(
            ConstructorDecl(
              name,
              const [],
              _wrap(
                params,
                paramTypes,
                _wrapEntries(c.fields, fieldTypes, result),
                (n, t, b) => Pi(n, t, b, BinderInfo.implicit),
              ),
              induct: self,
              index: i,
              numParams: np,
              numFields: nf,
            ),
          );
        }
      });
      types.add(
        InductiveDecl(
          self,
          const [],
          typeExpr,
          numParams: np,
          numIndices: _countPis(former),
          all: selves,
          ctors: typeCtors,
          isRec: false,
          isReflexive: false,
          numNested: 0,
        ),
      );
    }
    // The flags are the block's.
    return (
      [
        for (final t in types)
          InductiveDecl(
            t.name,
            t.levelParams,
            t.type,
            numParams: t.numParams,
            numIndices: t.numIndices,
            all: t.all,
            ctors: t.ctors,
            isRec: isRec,
            isReflexive: isReflexive,
            numNested: 0,
          ),
      ],
      ctors,
    );
  }

  /// The `mutual` group [d] belongs to among its module's declarations
  /// [decls]: the consecutive mutual inductive types around it, in source
  /// order (just [d] when it is not mutual), as Lean's `mutual … end`
  /// declares them together. For [inductiveBlock]'s callers: the native
  /// build and offline linking.
  static List<IrInductive> mutualGroupOf(List<IrDecl> decls, IrInductive d) {
    if (!d.mutual) return [d];
    final at = decls.indexOf(d);
    bool member(int i) =>
        i >= 0 &&
        i < decls.length &&
        decls[i] is IrInductive &&
        (decls[i] as IrInductive).mutual;
    var lo = at, hi = at;
    while (member(lo - 1)) {
      lo--;
    }
    while (member(hi + 1)) {
      hi++;
    }
    return [for (var i = lo; i <= hi; i++) decls[i] as IrInductive];
  }

  /// The number of Πs in front of [type] (an indexed family's indices,
  /// before its sort). For [inductiveBlock].
  static int _countPis(Expr type) {
    var n = 0;
    while (type is Pi) {
      n++;
      type = type.body;
    }
    return n;
  }

  /// [body] under Πs named as [entries], of [types], each with its entry's
  /// binder info (`{n ∈ ℕ}` implicit, `[inst]` instance): as Lean declares
  /// a constructor's fields, whose digest includes them. For
  /// [inductiveBlock].
  static Expr _wrapEntries(
    List<IrContextEntry> entries,
    List<Expr> types,
    Expr body,
  ) {
    for (var i = entries.length - 1; i >= 0; i--) {
      body = Pi(
        KName.parse(entries[i].binder.name),
        types[i],
        body,
        _binderInfo(entries[i].binder.info.name),
      );
    }
    return body;
  }

  /// The kernel declarations of a project structure (or class) [d] named
  /// [self], as Lean declares it: the one-constructor type, its constructor
  /// `S.mk` (the parameters implicit), and one projection definition per
  /// field, `S.f := λ params self, self.i` with `abbrev` hints. For linking
  /// a certificate's structure to ProofLang's ([inductive] for types).
  ///
  /// - **Parents** (`Ext extends Base`) are Lean's subobject fields
  ///   `toBase : Base args`, first; then the structure's own fields. The
  ///   IR flattens the inherited fields into [IrStructure.fields], so those
  ///   are skipped here; the parents' declarations come from [structures].
  /// - A **class**'s projections take `self` as an instance argument
  ///   (`Pointed.point : {α : Type} → [self : Pointed α] → α`).
  ///
  /// Not supported: own fields whose type depends on an earlier field.
  (InductiveDecl, ConstructorDecl, List<DefinitionDecl>) structure(
    IrStructure d,
    KName self,
  ) {
    final np = d.params.length;
    final paramTypes = _telescope(d.params);
    final type = _wrap(
      d.params,
      paramTypes,
      Sort(_level(d.sort.level)),
      Pi.new,
    );
    final ctorName = self.str('mk');
    // The IR's (flattened) field types, each under the parameters and the
    // fields before it.
    final flatTypes = _under(paramTypes, () {
      final types = <Expr>[];
      for (final f in d.fields) {
        types.add(_under(types, () => _type(f.type)));
      }
      return types;
    });
    for (var i = 0; i < flatTypes.length; i++) {
      if (_hasLooseBVarBelow(flatTypes[i], i)) {
        throw const NativeUnsupported('fields depending on earlier fields');
      }
    }
    // Lean's fields, each type under the parameters only (no field depends
    // on another, checked above): a `toParent` subobject per parent, then
    // the fields after the inherited ones.
    final dummies = [
      for (var i = 0; i < flatTypes.length; i++) FVar(-2000000 - i),
    ];
    final leanFields = <(String, Expr, BinderInfo)>[];
    var inherited = 0;
    final inheritedNames = <String>{};
    for (final parent in d.parents) {
      final (head, _) = ir.appSpine(parent);
      final parentDecl = head is IrConst ? structures[head.ref] : null;
      if (parentDecl == null) {
        throw const NativeUnsupported(
          'a parent that is not a project structure',
        );
      }
      // Overlapping parents (a diamond) share fields: Lean then copies the
      // second parent's fields instead of a subobject.
      for (final f in parentDecl.fields) {
        if (!inheritedNames.add(f.name)) {
          throw const NativeUnsupported('parents with overlapping fields');
        }
      }
      inherited += parentDecl.fields.length;
      leanFields.add((
        'to${parentDecl.ref.name.split('.').last}',
        _under(paramTypes, () => _type(parent)),
        // A class's class parent is an instance field, as Lean binds it
        // (`Ext.mk : {α} → [toBase : Base α] → …`).
        d.isClass && parentDecl.isClass
            ? BinderInfo.instImplicit
            : BinderInfo.defaultInfo,
      ));
    }
    for (var i = inherited; i < flatTypes.length; i++) {
      leanFields.add((
        d.fields[i].name,
        instantiateRev(flatTypes[i], dummies.sublist(0, i)),
        BinderInfo.defaultInfo,
      ));
    }
    final nf = leanFields.length;
    Expr selfType(int under) => mkApp(Const(self, const []), [
      for (var p = 0; p < np; p++) BVar(under + np - 1 - p),
    ]);
    // The constructor: Π {params} (fields), S params (field i under the i
    // fields before it).
    var ctorBody = selfType(nf);
    for (var i = nf - 1; i >= 0; i--) {
      final (name, t, info) = leanFields[i];
      ctorBody = Pi(KName.parse(name), liftLooseBVars(t, i), ctorBody, info);
    }
    final ctor = ConstructorDecl(
      ctorName,
      const [],
      _wrap(
        d.params,
        paramTypes,
        ctorBody,
        (n, t, b) => Pi(n, t, b, BinderInfo.implicit),
      ),
      induct: self,
      index: 0,
      numParams: np,
      numFields: nf,
    );
    // The projections: Π {params} (self : S params), fieldType (under
    // self).
    final projections = <DefinitionDecl>[];
    for (var i = 0; i < nf; i++) {
      final (fieldName, t, _) = leanFields[i];
      final fieldType = liftLooseBVars(t, 1);
      final selfName = KName.parse('self');
      final selfInfo = d.isClass
          ? BinderInfo.instImplicit
          : BinderInfo.defaultInfo;
      final projType = _wrap(
        d.params,
        paramTypes,
        Pi(selfName, selfType(0), fieldType, selfInfo),
        (n, t, b) => Pi(n, t, b, BinderInfo.implicit),
      );
      // As Lean makes it: a class's value takes its parameters as default
      // binders (`fun α [self] => self.1`), a structure's as implicit
      // (`fun {α} self => self.1`); the digest includes binder infos.
      final projValue = _wrap(
        d.params,
        paramTypes,
        Lam(selfName, selfType(0), Proj(self, i, BVar(0)), selfInfo),
        (n, t, b) => Lam(
          n,
          t,
          b,
          d.isClass ? BinderInfo.defaultInfo : BinderInfo.implicit,
        ),
      );
      projections.add(
        DefinitionDecl(
          self.str(fieldName),
          const [],
          projType,
          projValue,
          const AbbrevHints(),
        ),
      );
    }
    return (
      InductiveDecl(
        self,
        const [],
        type,
        numParams: np,
        numIndices: 0,
        all: [self],
        ctors: [ctorName],
        isRec: false,
        isReflexive: false,
        numNested: 0,
      ),
      ctor,
      projections,
    );
  }

  /// `T.rec params (λ t, R) minor₁ … minorₖ t`, for a `match t:` on a
  /// value of the native inductive type [ind] with one arm per
  /// constructor, `ctor(x₁, …, xₙ) ↦ body`. A recursive call
  /// `self(…, xᵢ, …)` on a recursive field, every other argument the
  /// definition's own parameter, becomes that field's induction
  /// hypothesis. Runs under the definition's parameters ([_scope]).
  Expr _inductiveRec(
    IrDefinition d,
    KName self,
    int j,
    List<IrMatchArm> arms,
    Expr result,
    IrInductive ind,
  ) {
    final n = d.params.length;
    final matched = n - 1 - j;
    final np = ind.params.length;
    // The matched parameter's type, elaborated where it is declared
    // (under the parameters before it), then lifted under all of them.
    final tyApp = liftLooseBVars(
      _under(
        _scope.sublist(_scope.length - n, _scope.length - n + matched),
        () => _type(d.params[matched].binder.type),
      ),
      n - matched,
    );
    final (tyHead, tyArgs) = appSpine(tyApp);
    if (tyArgs.length != np) {
      throw const NativeUnsupported('a partially applied inductive type');
    }
    final indName = _kernelNameOf(ind.ref)!;
    final minors = <Expr>[];
    // Whether an arm reads the matched value itself, and whether one makes
    // a recursive call: see the check after the loop.
    var readsMatched = false, recurses = false;
    for (final c in ind.constructors) {
      final ctorRef = ConstRef(ind.ref.module, '${ind.ref.name}.${c.name}');
      final nf = c.fields.length;
      final arm = arms.where((a) {
        final (head, args) = ir.appSpine(a.patterns.single);
        if (head is! IrConst || head.ref != ctorRef) return false;
        if (args.length != np + nf || a.vars.length != nf) return false;
        for (var q = 0; q < nf; q++) {
          final x = args[np + q];
          if (x is! IrBVar || x.index != nf - 1 - q) return false;
        }
        return true;
      }).firstOrNull;
      if (arm == null || arms.length != ind.constructors.length) {
        throw const NativeUnsupported(
          'a match other than one arm `ctor(fields) ↦ …` per constructor',
        );
      }
      final fieldTypes = <Expr>[];
      for (final v in arm.vars) {
        fieldTypes.add(_under(fieldTypes, () => _type(v.type)));
      }
      // The recursive fields, by field index, each with its marker and (a
      // reflexive field, since 0.49.0) its arguments' types: the
      // hypothesis is then a function of them (`ih : ∀ n, R`).
      final recursive = <int, FVar>{};
      final domainsOf = <int, List<Expr>>{};
      for (var q = 0; q < nf; q++) {
        final arity = _reflexiveArity(c.fields[q].binder.type, ind.ref);
        if (arity == null) continue;
        recursive[q] = FVar(-1 - recursive.length);
        final domains = <Expr>[];
        var t = fieldTypes[q];
        for (var a = 0; a < arity; a++) {
          // Arguments over closed types only (`ℕ`): the hypothesis is typed
          // under the definition's parameters.
          if (t is! Pi || t.type.hasLooseBVars) {
            throw const NativeUnsupported(
              'a reflexive field whose arguments depend on others',
            );
          }
          domains.add(t.type);
          t = t.body;
        }
        domainsOf[q] = domains;
      }
      // The hypothesis' type: R, under the field's arguments.
      Expr ihType(int q, int lift) {
        final domains = domainsOf[q]!;
        Expr r = liftLooseBVars(result, lift + domains.length);
        for (var a = domains.length - 1; a >= 0; a--) {
          r = Pi(KName.parse('a'), domains[a], r);
        }
        return r;
      }

      final step = _withPlaceholders(
        [for (final q in recursive.keys) (recursive[q]!, ihType(q, 0), n)],
        () => _under(
          fieldTypes,
          () => _t(arm.body, 0, (args, depth) {
            if (args.length != n) return null;
            FVar? marker;
            var markerArgs = const <IrTerm>[];
            for (var i = 0; i < n; i++) {
              final a = args[i];
              if (i == matched) {
                // A recursive field q (index depth + (nf - 1 - q)), or a
                // reflexive one applied to its arguments (`f(n)`).
                final (fh, fargs) = ir.appSpine(a);
                if (fh is! IrBVar) return null;
                final offset = fh.index - depth;
                if (offset < 0 || offset >= nf) return null;
                final q = nf - 1 - offset;
                marker = recursive[q];
                if (marker == null) return null;
                if (fargs.length != domainsOf[q]!.length) return null;
                markerArgs = fargs;
              } else if (a is! IrBVar || a.index != depth + nf + (n - 1 - i)) {
                return null;
              }
            }
            if (marker == null || markerArgs.isEmpty) return marker;
            return mkApp(marker, [
              for (final x in markerArgs) _t(x, depth, null),
            ]);
          }, self: d.ref),
        ),
      );
      // Under the fields, the matched parameter is index nf + j (see the
      // check after the loop).
      if (_mentionsBVar(step, nf + j)) readsMatched = true;
      final ihs = recursive.values.toList();
      final ihFields = recursive.keys.toList();
      if (ihs.any((m) => _mentionsFVar(step, m))) recurses = true;
      // Fields, then one hypothesis per recursive field (of type R, or a
      // function into it, under the fields and the hypotheses before it).
      var minor = abstractFVars(liftLooseBVars(step, ihs.length), ihs);
      for (var q = ihs.length - 1; q >= 0; q--) {
        minor = Lam(KName.parse('ih'), ihType(ihFields[q], nf + q), minor);
      }
      for (var q = nf - 1; q >= 0; q--) {
        minor = Lam(KName.parse(arm.vars[q].name), fieldTypes[q], minor);
      }
      minors.add(minor);
    }
    // A recursive call runs the minors at subterms, where the matched
    // parameter would still read the value at the top, not the subterm
    // (`leaf ↦ size(t)` deep in a tree): a different function than Lean's
    // (since 0.48.0, as [_natRec] checks). Without one, every minor runs
    // at the top only, where the two agree.
    if (readsMatched && recurses) {
      throw const NativeUnsupported(
        'an arm that mentions the matched value itself, in a recursive match',
      );
    }
    final motive = Lam(KName.parse('t'), tyApp, liftLooseBVars(result, 1));
    // A proposition with several constructors eliminates into `Prop` only:
    // its recursor has no universe of its own (the kernel then checks that
    // the result is a proposition).
    final rec = env?[indName.str('rec')];
    // The motive's universe, then the type's own (a prelude type's: `List.rec.{u_1, u}` at `List.{u} α`; a project type has none).
    final typeLevels = tyHead is Const ? tyHead.levels : const <Level>[];
    final levels = rec is RecursorDecl && rec.levelParams.isEmpty
        ? const <Level>[]
        : [_sortLevel(result), ...typeLevels];
    return mkApp(Const(indName.str('rec'), levels), [
      ...tyArgs,
      motive,
      ...minors,
      BVar(j),
    ]);
  }

  /// `T.rec params motives minors t` (since 0.62.0) for a `match t:` that
  /// does not recurse, on a value of a mutual or nested type [ind]
  /// (`label(r: Rose(ℕ))`, `Rose` inside `List(Rose)`), one arm per
  /// constructor `ctor(fields) ↦ …`. The recursor of [ind]'s block has a
  /// motive per type of the block and nested occurrence: [ind]'s is `λ t,
  /// R`, every other `λ _, PUnit` (its minors `PUnit.unit`), and [ind]'s
  /// minors are the arms under the fields, their hypotheses unused. The
  /// block's parameters may be open (`isLeaf(α: Type, r: Rose(α))`): the
  /// recursor's type is read at stand-ins for the definition's parameters
  /// (as [_indexedRec]'s), abstracted back. For [definition].
  Expr _casesRec(
    IrDefinition d,
    int j,
    List<IrMatchArm> arms,
    Expr result,
    IrInductive ind,
  ) {
    final kernel = env;
    final indName = constants[ind.ref];
    final rec = indName == null ? null : kernel?[indName.str('rec')];
    if (kernel == null || rec is! RecursorDecl || rec.numIndices != 0) {
      throw const NativeUnsupported('a mutual or nested type not compiled');
    }
    final n = d.params.length;
    final matched = n - 1 - j;
    final np = ind.params.length;
    final tyApp = liftLooseBVars(
      _under(
        _scope.sublist(_scope.length - n, _scope.length - n + matched),
        () => _type(d.params[matched].binder.type),
      ),
      n - matched,
    );
    final (_, tyArgs) = appSpine(tyApp);
    if (tyArgs.length != np || rec.numParams != np) {
      throw const NativeUnsupported('a partially applied inductive type');
    }
    // Closed at stand-ins for the definition's parameters, and back.
    final standIns = [for (var i = 0; i < n; i++) FVar(_standInBase - i)];
    Expr closed(Expr e) => instantiateRev(e, standIns);
    Expr open(Expr e) => abstractFVars(e, standIns);
    final level = _sortLevel(result);
    final levels = rec.levelParams.isEmpty ? const <Level>[] : [level];
    final unitType = Const(KName.parse('PUnit'), [level]);
    final unit = Const(KName.parse('PUnit.unit'), [level]);
    if (kernel[unitType.name] == null) {
      throw const NativeUnsupported('PUnit not in the kernel');
    }
    var recType = instantiateLevels(rec.type, rec.levelParams, levels);
    for (final p in tyArgs) {
      if (recType is! Pi) throw const NativeUnsupported('an ill-formed type');
      recType = instantiate1(recType.body, closed(p));
    }
    // The motives, in order; [ind]'s is the one at the matched type.
    final closedType = closed(tyApp);
    final motiveDomains = <Expr>[];
    final motives = <Expr>[];
    var own = -1;
    for (var k = 0; k < rec.numMotives; k++) {
      final pi = recType;
      if (pi is! Pi || pi.type is! Pi) {
        throw const NativeUnsupported('an ill-formed type');
      }
      final domain = (pi.type as Pi).type;
      motiveDomains.add(domain);
      final isOwn = own < 0 && domain == closedType;
      if (isOwn) own = k;
      final motive = Lam(
        KName.parse('t'),
        domain,
        isOwn ? liftLooseBVars(closed(result), 1) : unitType,
      );
      motives.add(open(motive));
      recType = instantiate1(pi.body, motive);
    }
    if (own < 0) {
      throw const NativeUnsupported('a type not among its recursor motives');
    }
    const oneArmEach = NativeUnsupported(
      'a match other than one arm `ctor(fields) ↦ …` per constructor',
    );
    if (arms.length != ind.constructors.length) throw oneArmEach;
    // The minors, motive by motive, a constructor of its domain's type each.
    final minors = <Expr>[];
    for (var k = 0; k < motiveDomains.length; k++) {
      final domainHead = appHead(motiveDomains[k]);
      final type = domainHead is Const ? kernel[domainHead.name] : null;
      if (type is! InductiveDecl) {
        throw const NativeUnsupported('a nested type not in the kernel');
      }
      for (var c = 0; c < type.ctors.length; c++) {
        final pi = recType;
        if (pi is! Pi) throw const NativeUnsupported('an ill-formed type');
        // The minor's binders (fields, then hypotheses), opened back as a
        // whole, so each type's stand-ins count the binders before it.
        final binderTypes = <Expr>[];
        final binderNames = <KName>[];
        for (var t = open(pi.type); t is Pi; t = t.body) {
          binderTypes.add(t.type);
          binderNames.add(t.name);
        }
        Expr body;
        if (k != own) {
          body = unit;
        } else {
          final ctor = ind.constructors[c];
          final ctorRef = ConstRef(
            ind.ref.module,
            '${ind.ref.name}.${ctor.name}',
          );
          final nf = ctor.fields.length;
          final arm = arms.where((a) {
            final (head, args) = ir.appSpine(a.patterns.single);
            if (head is! IrConst || head.ref != ctorRef) return false;
            if (args.length != np + nf || a.vars.length != nf) return false;
            for (var q = 0; q < nf; q++) {
              final x = args[np + q];
              if (x is! IrBVar || x.index != nf - 1 - q) return false;
            }
            return true;
          }).firstOrNull;
          if (arm == null || binderTypes.length < nf) throw oneArmEach;
          final fieldTypes = binderTypes.sublist(0, nf);
          final step = _under(fieldTypes, () => _t(arm.body, 0, null));
          body = liftLooseBVars(step, binderTypes.length - nf);
        }
        Expr minor = body;
        for (var b = binderTypes.length - 1; b >= 0; b--) {
          minor = Lam(binderNames[b], binderTypes[b], minor);
        }
        minors.add(minor);
        recType = instantiate1(pi.body, closed(minor));
      }
    }
    return mkApp(Const(indName!.str('rec'), levels), [
      ...tyArgs,
      ...motives,
      ...minors,
      BVar(j),
    ]);
  }

  /// The first id of [_indexedRec]'s stand-ins for the definition's
  /// parameters (downwards), apart from the recursive calls' markers
  /// (`-1`, `-2`, …).
  static const _standInBase = -100000;

  /// `T.rec params (λ k₁ … kₘ (t : T params k₁ … kₘ), R) minor₁ … minorₖ
  /// indices t` (since 0.48.0), for a `match t:` on a value of the indexed
  /// family [ind] (`v: Vec(α, n)`), one arm per constructor. As
  /// [_inductiveRec], a recursive call on a recursive field becomes its
  /// induction hypothesis. What makes it an indexed family:
  /// - the matched value's indices must be distinct parameters of the
  ///   definition (`{n ∈ ℕ}`), and nothing else may depend on them or on
  ///   the matched value: the motive generalizes them, so the result type
  ///   `R` must be the same at every index (`ℕ`, not `Vec(α, n)`);
  /// - a constructor's implicit fields (`cons({n ∈ ℕ}, x, xs)`'s `n`) are
  ///   bound by the minor but not by the arm, whose pattern leaves them
  ///   out (a hole): the arm's body is re-indexed to all the fields;
  /// - a recursive call's index arguments are left to inference (holes):
  ///   they can only be the field's own indices, which the hypothesis
  ///   already has.
  ///
  /// The fields' kernel types come from the constructor's kernel type at
  /// the matched type's parameters. Those parameters are open terms (over
  /// the definition's parameters), and the kernel's instantiation takes
  /// closed ones: the definition's parameters are replaced by stand-in
  /// variables around it, then abstracted back. For [definition].
  Expr _indexedRec(
    IrDefinition d,
    int j,
    List<IrMatchArm> arms,
    Expr result,
    IrInductive ind,
  ) {
    final kernel = env;
    final indName = constants[ind.ref]!;
    final indDecl = kernel?[indName];
    final rec = kernel?[indName.str('rec')];
    if (kernel == null || indDecl is! InductiveDecl || rec is! RecursorDecl) {
      throw const NativeUnsupported('an indexed family not in the kernel');
    }
    final n = d.params.length;
    final matched = n - 1 - j;
    final np = ind.params.length;
    final ni = indDecl.numIndices;
    final tyApp = liftLooseBVars(
      _under(
        _scope.sublist(_scope.length - n, _scope.length - n + matched),
        () => _type(d.params[matched].binder.type),
      ),
      n - matched,
    );
    final (_, tyArgs) = appSpine(tyApp);
    if (tyArgs.length != np + ni) {
      throw const NativeUnsupported('a partially applied inductive type');
    }
    const notGeneral = NativeUnsupported(
      'a match on an indexed family whose indices are not distinct '
      'parameters that nothing else depends on',
    );
    // The definition's parameters (by position) that are the indices.
    final indexParams = <int>[];
    for (final a in tyArgs.sublist(np)) {
      final pos = a is BVar ? n - 1 - a.index : -1;
      if (pos < 0 || pos >= matched || indexParams.contains(pos)) {
        throw notGeneral;
      }
      indexParams.add(pos);
    }
    // Under all the parameters, parameter p is index n - 1 - p.
    final generalized = [...indexParams, matched];
    for (final p in generalized) {
      if (_mentionsBVar(result, n - 1 - p)) throw notGeneral;
      for (final a in tyArgs.take(np)) {
        if (_mentionsBVar(a, n - 1 - p)) throw notGeneral;
      }
    }
    // Another parameter's type (under the parameters before it) must not
    // mention them: a recursive call could not pass it unchanged.
    for (var p = 0; p < n; p++) {
      if (generalized.contains(p)) continue;
      final type = _scope[_scope.length - n + p];
      for (final g in generalized) {
        if (g < p && _mentionsBVar(type, p - 1 - g)) throw notGeneral;
      }
    }
    final standIns = [for (var i = 0; i < n; i++) FVar(_standInBase - i)];
    final closedParams = [
      for (final a in tyArgs.take(np)) instantiateRev(a, standIns),
    ];
    // [type]'s Πs instantiated with the closed parameters, then the
    // stand-ins abstracted back: a telescope under the definition's
    // parameters.
    Expr afterParams(Expr type) {
      for (final p in closedParams) {
        if (type is! Pi) throw const NativeUnsupported('an ill-formed type');
        type = instantiateRev(type.body, [p]);
      }
      return abstractFVars(type, standIns);
    }

    // The motive: λ over the indices (their types from the type former),
    // then `t : T params k₁ … kₘ`, then `R` (lifted past them).
    final indexTypes = <Expr>[];
    var former = afterParams(indDecl.type);
    for (var k = 0; k < ni; k++) {
      if (former is! Pi) throw const NativeUnsupported('an ill-formed type');
      indexTypes.add(former.type);
      former = former.body;
    }
    Expr motive = Lam(
      KName.parse('t'),
      mkApp(Const(indName, const []), [
        for (final a in tyArgs.take(np)) liftLooseBVars(a, ni),
        for (var k = 0; k < ni; k++) BVar(ni - 1 - k),
      ]),
      liftLooseBVars(result, ni + 1),
    );
    for (var k = ni - 1; k >= 0; k--) {
      motive = Lam(KName.parse('k'), indexTypes[k], motive);
    }
    const oneArmEach = NativeUnsupported(
      'a match other than one arm `ctor(fields) ↦ …` per constructor',
    );
    if (arms.length != ind.constructors.length) throw oneArmEach;
    // Whether an arm reads the matched value or an index, and whether one
    // makes a recursive call: see the check after the loop.
    var readsGeneralized = false, recurses = false;
    final minors = <Expr>[];
    for (final c in ind.constructors) {
      final ctorRef = ConstRef(ind.ref.module, '${ind.ref.name}.${c.name}');
      final ctorDecl = kernel[constants[ctorRef]!];
      if (ctorDecl is! ConstructorDecl) throw oneArmEach;
      final nf = ctorDecl.numFields;
      final fieldTypes = <Expr>[];
      var telescope = afterParams(ctorDecl.type);
      for (var q = 0; q < nf; q++) {
        if (telescope is! Pi) {
          throw const NativeUnsupported('an ill-formed type');
        }
        fieldTypes.add(telescope.type);
        telescope = telescope.body;
      }
      // The arm, and the fields its variables bind (in order): an
      // implicit field may be left out (a hole in the pattern).
      List<int>? bound(IrMatchArm a) {
        final (head, args) = ir.appSpine(a.patterns.single);
        if (head is! IrConst || head.ref != ctorRef) return null;
        if (args.length != np + nf || c.fields.length != nf) return null;
        final fields = <int>[];
        for (var q = 0; q < nf; q++) {
          final x = args[np + q];
          if (x is IrHole &&
              c.fields[q].binder.info == irt.BinderInfo.implicit) {
            continue;
          }
          if (x is! IrBVar) return null;
          fields.add(q);
        }
        final k = fields.length;
        if (a.vars.length != k) return null;
        for (var e = 0; e < k; e++) {
          final x = args[np + fields[e]] as IrBVar;
          if (x.index != k - 1 - e) return null;
        }
        return fields;
      }

      IrMatchArm? arm;
      List<int>? fields;
      for (final a in arms) {
        fields = bound(a);
        if (fields != null) {
          arm = a;
          break;
        }
      }
      if (arm == null || fields == null) throw oneArmEach;
      final k = fields.length;
      // The arm's body under all the fields: its variable e is field
      // fields[e]; everything outside it rises by the unbound fields.
      final boundFields = fields;
      final body = ir.transformTerm(arm.body, (x, depth) {
        if (x is! IrBVar || x.index < depth) return null;
        final i = x.index - depth;
        if (i < k) {
          final q = boundFields[k - 1 - i];
          return IrBVar(depth + nf - 1 - q, x.name, span: x.span);
        }
        return IrBVar(x.index + nf - k, x.name, span: x.span);
      });
      // The recursive fields, by field index, each with its marker.
      final recursive = <int, FVar>{};
      for (var q = 0; q < nf; q++) {
        final arity = _reflexiveArity(c.fields[q].binder.type, ind.ref);
        if (arity == null) continue;
        if (arity > 0) {
          throw const NativeUnsupported(
            'a match on an indexed family with a reflexive field',
          );
        }
        recursive[q] = FVar(-1 - recursive.length);
      }
      final step = _withPlaceholders(
        [for (final m in recursive.values) (m, result, n)],
        () => _under(
          fieldTypes,
          () => _t(body, 0, (args, depth) {
            if (args.length != n) return null;
            FVar? marker;
            for (var i = 0; i < n; i++) {
              final a = args[i];
              if (i == matched) {
                if (a is! IrBVar) return null;
                final offset = a.index - depth;
                if (offset < 0 || offset >= nf) return null;
                marker = recursive[nf - 1 - offset];
                if (marker == null) return null;
              } else if (indexParams.contains(i)) {
                // Inferred, so the field's own index.
                if (a is! IrHole) return null;
              } else if (a is! IrBVar || a.index != depth + nf + (n - 1 - i)) {
                return null;
              }
            }
            return marker;
          }, self: d.ref),
        ),
      );
      // Under the fields, parameter p is index nf + n - 1 - p (see the
      // check after the loop).
      if (generalized.any((p) => _mentionsBVar(step, nf + n - 1 - p))) {
        readsGeneralized = true;
      }
      final ihs = recursive.values.toList();
      if (ihs.any((m) => _mentionsFVar(step, m))) recurses = true;
      var minor = abstractFVars(liftLooseBVars(step, ihs.length), ihs);
      for (var q = ihs.length - 1; q >= 0; q--) {
        minor = Lam(KName.parse('ih'), liftLooseBVars(result, nf + q), minor);
      }
      for (var q = nf - 1; q >= 0; q--) {
        minor = Lam(KName.parse(c.fields[q].binder.name), fieldTypes[q], minor);
      }
      minors.add(minor);
    }
    // A recursive call runs the minors at subterms, where the generalized
    // parameters would still read their values at the top, not the
    // subterm's: a different function than Lean's. Without one, every
    // minor runs at the top only, where they agree.
    if (readsGeneralized && recurses) {
      throw const NativeUnsupported(
        'an arm that mentions the matched value or its indices, in a '
        'recursive match',
      );
    }
    final levels = rec.levelParams.isEmpty
        ? const <Level>[]
        : [_sortLevel(result)];
    return mkApp(Const(indName.str('rec'), levels), [
      ...tyArgs.take(np),
      motive,
      ...minors,
      ...tyArgs.skip(np),
      BVar(j),
    ]);
  }

  /// `T.rec params (λ k (t : T params k), k = I → R) minor₁ … minorₖ I t
  /// (Eq.refl I)` (since 0.54.0), for a `match t:` on a value of the
  /// indexed family [ind] at an index `I` that is not a parameter of its
  /// own (`v: Vec(ℕ, n + 1)`): the index equation carried through the
  /// cases. One ℕ index, no recursive call. A constructor with an arm has
  /// it as its minor, under its fields, their hypotheses (unused) and the
  /// equation; one without (`nil`, whose index `0` is never `n + 1`) is
  /// impossible: `Nat.noConfusion` at its equation, which the kernel
  /// reduces to `R` only when the two indices are distinct constructor
  /// forms (else the compilation does not check, and is left to Lean). For
  /// [definition], when [_indexedRec] does not apply.
  Expr _indexEquationRec(
    IrDefinition d,
    int j,
    List<IrMatchArm> arms,
    Expr result,
    IrInductive ind,
  ) {
    final kernel = env;
    final indName = constants[ind.ref]!;
    final indDecl = kernel?[indName];
    final rec = kernel?[indName.str('rec')];
    final noConfusion = kernel?[KName.parse('Nat.noConfusion')];
    if (kernel == null ||
        indDecl is! InductiveDecl ||
        rec is! RecursorDecl ||
        noConfusion == null) {
      throw const NativeUnsupported('an indexed family not in the kernel');
    }
    final n = d.params.length;
    final matched = n - 1 - j;
    final np = ind.params.length;
    if (indDecl.numIndices != 1) {
      throw const NativeUnsupported(
        'a match on an indexed family at an index of its own, with several '
        'indices',
      );
    }
    final tyApp = liftLooseBVars(
      _under(
        _scope.sublist(_scope.length - n, _scope.length - n + matched),
        () => _type(d.params[matched].binder.type),
      ),
      n - matched,
    );
    final (_, tyArgs) = appSpine(tyApp);
    if (tyArgs.length != np + 1) {
      throw const NativeUnsupported('a partially applied inductive type');
    }
    final index = tyArgs[np];
    // The parameters' types must not mention the matched value, nor the
    // result: the motive keeps them as they are.
    if (_mentionsBVar(result, j)) {
      throw const NativeUnsupported(
        'a match whose result type depends on the matched value',
      );
    }
    final standIns = [for (var i = 0; i < n; i++) FVar(_standInBase - i)];
    final closedParams = [
      for (final a in tyArgs.take(np)) instantiateRev(a, standIns),
    ];
    Expr afterParams(Expr type) {
      for (final p in closedParams) {
        if (type is! Pi) throw const NativeUnsupported('an ill-formed type');
        type = instantiateRev(type.body, [p]);
      }
      return abstractFVars(type, standIns);
    }

    var former = afterParams(indDecl.type);
    if (former is! Pi || former.type != nat) {
      throw const NativeUnsupported(
        'a match on an indexed family at an index of its own, not in ℕ',
      );
    }
    Expr eqNat(Expr a, Expr b) =>
        mkApp(Const(KName.parse('Eq'), _one), [nat, a, b]);
    // λ k (t : T params k), k = I → R.
    final motive = Lam(
      KName.parse('k'),
      nat,
      Lam(
        KName.parse('t'),
        mkApp(Const(indName, const []), [
          for (final a in tyArgs.take(np)) liftLooseBVars(a, 1),
          BVar(0),
        ]),
        Pi(
          KName.parse('h'),
          eqNat(BVar(1), liftLooseBVars(index, 2)),
          liftLooseBVars(result, 3),
        ),
      ),
    );
    final level = _sortLevel(result);
    final minors = <Expr>[];
    var used = 0;
    for (final c in ind.constructors) {
      final ctorRef = ConstRef(ind.ref.module, '${ind.ref.name}.${c.name}');
      final ctorDecl = kernel[constants[ctorRef]!];
      if (ctorDecl is! ConstructorDecl) {
        throw const NativeUnsupported('a constructor not in the kernel');
      }
      final nf = ctorDecl.numFields;
      final fieldTypes = <Expr>[];
      var telescope = afterParams(ctorDecl.type);
      for (var q = 0; q < nf; q++) {
        if (telescope is! Pi) {
          throw const NativeUnsupported('an ill-formed type');
        }
        fieldTypes.add(telescope.type);
        telescope = telescope.body;
      }
      // The constructor's index, under its fields.
      final (_, resultArgs) = appSpine(telescope);
      if (resultArgs.length != np + 1) {
        throw const NativeUnsupported('an ill-formed type');
      }
      final ctorIndex = resultArgs[np];
      // Its recursive fields: a hypothesis each in the minor (unused).
      final recursive = <int>[];
      for (var q = 0; q < nf; q++) {
        final arity = _reflexiveArity(c.fields[q].binder.type, ind.ref);
        if (arity == null) continue;
        // A function field's hypothesis is a function too: not built here.
        if (arity > 0) {
          throw const NativeUnsupported(
            'a match at an index of its own on a family with a reflexive '
            'field',
          );
        }
        recursive.add(q);
      }
      final nh = recursive.length;
      // The arm for it, binding all its fields or all but the implicit
      // ones (left out as holes).
      IrMatchArm? arm;
      List<int>? bound;
      for (final a in arms) {
        final (head, args) = ir.appSpine(a.patterns.single);
        if (head is! IrConst || head.ref != ctorRef) continue;
        if (args.length != np + nf || c.fields.length != nf) continue;
        final fields = <int>[];
        var ok = true;
        for (var q = 0; q < nf && ok; q++) {
          final x = args[np + q];
          if (x is IrHole &&
              c.fields[q].binder.info == irt.BinderInfo.implicit) {
            continue;
          }
          if (x is! IrBVar) ok = false;
          fields.add(q);
        }
        if (!ok || a.vars.length != fields.length) continue;
        for (var e = 0; e < fields.length && ok; e++) {
          final x = args[np + fields[e]] as IrBVar;
          ok = x.index == fields.length - 1 - e;
        }
        if (!ok) continue;
        arm = a;
        bound = fields;
        break;
      }
      // Under the fields, the hypotheses and the equation.
      final hType = eqNat(
        liftLooseBVars(ctorIndex, nh),
        liftLooseBVars(index, nf + nh),
      );
      final Expr body;
      if (arm == null) {
        // Impossible: `@Nat.noConfusion R J I h : R`.
        body = mkApp(Const(KName.parse('Nat.noConfusion'), [level]), [
          liftLooseBVars(result, nf + nh + 1),
          liftLooseBVars(ctorIndex, nh + 1),
          liftLooseBVars(index, nf + nh + 1),
          BVar(0),
        ]);
      } else {
        used++;
        final k = bound!.length;
        final boundFields = bound;
        final armBody = ir.transformTerm(arm.body, (x, depth) {
          if (x is! IrBVar || x.index < depth) return null;
          final i = x.index - depth;
          if (i < k) {
            final q = boundFields[k - 1 - i];
            return IrBVar(depth + nf - 1 - q, x.name, span: x.span);
          }
          return IrBVar(x.index + nf - k, x.name, span: x.span);
        });
        if (_mentions(armBody, d.ref)) {
          throw const NativeUnsupported(
            'a recursive match on an indexed family at an index of its own',
          );
        }
        final step = _under(fieldTypes, () => _t(armBody, 0, null));
        // The matched value (index nf + j under the fields) must not be
        // read: inside the recursor it is the top-level value.
        if (_mentionsBVar(step, nf + j)) {
          throw const NativeUnsupported(
            'an arm that mentions the matched value itself',
          );
        }
        body = liftLooseBVars(step, nh + 1);
      }
      var minor = Lam(KName.parse('h'), hType, body);
      for (var h = nh - 1; h >= 0; h--) {
        final q = recursive[h];
        // `motive (field's index) field`, under the fields and the
        // hypotheses before it.
        final (_, fieldArgs) = appSpine(fieldTypes[q]);
        final ihType = Pi(
          KName.parse('h'),
          eqNat(
            // Under the fields before q: lifted past the rest and the
            // hypotheses before this one.
            liftLooseBVars(fieldArgs.last, nf - q + h),
            liftLooseBVars(index, nf + h),
          ),
          liftLooseBVars(result, nf + h + 1),
        );
        minor = Lam(KName.parse('ih'), ihType, minor);
      }
      for (var q = nf - 1; q >= 0; q--) {
        minor = Lam(KName.parse(c.fields[q].binder.name), fieldTypes[q], minor);
      }
      minors.add(minor);
    }
    if (used != arms.length) {
      throw const NativeUnsupported(
        'a match other than one arm `ctor(fields) ↦ …` per constructor',
      );
    }
    final levels = rec.levelParams.isEmpty ? const <Level>[] : [level];
    return mkApp(Const(indName.str('rec'), levels), [
      ...tyArgs.take(np),
      motive,
      ...minors,
      index,
      BVar(j),
      mkApp(Const(KName.parse('Eq.refl'), _one), [nat, index]),
    ]);
  }

  /// `Nat.rec (λ _, R) base (λ k ih, step) n`, for `match n: 0 ↦ base;
  /// k + 1 ↦ step` where `step`'s recursive calls are `self(…, k, …)`
  /// with every other argument the definition's own parameter: those
  /// become `ih`.
  Expr _natRec(
    IrDefinition d,
    KName self,
    int j,
    List<IrMatchArm> arms,
    Expr result,
  ) {
    final n = d.params.length;
    // The matched parameter: de Bruijn index j counts from the last.
    final matched = n - 1 - j;
    if (matched < 0 || !_isNat(d.params[matched].binder.type)) {
      throw const NativeUnsupported('recursion on something other than ℕ');
    }
    IrMatchArm? zero, succ;
    for (final a in arms) {
      final pat = a.patterns.single;
      if (a.vars.isEmpty && pat is IrNatLit && pat.value == BigInt.zero) {
        zero = a;
      } else if (a.vars.length == 1 &&
          pat is IrBinary &&
          pat.op == IrBinaryOp.add &&
          pat.left is IrBVar &&
          (pat.left as IrBVar).index == 0 &&
          pat.right is IrNatLit &&
          (pat.right as IrNatLit).value == BigInt.one) {
        succ = a;
      }
    }
    if (zero == null || succ == null || arms.length != 2) {
      // `0 ↦ …, 1 ↦ …, k + 2 ↦ …` and the like (since 0.32.0).
      return _natCourseOfValues(d, j, arms, result);
    }
    if (_mentions(zero.body, d.ref)) {
      throw const NativeUnsupported('recursion in the base case');
    }
    final base = term(zero.body);
    // The step, under `k` (index 0) — recursive calls replaced by a marker,
    // then put under `k, ih`: everything shifts by one, the marker becomes
    // `ih` (index 0 at its depth).
    final marker = FVar(-1);
    final succBody = succ.body;
    final step = _withPlaceholders(
      [(marker, result, n)],
      () => _under(
        [nat],
        () => _t(succBody, 0, (args, depth) {
          if (args.length != n) return null;
          for (var i = 0; i < n; i++) {
            final a = args[i];
            // Under the arm's `k` (+1) and [depth] binders, parameter i is
            // index depth + 1 + (n - 1 - i); `k` is index depth.
            final want = i == matched ? depth : depth + 1 + (n - 1 - i);
            if (a is! IrBVar || a.index != want) return null;
          }
          return marker;
        }, self: d.ref),
      ),
    );
    // Under `k`, the matched parameter is index j + 1: the step must not
    // read it ([_mentionsBVar]).
    if (_mentionsBVar(step, j + 1)) {
      throw const NativeUnsupported(
        'a recursive step that mentions the matched parameter itself',
      );
    }
    final stepBody = abstractFVars(liftLooseBVars(step, 1), [marker]);
    final motiveType = liftLooseBVars(result, 1);
    return mkApp(Const(KName.parse('Nat.rec'), _one), [
      Lam(KName.parse('_'), nat, motiveType),
      base,
      Lam(
        KName.parse('k'),
        nat,
        Lam(KName.parse('ih'), liftLooseBVars(result, 1), stepBody),
      ),
      BVar(j),
    ]);
  }

  /// The most base cases [_natCourseOfValues] takes (`0 ↦ …` to `c − 1 ↦
  /// …`): the window it carries has one value per case.
  static const _maxWindow = 4;

  /// `(Nat.rec (λ _, W) (b₀, …, b_{c−1}) (λ k t, (t₂, …, t_c, step)) n).1`
  /// for `match n: 0 ↦ b₀; …; c − 1 ↦ b_{c−1}; k + c ↦ step` (since
  /// 0.32.0: `fib`, `0 ↦ 0, 1 ↦ 1, k + 2 ↦ fib(k) + fib(k + 1)`), where
  /// `step`'s recursive calls are `self(…, k + i, …)` with `i < c`, every
  /// other argument the definition's own parameter. Course-of-values
  /// recursion by a window: `W = R × (R × … R)` holds `(f(k), …, f(k + c −
  /// 1))`, and each call `f(k + i)` is its component `tᵢ₊₁`. So `f(k + c)`
  /// is `step` by unfolding, as Lean's equation: the claim `fib(k + 2) =
  /// fib(k) + fib(k + 1)` holds by `rfl`. For [_natRec], when its match is
  /// not `0 ↦ …, k + 1 ↦ …`; the result type must be a `Type` ([_one]).
  Expr _natCourseOfValues(
    IrDefinition d,
    int j,
    List<IrMatchArm> arms,
    Expr result,
  ) {
    const unsupported = NativeUnsupported(
      'a match other than `0 ↦ …, k + 1 ↦ …` or `0 ↦ …, …, c − 1 ↦ …, '
      'k + c ↦ …`',
    );
    final n = d.params.length;
    final matched = n - 1 - j;
    final bases = <int, IrMatchArm>{};
    IrMatchArm? rest;
    var c = 0;
    for (final a in arms) {
      final pat = a.patterns.single;
      if (a.vars.isEmpty &&
          pat is IrNatLit &&
          pat.value < BigInt.from(_maxWindow)) {
        bases[pat.value.toInt()] = a;
      } else if (a.vars.length == 1 &&
          pat is IrBinary &&
          pat.op == IrBinaryOp.add &&
          pat.left is IrBVar &&
          (pat.left as IrBVar).index == 0 &&
          pat.right is IrNatLit) {
        rest = a;
        c = (pat.right as IrNatLit).value.toInt();
      } else {
        throw unsupported;
      }
    }
    if (rest == null ||
        c < 2 ||
        c > _maxWindow ||
        bases.length != c ||
        arms.length != c + 1 ||
        !Iterable.generate(c).every(bases.containsKey)) {
      throw unsupported;
    }
    if (bases.values.any((a) => _mentions(a.body, d.ref))) {
      throw const NativeUnsupported('recursion in a base case');
    }
    // The window's type is written at several depths (under `k`, `t`):
    // only a closed result type (`ℕ`, `ℤ`) needs no lifting.
    if (result.hasLooseBVars) {
      throw const NativeUnsupported(
        'course-of-values recursion into a type depending on parameters',
      );
    }
    final pair = [Level.zero, Level.zero];
    // `W_m = R × W_{m−1}`, `W_1 = R`.
    Expr window(int m) =>
        m == 1 ? result : mkApp(_c('Prod', pair), [result, window(m - 1)]);
    Expr tuple(List<Expr> xs) => xs.length == 1
        ? xs.single
        : mkApp(_c('Prod.mk', pair), [
            result,
            window(xs.length - 1),
            xs.first,
            tuple(xs.sublist(1)),
          ]);
    // Component [i] (from 0) of [t], a `W_m`.
    Expr component(Expr t, int i, int m) {
      if (m == 1) return t;
      if (i == 0) {
        return mkApp(_c('Prod.fst', pair), [result, window(m - 1), t]);
      }
      final second = mkApp(_c('Prod.snd', pair), [result, window(m - 1), t]);
      return component(second, i - 1, m - 1);
    }

    final base = tuple([for (var i = 0; i < c; i++) term(bases[i]!.body)]);
    // The step under `k` (index 0), each call `self(…, k + i, …)` a marker,
    // then the markers replaced by the window's components, the window a
    // placeholder `t` until it is bound.
    final markers = [for (var i = 0; i < c; i++) FVar(-1 - i)];
    final body = rest.body;
    final step = _withPlaceholders(
      [for (final m in markers) (m, result, n)],
      () => _under(
        [nat],
        () => _t(body, 0, (args, depth) {
          if (args.length != n) return null;
          int? offset;
          for (var i = 0; i < n; i++) {
            final a = args[i];
            if (i == matched) {
              // `k` (index depth under the arm's binder), or `k + o`.
              if (a is IrBVar && a.index == depth) {
                offset = 0;
              } else if (a is IrBinary &&
                  a.op == IrBinaryOp.add &&
                  a.left is IrBVar &&
                  (a.left as IrBVar).index == depth &&
                  a.right is IrNatLit) {
                offset = (a.right as IrNatLit).value.toInt();
              } else {
                return null;
              }
            } else if (a is! IrBVar || a.index != depth + 1 + (n - 1 - i)) {
              return null;
            }
          }
          return offset != null && offset < c ? markers[offset] : null;
        }, self: d.ref),
      ),
    );
    // Under `k`, the matched parameter is index j + 1 ([_mentionsBVar]).
    if (_mentionsBVar(step, j + 1)) {
      throw const NativeUnsupported(
        'a recursive step that mentions the matched parameter itself',
      );
    }
    final t = FVar(-1 - c);
    // The markers as `t`'s components: lifted past `k` first (index 0 in
    // [step]), so the markers' new indices `0 … c − 1` take no loose
    // variable's; instantiating lowers `k` back.
    final next = tuple([
      for (var i = 1; i < c; i++) component(t, i, c),
      instantiateRev(abstractFVars(liftLooseBVars(step, c), markers), [
        for (var i = 0; i < c; i++) component(t, i, c),
      ]),
    ]);
    // Under `k, t`: `k` moves to index 1, `t` is index 0.
    final stepBody = abstractFVars(liftLooseBVars(next, 1), [t]);
    final motive = liftLooseBVars(window(c), 1);
    final recursion = mkApp(Const(KName.parse('Nat.rec'), _one), [
      Lam(KName.parse('_'), nat, motive),
      base,
      Lam(
        KName.parse('k'),
        nat,
        Lam(KName.parse('t'), liftLooseBVars(window(c), 1), stepBody),
      ),
      BVar(j),
    ]);
    return component(recursion, 0, c);
  }

  /// Whether the bound variable [index] occurs loose in [e] (under each
  /// binder the index it would have rises). For [_natRec] and
  /// [_natCourseOfValues]: a step that mentions the matched parameter
  /// itself (`k + 2 ↦ n + fib(k)`) would read, inside the shared `Nat.rec`
  /// step, the final `n` rather than `k + c` at each level, a different
  /// function than Lean's.
  static bool _mentionsBVar(Expr e, int index) {
    bool go(Expr x, int depth) {
      if (x.looseBVarRange <= index + depth) return false;
      return switch (x) {
        BVar(index: final i) => i == index + depth,
        App(:final fn, :final arg) => go(fn, depth) || go(arg, depth),
        Lam(:final type, :final body) ||
        Pi(:final type, :final body) => go(type, depth) || go(body, depth + 1),
        Let(:final type, :final value, :final body) =>
          go(type, depth) || go(value, depth) || go(body, depth + 1),
        Proj(:final of) => go(of, depth),
        _ => false,
      };
    }

    return go(e, 0);
  }

  /// Whether [t] mentions the constant [ref] anywhere. [definition] and
  /// [_natRec] use it to reject recursion outside the one compiled form
  /// (the step of a `match` on ℕ) before translating.
  static bool _mentions(IrTerm t, ConstRef ref) {
    var found = false;
    ir.transformTerm(t, (x, _) {
      if (x is IrConst && x.ref == ref) found = true;
      return null;
    });
    return found;
  }

  /// A binder's type (a context entry, parameter or field): ℕ, a sort, a
  /// project inductive type, or a proposition (a hypothesis). Anything else
  /// fails in [term].
  Expr _type(IrTerm t) {
    if (_isNat(t)) return nat;
    if (_isInt(t)) return integer;
    if (_isReal(t)) return _real;
    if (t is IrSort) return Sort(_level(t.level));
    return term(t);
  }

  /// A concrete universe level (universe variables are not supported), as
  /// a kernel level. For sorts: binder types ([_type]), `Sort` terms, and
  /// an inductive type's own sort ([inductive]).
  static Level _level(IrLevel l) {
    final c = l.concrete;
    if (c == null) throw const NativeUnsupported('universe variables');
    var level = Level.zero;
    for (var i = 0; i < c; i++) {
      level = level.succ();
    }
    return level;
  }

  /// The type of the open term [e] (under [_scope]), inferred by the
  /// kernel: [e] is closed over the scope by λs, inferred, and the scope's
  /// Πs are taken off again, leaving a type at [e]'s own depth.
  ///
  /// Placeholders of recursive calls in [e] ([_placeholders]) are bound
  /// after the scope, at their types, so the kernel can type around them.
  /// Used by [_carrier] and [_sortLevel].
  Expr _typeOf(Expr e) {
    final env = this.env;
    if (env == null) {
      throw const NativeUnsupported('typing without an environment');
    }
    final bound = [
      if (e.hasFVar)
        for (final p in _placeholders)
          if (_mentionsFVar(e, p.$1)) p,
    ];
    // The placeholders go after the scope: e's own variables shift by
    // their number, and the last placeholder is `bvar 0`.
    var closed = abstractFVars(liftLooseBVars(e, bound.length), [
      for (final p in bound) p.$1,
    ]);
    for (var q = bound.length - 1; q >= 0; q--) {
      final (_, type, n) = bound[q];
      // Its type is under the first n scope entries; here it is under the
      // whole scope and the q placeholders before it.
      closed = Lam(
        KName.parse('rec'),
        liftLooseBVars(type, _scope.length - n + q),
        closed,
      );
    }
    for (var i = _scope.length - 1; i >= 0; i--) {
      closed = Lam(KName.parse('x'), _scope[i], closed);
    }
    final tc = TypeChecker(env);
    try {
      var type = tc.infer(closed);
      for (var i = 0; i < _scope.length + bound.length; i++) {
        final w = tc.whnf(type);
        if (w is! Pi) throw KernelError('not a function type');
        type = w.body;
      }
      if (bound.isEmpty) return type;
      // Back under the scope alone: a type that depends on a recursive
      // call is not supported.
      if (type.looseBVarRange > 0 && _hasLooseBVarBelow(type, bound.length)) {
        throw KernelError('a type depending on a recursive call');
      }
      return instantiateRev(type, [for (final p in bound) p.$1]);
    } on KernelError catch (e) {
      throw NativeUnsupported('a term the kernel cannot type ($e)');
    }
  }

  /// Whether [e] mentions the free variable [v]. For [_typeOf], to bind
  /// only the placeholders a term contains.
  static bool _mentionsFVar(Expr e, FVar v) {
    final seen = <Expr>{};
    bool go(Expr x) {
      if (!x.hasFVar || !seen.add(x)) return false;
      return switch (x) {
        FVar(:final id) => id == v.id,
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

  /// Whether [e] has a loose bound variable with index below [n]. For
  /// [_typeOf]: a type mentioning a placeholder's binder.
  static bool _hasLooseBVarBelow(Expr e, int n) {
    // Lowering past the first n binders is possible exactly when none of
    // them is used: instantiate them with distinct free variables, and see
    // whether any appears.
    final probes = [for (var i = 0; i < n; i++) FVar(-1000000 - i)];
    final lowered = instantiateRev(e, probes);
    return probes.any((p) => _mentionsFVar(lowered, p));
  }

  /// The universe level of the type [t] (under [_scope]): `Sort u` is its
  /// type. Without an [env], 1 (ℕ's). Used for the motive of a recursor
  /// and the level of an equation.
  Level _sortLevel(Expr t) {
    if (env == null || identical(t, nat)) return Level.zero.succ();
    // A type of the block being compiled is not in [env] yet: its sort is
    // the one its declaration gives (`List(Rose)` inside `Rose`).
    final (head, _) = appSpine(t);
    if (head is Const) {
      final level = _blockSortsCache[head.name];
      if (level != null) return level;
    }
    final env_ = env!;
    final s = TypeChecker(env_).whnf(_typeOf(t));
    if (s is! Sort) throw const NativeUnsupported('a type of no sort');
    return s.level;
  }

  /// The carrier of an equation whose left side is [a], with its level:
  /// inferred when an [env] is given, else ℕ (`(ℕ, 1)`). Used by
  /// [_binary] for `=` and `≠`, whose IR does not record a type.
  (Expr, Level) _carrier(Expr a) {
    if (env == null) return (nat, Level.zero.succ());
    final type = _typeOf(a);
    return (type, _sortLevel(type));
  }

  /// The coercion of [x] (elaborated) to the IR type [target], as Lean
  /// elaborates `↑x`: ℕ → ℝ by `@Nat.cast ℝ Real.instNatCast`, ℕ → ℤ by
  /// `@Nat.cast ℤ instNatCastInt`, ℤ → ℝ by `@Int.cast ℝ
  /// Real.instIntCast`. For the IR's numeric coercions (`IrCoe`); any
  /// other step of the tower (ℚ, ℂ) is outside the fragment.
  Expr _coercion(Expr x, IrTerm target) {
    if (env == null) throw const NativeUnsupported('a coercion');
    final from = switch (TypeChecker(env!).whnf(_typeOf(x))) {
      Const(:final name) => '$name',
      _ => null,
    };
    final to = _isReal(target)
        ? 'Real'
        : _isInt(target)
        ? 'Int'
        : null;
    final (cast, instance) = switch ((from, to)) {
      ('Nat', 'Real') => ('Nat.cast', 'Real.instNatCast'),
      ('Nat', 'Int') => ('Nat.cast', 'instNatCastInt'),
      ('Int', 'Real') => ('Int.cast', 'Real.instIntCast'),
      _ => throw NativeUnsupported('a coercion from $from to $to'),
    };
    // With an instance parameter in scope, Lean could take it for the
    // cast: the native choice must be the same.
    final carrier = to == 'Real' ? _real : integer;
    if (_localInstances().isNotEmpty) {
      _checkInstanceChoice(carrier, fixed: true);
    }
    return mkApp(_c(cast, [Level.zero]), [carrier, _c(instance), x]);
  }

  /// Whether the IR type [t] is ℕ.
  bool _isNat(IrTerm t) => t is IrConst && t.ref == Prelude.nat.ref;

  /// Whether the IR type [t] is ℤ.
  bool _isInt(IrTerm t) => t is IrConst && t.ref == Prelude.int_.ref;

  /// The kernel's `Int`.
  static final integer = _c('Int');

  /// The carrier of arithmetic and order on [a] when it is ℤ or ℝ
  /// (`'Int'`, `'Real'`), else null (ℕ): its type, inferred when an [env]
  /// is given. For [_binary] and negation.
  String? _numericCarrier(Expr a) {
    if (env == null) return null;
    String? named(Expr t) => switch (t) {
      Const(:final name) when '$name' == 'Int' || '$name' == 'Real' => '$name',
      _ => null,
    };
    final hint = _typeHint(a);
    if (hint is Const) return named(hint);
    try {
      return named(TypeChecker(env!).whnf(_typeOf(a)));
    } on NativeUnsupported {
      return null;
    }
  }

  /// Whether the IR type [t] is ℝ. For [_type] (ℝ binders) and [_t] (ℝ
  /// numerals).
  bool _isReal(IrTerm t) => t is IrConst && t.ref == Prelude.real.ref;

  /// The kernel's `Real`, when the environment declares it (the ℝ
  /// snapshot, or a certificate reaching into Mathlib).
  Expr get _real {
    if (env?[KName.parse('Real')] == null) {
      throw const NativeUnsupported('ℝ without the Mathlib snapshot');
    }
    return _c('Real');
  }

  /// `@OfNat.ofNat ℕ n (instOfNatNat n)`, as Lean writes ℕ numerals. For
  /// [_realNumeral]'s `AtLeastTwo` proof, whose numbers Lean writes so.
  static Expr _natNumeral(BigInt n) {
    final lit = NatLit(n);
    return mkApp(_c('OfNat.ofNat', [Level.zero]), [
      nat,
      lit,
      App(_c('instOfNatNat'), lit),
    ]);
  }

  /// The real numeral [n], as Lean elaborates it with Mathlib:
  /// `Zero.toOfNat0` for 0, `One.toOfNat1` for 1, and from 2 on
  /// `instOfNatAtLeastTwo` through `Real.instNatCast`, with `AtLeastTwo n`
  /// written as `(n - 1) + 1` (`Nat.instAtLeastTwoHAddOfNat`) and
  /// `NeZero (n - 1)` as a successor (`Nat.instNeZeroSucc`).
  ///
  /// For [_t]'s numerals of type ℝ. The form is Lean's own, read off
  /// `set_option pp.all true`, so native statements match the numerals in
  /// `NativeReal.lean`'s facts.
  Expr _realNumeral(BigInt n) {
    _real; // The environment must declare ℝ.
    return realNumeral(n);
  }

  /// [_realNumeral]'s term, without checking the environment: also how the
  /// native tactics write a numeral at ℝ (`exact ⟨x * 2, …⟩`), so the two
  /// agree.
  static Expr realNumeral(BigInt n) {
    final real = _c('Real');
    final Expr instance;
    if (n == BigInt.zero) {
      instance = mkApp(_c('Zero.toOfNat0', [Level.zero]), [
        real,
        _c('Real.instZero'),
      ]);
    } else if (n == BigInt.one) {
      instance = mkApp(_c('One.toOfNat1', [Level.zero]), [
        real,
        _c('Real.instOne'),
      ]);
    } else {
      instance = mkApp(_c('instOfNatAtLeastTwo', [Level.zero]), [
        real,
        NatLit(n),
        _c('Real.instNatCast'),
        mkApp(_c('Nat.instAtLeastTwoHAddOfNat'), [
          _natNumeral(n - BigInt.one),
          App(_c('Nat.instNeZeroSucc'), _natNumeral(n - BigInt.two)),
        ]),
      ]);
    }
    return mkApp(_c('OfNat.ofNat', [Level.zero]), [real, NatLit(n), instance]);
  }

  /// The type of [a] when it shows syntactically, or null. An arithmetic
  /// application names its result type (`@HAdd.hAdd α β γ …` is a γ), a
  /// numeral or negation names its type, and a bound variable's type is
  /// in [_scope]. For [_numericCarrier]: deciding the carrier of every `+` by
  /// kernel inference made elaboration quadratic in a left-nested sum.
  Expr? _typeHint(Expr a) {
    if (a is NatLit) return nat;
    if (a is BVar) {
      final i = _scope.length - 1 - a.index;
      return i >= 0 && !_scope[i].hasLooseBVars ? _scope[i] : null;
    }
    final (head, xs) = appSpine(a);
    if (head is! Const) return null;
    return switch ('${head.name}') {
      'HAdd.hAdd' ||
      'HSub.hSub' ||
      'HMul.hMul' ||
      'HDiv.hDiv' ||
      'HMod.hMod' ||
      'HPow.hPow' when xs.length == 6 => xs[2],
      'OfNat.ofNat' || 'Neg.neg' when xs.isNotEmpty => xs[0],
      'Nat.succ' => nat,
      _ => null,
    };
  }

  /// `@OfNat.ofNat ℤ n (@instOfNat n)`, as Lean writes integer numerals.
  static Expr _intNumeral(BigInt n) => mkApp(_c('OfNat.ofNat', [Level.zero]), [
    integer,
    NatLit(n),
    App(_c('instOfNat'), NatLit(n)),
  ]);

  Expr term(IrTerm t) => _t(t, 0, null);

  /// [t] as a kernel term, under [depth] binders of its own; [selfCall]
  /// rewrites the recursive calls of a definition being compiled ([self]).
  Expr _t(
    IrTerm t,
    int depth,
    Expr? Function(List<IrTerm> args, int depth)? selfCall, {
    ConstRef? self,
  }) {
    Expr go(IrTerm x, [int inner = 0]) =>
        _t(x, depth + inner, selfCall, self: self);
    switch (t) {
      case IrBVar(:final index):
        return BVar(index);
      case IrSort(:final level):
        return Sort(_level(level));
      case IrConst(:final ref) when ref == Prelude.nat.ref:
        return nat;
      case IrConst(:final ref) when ref == Prelude.int_.ref:
        return integer;
      // Another standard type (`ℝ`): its Lean constant, when the
      // environment declares it (a certificate reaching into Mathlib, when
      // linking; not the native `Init` snapshot). Its meaning is the
      // library's, checked against the pins.
      case IrConst(:final ref)
          when ref.isStd &&
              Prelude.byRef(ref)?.kind == StdKind.type &&
              env?[KName.parse(Prelude.byRef(ref)!.leanConstant)] != null:
        return Const(KName.parse(Prelude.byRef(ref)!.leanConstant), const []);
      case IrNatLit(:final value, :final type) when _isInt(type):
        return _intNumeral(value);
      case IrNatLit(:final value, :final type) when _isReal(type):
        return _realNumeral(value);
      // `0` and `1` at a carrier with a class instance in scope: through
      // its `Zero`/`One` (`@One.toOfNat1 G (… inst)`).
      case IrNatLit(:final value, :final type)
          when env != null &&
              type is! IrHole &&
              !_isNat(type) &&
              !_isInt(type) &&
              value <= BigInt.one:
        final carrier = go(type);
        _checkInstanceChoice(carrier, fixed: false);
        return _classNumeral(value, carrier);
      case IrUnary(op: IrUnaryOp.neg, :final operand):
        final x = go(operand);
        return switch (_numericCarrier(x)) {
          'Int' => mkApp(_c('Neg.neg', [Level.zero]), [
            integer,
            _c('Int.instNegInt'),
            x,
          ]),
          'Real' => mkApp(_c('Neg.neg', [Level.zero]), [
            _real,
            _c('Real.instNeg'),
            x,
          ]),
          _ => throw const NativeUnsupported('negation outside ℤ and ℝ'),
        };
      // `|x|` at ℝ, as Lean elaborates it with Mathlib (`@abs ℝ
      // Real.lattice Real.instAddGroup x`).
      case IrUnary(op: IrUnaryOp.abs, :final operand):
        final x = go(operand);
        if (_numericCarrier(x) != 'Real') {
          throw const NativeUnsupported('|·| outside ℝ');
        }
        if (_localInstances().isNotEmpty) {
          _checkInstanceChoice(_real, fixed: true);
        }
        return mkApp(_c('abs', [Level.zero]), [
          _real,
          _c('Real.lattice'),
          _c('Real.instAddGroup'),
          x,
        ]);
      // A numeric coercion up the tower: `(↑n : ℝ)` as Lean elaborates it,
      // `@Nat.cast ℝ Real.instNatCast n` (ℕ → ℤ by `instNatCastInt`, ℤ → ℝ
      // by `Real.instIntCast`).
      case IrCoe(:final term, :final targetType):
        return _coercion(go(term), targetType);
      case IrNatLit(:final value, :final type):
        if (!_isNat(type) && type is! IrHole) {
          throw const NativeUnsupported('a numeral that is not natural');
        }
        // `@OfNat.ofNat ℕ n (instOfNatNat n)`, as Lean writes numerals.
        final lit = NatLit(value);
        return mkApp(_c('OfNat.ofNat', [Level.zero]), [
          nat,
          lit,
          App(_c('instOfNatNat'), lit),
        ]);
      case IrBoolProp(:final value):
        return _c(value ? 'True' : 'False');
      case IrUnary(op: IrUnaryOp.not, :final operand):
        return App(_c('Not'), go(operand));
      case IrBinary(:final op, :final left, :final right):
        return _binary(op, go(left), () => go(right));
      case IrQuant(
        kind: IrQuantKind.forall,
        :final binder,
        bound: null,
        :final body,
      ):
        final ty = _binderType(binder);
        // `∀ {x: α}:` / `∀ ⦃x: α⦄:` keep their binder kind (since 0.77.0),
        // as the generated Lean states them: digests include it. An
        // instance-kind `∀` is printed explicit in Lean, so stays so here.
        return Pi(
          KName.parse(binder.name),
          ty,
          _under([ty], () => go(body, 1)),
          binder.info == irt.BinderInfo.instance
              ? BinderInfo.defaultInfo
              : _binderInfo(binder.info.name),
        );
      case IrQuant(
        kind: IrQuantKind.exists,
        :final binder,
        bound: null,
        :final body,
      ):
        final ty = _binderType(binder);
        return mkApp(Const(KName.parse('Exists'), [_sortLevel(ty)]), [
          ty,
          Lam(KName.parse(binder.name), ty, _under([ty], () => go(body, 1))),
        ]);
      // A quantifier bounded by a set, as Lean's binder predicates read:
      // `∀ x ∈ S, P` is `∀ x, x ∈ S → P`, `∃ x ∈ S, P` is `∃ x, x ∈ S ∧ P`;
      // the binder's type is the set's element type.
      case IrQuant(:final kind, :final binder, :final bound?, :final body)
          when kind == IrQuantKind.forall || kind == IrQuantKind.exists:
        final set = go(bound);
        final (alpha, u, finite) = _collectionElement(set);
        // `x ∈ S` under the binder x (S and its type lifted past it).
        final mem = _membership(
          liftLooseBVars(alpha, 1),
          u,
          liftLooseBVars(set, 1),
          BVar(0),
          finite: finite,
        );
        final p = _under([alpha], () => go(body, 1));
        final name = KName.parse(binder.name);
        if (kind == IrQuantKind.forall) {
          return Pi(
            name,
            alpha,
            Pi(KName.anonymous, mem, liftLooseBVars(p, 1)),
          );
        }
        return mkApp(Const(KName.parse('Exists'), [u.succ()]), [
          alpha,
          Lam(name, alpha, mkApp(_c('And'), [mem, p])),
        ]);
      // A prelude constructor (since 0.59.0: `cons(x, xs)`, `List.cons.{u}
      // α x xs`), when the environment declares it: its universe the level
      // below its type argument's sort, as for `List(α)` below.
      case IrConst() || IrApp() when _stdConstructorHead(t) != null:
        final (head, args) = ir.appSpine(t);
        final ref = (head as IrConst).ref;
        final name = _stdKernelName(ref)!;
        if (args.isEmpty) {
          throw NativeUnsupported('${ref.name} without its type argument');
        }
        final alpha = go(args.first);
        final Level? u = switch (_sortLevel(alpha)) {
          LSucc(:final of) => of,
          _ => null,
        };
        if (env![name]!.levelParams.length != 1 || u == null) {
          throw NativeUnsupported('the constructor ${ref.name} here');
        }
        return mkApp(Const(name, [u]), [
          alpha,
          for (final a in args.skip(1)) go(a),
        ]);
      case IrConst() || IrApp() when _projectHead(t) != null:
        final (head, args) = ir.appSpine(t);
        final ref = (head as IrConst).ref;
        if (ref == self) {
          final r = selfCall?.call(args, depth);
          if (r == null) {
            throw const NativeUnsupported('this form of recursion');
          }
          return r;
        }
        if (_groupMembersResolved.contains(ref)) {
          final r = _groupCall?.call(ref, args, depth);
          if (r == null) {
            throw const NativeUnsupported(
              'a call in a mutual group other than on a field of the matched '
              'value',
            );
          }
          return r;
        }
        if (externTerms[ref] case final term?) {
          return mkApp(term, [for (final a in args) go(a)]);
        }
        final name = constants[ref];
        if (name == null) {
          final why = failures[ref];
          throw NativeUnsupported(
            'it uses ${ref.qualified}, which is not compiled natively'
            '${why == null ? '' : ': $why'}',
          );
        }
        return mkApp(Const(name, const []), [for (final a in args) go(a)]);
      // A function (`λ a, b ↦ a + b`, an instance's field in a law): the
      // binder's type, then the body under it.
      case IrLam(:final binder, :final body):
        final ty = go(binder.type);
        return Lam(
          KName.parse(binder.name),
          ty,
          _under([ty], () => go(body, 1)),
          _binderInfo(binder.info.name),
        );
      // A standard type former applied to a type (`List(Rose)`), when the
      // environment declares it: `List.{u} Rose`, its one universe the
      // level below the argument's sort (`Rose : Type` gives u = 0).
      // (A class applied to its carrier, `Group(G)`, is one too:
      // `Group.{u} G`.)
      case IrApp(fn: IrConst(:final ref), :final arg)
          when ref.isStd &&
              (Prelude.byRef(ref)?.kind == StdKind.typeFormer ||
                  Prelude.byRef(ref)?.kind == StdKind.typeClass) &&
              env?[KName.parse(Prelude.byRef(ref)!.leanConstant)] != null:
        final name = KName.parse(Prelude.byRef(ref)!.leanConstant);
        final decl = env![name]!;
        final a = go(arg);
        final Level? u = switch (_sortLevel(a)) {
          LSucc(:final of) => of,
          _ => null,
        };
        if (decl.levelParams.length != 1 || u == null) {
          throw NativeUnsupported('the type former ${ref.name} here');
        }
        return App(Const(name, [u]), a);
      // A function type (`α → α → α`, a law's or a field's): the binder's
      // type, then the body under it.
      case IrPi(:final binder, :final body):
        final ty = go(binder.type);
        return Pi(
          KName.parse(binder.name),
          ty,
          _under([ty], () => go(body, 1)),
          _binderInfo(binder.info.name),
        );
      // Any other application whose head is a variable (a law's
      // `op(op(a, b), c)`, `op` a parameter): applied as it is.
      case IrApp(:final fn, :final arg) when ir.appSpine(t).$1 is IrBVar:
        return App(go(fn), go(arg));
      // A λ applied (since 0.42.0): `(λ n ↦ geomSum(r, n))(n)`, a sequence
      // given as a function and then taken at an index, as the steps leave
      // it after `intro n` on `ConvergesTo(λ n ↦ …, L)`. The β-redex as it
      // is: the kernel reduces it.
      case IrApp(:final fn, :final arg) when ir.appSpine(t).$1 is IrLam:
        return App(go(fn), go(arg));
      // `{}`: the empty set, `@EmptyCollection.emptyCollection (Set α)
      // (Set.instEmptyCollection α)`, as Lean elaborates `∅`.
      case IrSetLit(:final elementType, elements: [])
          when env?[KName.parse('Set.instEmptyCollection')] != null:
        final alpha = go(elementType);
        final u = _universeOf(alpha);
        return mkApp(_c('EmptyCollection.emptyCollection', [u]), [
          App(_c('Set', [u]), alpha),
          App(_c('Set.instEmptyCollection', [u]), alpha),
        ]);
      // `{x ∈ T | P}` (no bounding set): `Set.ofPred T (λ x, P)`, as Lean
      // elaborates set-builder notation with Mathlib.
      case IrSetOf(:final binder, bound: null, :final predicate):
        if (env?[KName.parse('Set.ofPred')] == null) {
          throw const NativeUnsupported('sets without the Mathlib snapshot');
        }
        final ty = _binderType(binder);
        final level = _sortLevel(ty);
        final u = switch (level) {
          LSucc(:final of) => of,
          _ => throw const NativeUnsupported('a set of a non-type'),
        };
        return mkApp(_c('Set.ofPred', [u]), [
          ty,
          Lam(
            KName.parse(binder.name),
            ty,
            _under([ty], () => go(predicate, 1)),
          ),
        ]);
      // `s.f` on a compiled project structure: its projection `S.f` at the
      // structure's parameters (read off the target's type), then `s`.
      case IrProj(:final structure, :final field, :final target)
          when constants[structure] != null &&
              constants[ConstRef(
                    structure.module,
                    '${structure.name}.$field',
                  )] !=
                  null:
        final s = go(target);
        final (_, params) = appSpine(
          TypeChecker(env ?? (throw const NativeUnsupported('a field access')))
              .whnf(_typeOf(s)),
        );
        return mkApp(
          Const(
            constants[ConstRef(structure.module, '${structure.name}.$field')]!,
            const [],
          ),
          [...params, s],
        );
      // A standard function the environment declares (`sqrt`: `Real.sqrt`),
      // applied to its arguments, when it takes only explicit ones.
      // A standard function of a class (`inv`: `@Inv.inv α [Inv α] a`): its
      // carrier from its first argument, its instance resolved.
      case IrApp() when _classFunction(t) != null:
        return _classApplication(_classFunction(t)!, [
          for (final a in ir.appSpine(t).$2) go(a),
        ]);
      // `outParam(T)` is `T` (since 0.95.0): Lean's reducible identity, a
      // class parameter's mark only (`Prelude.outParam`), which the kernel
      // would reduce anyway; the term written without it.
      case IrApp(fn: IrConst(:final ref), :final arg)
          when ref == Prelude.outParam.ref:
        return go(arg);
      case IrApp() when _stdFunction(t) != null:
        final entry = _stdFunction(t)!;
        final ref = entry.ref;
        final name = KName.parse(entry.leanConstant);
        final decl = env![name]!;
        final args = ir.appSpine(t).$2;
        var type = decl.type;
        for (var i = 0; i < args.length; i++) {
          if (type is! Pi || type.info != BinderInfo.defaultInfo) {
            throw NativeUnsupported('the function ${ref.name} here');
          }
          type = type.body;
        }
        if (decl.levelParams.isNotEmpty) {
          throw NativeUnsupported('the universe-polymorphic ${ref.name}');
        }
        return mkApp(Const(name, const []), [for (final a in args) go(a)]);
      // An argument ProofLang leaves to Lean's inference (an implicit
      // index, `cons(5, nil)`'s `n`): no native elaboration infers it.
      case IrHole():
        throw const NativeUnsupported(
          'an argument left to inference (an implicit argument or `_`)',
        );
      default:
        throw NativeUnsupported('${t.runtimeType} terms');
    }
  }

  /// The kernel binder info of an IR binder (by its IR name: `implicit`,
  /// `strictImplicit`, `instance`, `explicit`), as Lean's: digests include
  /// it. For the λ, Π and (since 0.77.0) `∀` cases of [_t].
  static BinderInfo _binderInfo(String irInfo) => switch (irInfo) {
    'implicit' => BinderInfo.implicit,
    'strictImplicit' => BinderInfo.strictImplicit,
    'instance' => BinderInfo.instImplicit,
    _ => BinderInfo.defaultInfo,
  };

  /// The project constant heading [t], if it is a known (compiled) one, or
  /// the definition being compiled.
  ConstRef? _projectHead(IrTerm t) {
    final (head, _) = ir.appSpine(t);
    if (head is! IrConst) return null;
    return constants.containsKey(head.ref) || !head.ref.isStd ? head.ref : null;
  }

  /// A quantifier's binder type: ℕ, or (with an [env] to type equations
  /// over it) ℤ or a project inductive type.
  Expr _binderType(IrBinder b) {
    if (_isNat(b.type)) return nat;
    if (env == null) {
      throw const NativeUnsupported('quantifiers over other types than ℕ');
    }
    return _type(b.type);
  }

  /// The operators whose carrier is ℕ or ℤ, the left operand's type.
  static const _numeric = {
    IrBinaryOp.add,
    IrBinaryOp.sub,
    IrBinaryOp.mul,
    IrBinaryOp.div,
    IrBinaryOp.mod,
    IrBinaryOp.pow,
    IrBinaryOp.le,
    IrBinaryOp.lt,
    IrBinaryOp.ge,
    IrBinaryOp.gt,
    IrBinaryOp.dvd,
  };

  Expr _binary(IrBinaryOp op, Expr a, Expr Function() b) {
    if (_numeric.contains(op)) {
      // With an instance parameter in scope, Lean could take it for this
      // operation: the native choice must be the same ([_checkInstanceChoice]).
      final anyLocal = env != null && _localInstances().isNotEmpty;
      switch (_numericCarrier(a)) {
        case 'Int':
          if (anyLocal) _checkInstanceChoice(integer, fixed: true);
          return _intBinary(op, a, b);
        case 'Real':
          if (anyLocal) _checkInstanceChoice(_real, fixed: true);
          return _realBinary(op, a, b);
      }
      // Another carrier (a type with a class instance in scope, `G` with
      // `inst: Group(G)`): the operation through its class.
      final carrier = _classCarrier(a);
      if (carrier != null) {
        _checkInstanceChoice(carrier, fixed: false);
        return _classBinary(op, carrier, a, b());
      }
      if (anyLocal) _checkInstanceChoice(nat, fixed: true);
    }
    Expr arith(String h, Expr instance) => mkApp(
      _c(h, [Level.zero, Level.zero, Level.zero]),
      [nat, nat, nat, instance, a, b()],
    );
    Expr homog(String h, String cls) => arith(
      h,
      mkApp(_c('inst$cls', [Level.zero]), [nat, _c(_natInstance(cls))]),
    );
    switch (op) {
      case IrBinaryOp.add:
        return homog('HAdd.hAdd', 'HAdd');
      case IrBinaryOp.sub:
        return homog('HSub.hSub', 'HSub');
      case IrBinaryOp.mul:
        return homog('HMul.hMul', 'HMul');
      case IrBinaryOp.div:
        return homog('HDiv.hDiv', 'HDiv');
      case IrBinaryOp.mod:
        return homog('HMod.hMod', 'HMod');
      case IrBinaryOp.pow:
        // `@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat))
        // a b`: `instPowNat` is generic (`[NatPow α] → Pow α ℕ`).
        return arith(
          'HPow.hPow',
          mkApp(_c('instHPow', [Level.zero, Level.zero]), [
            nat,
            nat,
            mkApp(_c('instPowNat', [Level.zero]), [nat, _c('instNatPowNat')]),
          ]),
        );
      case IrBinaryOp.eq || IrBinaryOp.ne:
        final (carrier, level) = _carrier(a);
        final rel = op == IrBinaryOp.eq ? 'Eq' : 'Ne';
        return mkApp(Const(KName.parse(rel), [level]), [carrier, a, b()]);
      case IrBinaryOp.le:
        return mkApp(_c('LE.le', [Level.zero]), [nat, _c('instLENat'), a, b()]);
      case IrBinaryOp.lt:
        return mkApp(_c('LT.lt', [Level.zero]), [nat, _c('instLTNat'), a, b()]);
      case IrBinaryOp.ge:
        return mkApp(_c('GE.ge', [Level.zero]), [nat, _c('instLENat'), a, b()]);
      case IrBinaryOp.gt:
        return mkApp(_c('GT.gt', [Level.zero]), [nat, _c('instLTNat'), a, b()]);
      case IrBinaryOp.dvd:
        // `@Dvd.dvd ℕ Nat.instDvd a b`, as Lean elaborates `a ∣ b`.
        return mkApp(_c('Dvd.dvd', [Level.zero]), [
          nat,
          _c('Nat.instDvd'),
          a,
          b(),
        ]);
      case IrBinaryOp.and:
        return mkApp(_c('And'), [a, b()]);
      case IrBinaryOp.or:
        return mkApp(_c('Or'), [a, b()]);
      case IrBinaryOp.iff:
        return mkApp(_c('Iff'), [a, b()]);
      case IrBinaryOp.implies:
        // IR implications have no binder; the kernel Π does.
        return Pi(KName.anonymous, a, liftLooseBVars(b(), 1));
      case IrBinaryOp.compose:
        return _compose(a, b());
      // Sets, as Lean elaborates them with Mathlib (v4.36.0): `⊆` is the
      // lattice order `≤`, `∪`/`∩` its `max`/`min`, membership takes the
      // set first.
      case IrBinaryOp.mem || IrBinaryOp.notMem:
        final set = b();
        final (alpha, u, finite) = _collectionElement(set);
        final mem = _membership(alpha, u, set, a, finite: finite);
        return op == IrBinaryOp.mem ? mem : App(_c('Not'), mem);
      case IrBinaryOp.subset:
        final (alpha, u) = _setElement(a);
        return mkApp(_c('LE.le', [u]), [
          App(_c('Set', [u]), alpha),
          App(_c('Set.instLE', [u]), alpha),
          a,
          b(),
        ]);
      case IrBinaryOp.union || IrBinaryOp.inter:
        final (alpha, u) = _setElement(a);
        final (cls, inst) = op == IrBinaryOp.union
            ? ('Max.max', 'Set.instMax')
            : ('Min.min', 'Set.instMin');
        return mkApp(_c(cls, [u]), [
          App(_c('Set', [u]), alpha),
          App(_c(inst, [u]), alpha),
          a,
          b(),
        ]);
      default:
        throw NativeUnsupported('the operator ${op.symbol}');
    }
  }

  /// [op] at ℤ, as Lean elaborates it (`Int.instAdd`, `Int.instLEInt`, …):
  /// for [_binary], when the left operand is an integer. `/` and `%` are
  /// Euclidean division (`Int.instDiv`, `Int.instMod`: `0 ≤ a % b`), `∣`
  /// is `Int.instDvd` (`∃ c, b = a * c`).
  Expr _intBinary(IrBinaryOp op, Expr a, Expr Function() b) {
    Expr arith(String h, String inst) =>
        mkApp(_c(h, [Level.zero, Level.zero, Level.zero]), [
          integer,
          integer,
          integer,
          mkApp(_c('inst${h.split('.').first}', [Level.zero]), [
            integer,
            _c(inst),
          ]),
          a,
          b(),
        ]);
    Expr rel(String r, String inst) =>
        mkApp(_c(r, [Level.zero]), [integer, _c(inst), a, b()]);
    return switch (op) {
      IrBinaryOp.add => arith('HAdd.hAdd', 'Int.instAdd'),
      IrBinaryOp.sub => arith('HSub.hSub', 'Int.instSub'),
      IrBinaryOp.mul => arith('HMul.hMul', 'Int.instMul'),
      IrBinaryOp.div => arith('HDiv.hDiv', 'Int.instDiv'),
      IrBinaryOp.mod => arith('HMod.hMod', 'Int.instMod'),
      IrBinaryOp.dvd => rel('Dvd.dvd', 'Int.instDvd'),
      // `@HPow.hPow ℤ ℕ ℤ (@instHPow ℤ ℕ (@instPowNat ℤ Int.instNatPow))
      // a b`, as Lean elaborates it with `Init` (Mathlib's generated
      // modules pick `Monoid.Pow`; statements link by hash, which leaves
      // instances out).
      IrBinaryOp.pow => mkApp(
        _c('HPow.hPow', [Level.zero, Level.zero, Level.zero]),
        [
          integer,
          nat,
          integer,
          mkApp(_c('instHPow', [Level.zero, Level.zero]), [
            integer,
            nat,
            mkApp(_c('instPowNat', [Level.zero]), [
              integer,
              _c('Int.instNatPow'),
            ]),
          ]),
          a,
          _natExponent(b),
        ],
      ),
      IrBinaryOp.le => rel('LE.le', 'Int.instLEInt'),
      IrBinaryOp.lt => rel('LT.lt', 'Int.instLTInt'),
      IrBinaryOp.ge => rel('GE.ge', 'Int.instLEInt'),
      IrBinaryOp.gt => rel('GT.gt', 'Int.instLTInt'),
      _ => throw NativeUnsupported('the operator ${op.symbol} on ℤ'),
    };
  }

  /// [op] at ℝ, as Lean elaborates it with Mathlib (`Real.instAdd`,
  /// `Real.instLE`, division through `Real.instDivInvMonoid`, powers by a
  /// natural number through `Real.instMonoid`): for [_binary], when the
  /// left operand is real. `%` and `∣` on ℝ are outside the fragment.
  Expr _realBinary(IrBinaryOp op, Expr a, Expr Function() b) {
    final real = _real;
    Expr arith(String h, Expr instance) => mkApp(
      _c(h, [Level.zero, Level.zero, Level.zero]),
      [
        real,
        real,
        real,
        mkApp(_c('inst${h.split('.').first}', [Level.zero]), [real, instance]),
        a,
        b(),
      ],
    );
    Expr rel(String r, String inst) =>
        mkApp(_c(r, [Level.zero]), [real, _c(inst), a, b()]);
    switch (op) {
      case IrBinaryOp.add:
        return arith('HAdd.hAdd', _c('Real.instAdd'));
      case IrBinaryOp.sub:
        return arith('HSub.hSub', _c('Real.instSub'));
      case IrBinaryOp.mul:
        return arith('HMul.hMul', _c('Real.instMul'));
      case IrBinaryOp.div:
        return arith(
          'HDiv.hDiv',
          mkApp(_c('DivInvMonoid.toDiv', [Level.zero]), [
            real,
            _c('Real.instDivInvMonoid'),
          ]),
        );
      case IrBinaryOp.pow:
        // `@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ (@NPow.toPow ℝ (@Monoid.toNPow
        // ℝ Real.instMonoid))) a b`: the exponent is a natural number.
        return mkApp(_c('HPow.hPow', [Level.zero, Level.zero, Level.zero]), [
          real,
          nat,
          real,
          mkApp(_c('instHPow', [Level.zero, Level.zero]), [
            real,
            nat,
            mkApp(_c('NPow.toPow', [Level.zero]), [
              real,
              mkApp(_c('Monoid.toNPow', [Level.zero]), [
                real,
                _c('Real.instMonoid'),
              ]),
            ]),
          ]),
          a,
          _natExponent(b),
        ]);
      case IrBinaryOp.le:
        return rel('LE.le', 'Real.instLE');
      case IrBinaryOp.lt:
        return rel('LT.lt', 'Real.instLT');
      case IrBinaryOp.ge:
        return rel('GE.ge', 'Real.instLE');
      case IrBinaryOp.gt:
        return rel('GT.gt', 'Real.instLT');
      default:
        throw NativeUnsupported('the operator ${op.symbol} on ℝ');
    }
  }

  // -------------------------------------------------------------------
  // Classes: operations at a carrier through the instances in scope.

  /// The instance resolver over [env] ([NativeInstances]), built once:
  /// its indexes of parent projections and global instances.
  late final NativeInstances _instancesResolved = NativeInstances.of(env!);

  /// The binders in scope that are instances (their type a class applied
  /// to arguments, `inst : Group G`), each as a term at the current depth
  /// with its type: what class operations resolve from.
  List<(Expr, Expr)> _localInstances() {
    final n = _scope.length;
    // Innermost first, as Lean tries local instances.
    return [
      for (var i = n - 1; i >= 0; i--)
        if (_instanceTypes.contains(_scope[i]))
          (BVar(n - 1 - i), liftLooseBVars(_scope[i], n - i)),
    ];
  }

  /// The types [_telescope] elaborated for instance parameters (context
  /// entries of kind instance, `inst: Group(G)`), by identity: the scope
  /// holds those very objects while they are in scope, so [_localInstances]
  /// offers exactly the instance binders (a variable `xs : List ℕ` is
  /// none, though its type is an inductive's).
  final Set<Expr> _instanceTypes = Set.identity();

  /// An instance of the class [cls] at [carrier] (`Mul G`), from the
  /// instances in scope and the global ones; [NativeUnsupported] when none
  /// is found.
  Expr _resolve(String cls, Expr carrier, Level u) {
    final goal = App(Const(KName.parse(cls), [u]), carrier);
    final found = _instancesResolved.resolve(goal, _localInstances());
    if (found == null) throw NativeUnsupported('no instance of $cls here');
    return found;
  }

  /// The universe `u` of the type [t] (`t : Type u`). For class
  /// operations, whose constants take it.
  Level _universeOf(Expr t) => switch (_sortLevel(t)) {
    LSucc(:final of) => of,
    _ => throw const NativeUnsupported('a class at a non-type'),
  };

  /// The type of [a] when it is a carrier for class operations: neither ℕ
  /// nor ℤ nor ℝ (those have their own instances), and a type. Null
  /// otherwise, or without an [env]. For [_binary].
  Expr? _classCarrier(Expr a) {
    if (env == null) return null;
    bool numeric(Expr t) =>
        t is Const && const {'Nat', 'Int', 'Real'}.contains('${t.name}');
    // The syntactic hint first: ℕ arithmetic must not pay a kernel
    // inference per operation (a left-nested sum would be quadratic).
    final hint = _typeHint(a);
    if (hint != null && numeric(hint)) return null;
    final Expr type;
    try {
      type = hint ?? _typeOf(a);
    } on NativeUnsupported {
      return null;
    }
    // The carrier as written (`Set α`, an alias), unfolded only to tell.
    if (numeric(TypeChecker(env!).whnf(type))) return null;
    return _sortLevel(type) is LSucc ? type : null;
  }

  /// Refuses (as outside the fragment) an operation at [carrier] whose
  /// instance Lean might take from a local instance while the native one
  /// would not, or would take another: native statements link to Lean's
  /// by semantic hash, which leaves instances out, so the two must agree.
  /// - at ℕ, ℤ or ℝ ([fixed]: the native elaborator writes their own
  ///   instances), any local instance at that carrier (`inst: Mul(ℕ)`);
  /// - elsewhere, two or more local instances at it (`inst₁, inst₂:
  ///   Group(G)`: Lean takes the latest).
  /// For [_binary] and the class operations.
  void _checkInstanceChoice(Expr carrier, {required bool fixed}) {
    var count = 0;
    for (final (_, type) in _localInstances()) {
      final (_, args) = appSpine(type);
      if (args.isNotEmpty && args.first == carrier) count++;
    }
    if (fixed ? count > 0 : count > 1) {
      throw const NativeUnsupported(
        'a local instance at this type, which Lean might take instead',
      );
    }
  }

  /// [op] at the class [carrier], as Lean elaborates it there: the
  /// heterogeneous operator through the class's own (`@HMul.hMul G G G
  /// (@instHMul G (… : Mul G)) a b`), the order through `LE`/`LT`, and
  /// powers by a natural number through `Monoid`. For [_binary].
  Expr _classBinary(IrBinaryOp op, Expr carrier, Expr a, Expr b) {
    final u = _universeOf(carrier);
    Expr homogeneous(String cls, String base) =>
        mkApp(_c('$cls.h${cls.substring(1)}', [u, u, u]), [
          carrier,
          carrier,
          carrier,
          mkApp(_c('inst$cls', [u]), [carrier, _resolve(base, carrier, u)]),
          a,
          b,
        ]);
    Expr relation(String r, String cls) =>
        mkApp(_c(r, [u]), [carrier, _resolve(cls, carrier, u), a, b]);
    switch (op) {
      case IrBinaryOp.add:
        return homogeneous('HAdd', 'Add');
      case IrBinaryOp.sub:
        return homogeneous('HSub', 'Sub');
      case IrBinaryOp.mul:
        return homogeneous('HMul', 'Mul');
      case IrBinaryOp.div:
        return homogeneous('HDiv', 'Div');
      case IrBinaryOp.le:
        return relation('LE.le', 'LE');
      case IrBinaryOp.lt:
        return relation('LT.lt', 'LT');
      case IrBinaryOp.ge:
        return relation('GE.ge', 'LE');
      case IrBinaryOp.gt:
        return relation('GT.gt', 'LT');
      case IrBinaryOp.dvd:
        return relation('Dvd.dvd', 'Dvd');
      case IrBinaryOp.pow:
        final npow = mkApp(_c('Monoid.toNPow', [u]), [
          carrier,
          _resolve('Monoid', carrier, u),
        ]);
        return mkApp(_c('HPow.hPow', [u, Level.zero, u]), [
          carrier,
          nat,
          carrier,
          mkApp(_c('instHPow', [u, Level.zero]), [
            carrier,
            nat,
            mkApp(_c('NPow.toPow', [u]), [carrier, npow]),
          ]),
          a,
          b,
        ]);
      default:
        throw NativeUnsupported('the operator ${op.symbol} at this class');
    }
  }

  /// `0` or `1` at the class [carrier], as Lean writes them there:
  /// `@OfNat.ofNat G 0 (@Zero.toOfNat0 G (… : Zero G))`, and `One` for 1.
  Expr _classNumeral(BigInt n, Expr carrier) {
    final u = _universeOf(carrier);
    final (cls, toOfNat) = n == BigInt.zero
        ? ('Zero', 'Zero.toOfNat0')
        : ('One', 'One.toOfNat1');
    return mkApp(_c('OfNat.ofNat', [u]), [
      carrier,
      NatLit(n),
      mkApp(_c(toOfNat, [u]), [carrier, _resolve(cls, carrier, u)]),
    ]);
  }

  /// The standard function heading [t] when its Lean constant takes its
  /// carrier and class implicitly (`inv`: `Inv.inv : {α} → [Inv α] → α →
  /// α`), or null. For [_t], with [_classApplication].
  StdEntry? _classFunction(IrTerm t) {
    final (head, _) = ir.appSpine(t);
    if (head is! IrConst || !head.ref.isStd) return null;
    final entry = Prelude.byRef(head.ref);
    if (entry == null || entry.kind != StdKind.function) return null;
    final decl = env?[KName.parse(entry.leanConstant)];
    final type = decl?.type;
    return type is Pi && type.info != BinderInfo.defaultInfo ? entry : null;
  }

  /// [entry]'s Lean constant applied to [args] (the IR's: one per binder
  /// of [entry]'s IR type, type arguments included), its universes read
  /// off the type arguments and its instance arguments synthesized
  /// ([_instanceFor]). For [_t]: class functions (`inv`) and polymorphic
  /// standard ones (`card`, `filter`, `∏`, images).
  Expr _classApplication(StdEntry entry, List<Expr> args) {
    if (args.isEmpty) throw NativeUnsupported('${entry.ref.name} alone');
    final name = KName.parse(entry.leanConstant);
    final decl = env![name]!;
    // The IR's binders: which arguments are type arguments (implicit in
    // the IR), and their names.
    final irBinders = <IrBinder>[];
    for (var t = entry.type; t is IrPi; t = t.body) {
      irBinders.add(t.binder);
    }
    // Fewer arguments than binders is a partial application (`inv(G)`, a
    // function value): the rest stay unapplied.
    if (args.length > irBinders.length) {
      throw NativeUnsupported('the function ${entry.ref.name} here');
    }
    final irImplicit = <String, Expr>{};
    final explicitArgs = <Expr>[];
    for (var i = 0; i < args.length; i++) {
      if (irBinders[i].info.name == 'implicit') {
        irImplicit[irBinders[i].name] = args[i];
      } else {
        explicitArgs.add(args[i]);
      }
    }
    // The Lean constant's implicit binders take the IR's type arguments by
    // name (`Finset.prod {β α}` and the IR's `∏ α β` name them alike),
    // else, when no name matches at all, in order; each one's universe
    // (`{α : Type u}`) from its sort. A partial match is refused: the
    // binders left over could not be told apart.
    final leanImplicit = [
      for (Expr t = decl.type; t is Pi; t = t.body)
        if (t.info == BinderInfo.implicit) t,
    ];
    final byName = leanImplicit.every(
      (t) => irImplicit.containsKey('${t.name}'),
    );
    if (!byName &&
        leanImplicit.any((t) => irImplicit.containsKey('${t.name}'))) {
      throw NativeUnsupported('the function ${entry.ref.name} here');
    }
    final byOrder = [...irImplicit.values];
    if (leanImplicit.length != byOrder.length) {
      throw NativeUnsupported('the function ${entry.ref.name} here');
    }
    final implicitValues = <Expr>[];
    final levels = <KName, Level>{};
    for (var i = 0; i < leanImplicit.length; i++) {
      final t = leanImplicit[i];
      final value = byName ? irImplicit['${t.name}']! : byOrder[i];
      implicitValues.add(value);
      switch (t.type) {
        case Sort(level: LSucc(of: LParam(:final name))):
          levels[name] = _universeOf(value);
        case Sort(level: LParam(:final name)):
          levels[name] = _sortLevel(value);
        default:
          throw NativeUnsupported('the function ${entry.ref.name} here');
      }
    }
    if (decl.levelParams.any((p) => !levels.containsKey(p))) {
      throw NativeUnsupported('the function ${entry.ref.name} here');
    }
    final us = [for (final p in decl.levelParams) levels[p]!];
    var type = instantiateLevels(decl.type, decl.levelParams, us);
    Expr f = Const(name, us);
    var implicit = 0;
    var explicit = 0;
    while (type is Pi) {
      final pi = type;
      final Expr arg;
      if (pi.info == BinderInfo.instImplicit) {
        arg = _instanceFor(pi.type, entry.ref.name);
      } else if (pi.info == BinderInfo.implicit) {
        arg = implicitValues[implicit++];
      } else if (explicit < explicitArgs.length) {
        arg = explicitArgs[explicit++];
      } else {
        break;
      }
      f = App(f, arg);
      // (The arguments are open: terms under the statement's scope.)
      type = instantiate1Open(pi.body, arg);
    }
    if (explicit != explicitArgs.length) {
      throw NativeUnsupported('the function ${entry.ref.name} here');
    }
    return f;
  }

  /// An instance of [goal] (an instance binder's type, its arguments
  /// filled), as Lean synthesizes it: decidability by [_decide] (a
  /// predicate's pointwise, `DecidablePred p` as `λ x, …`), decidable
  /// equality at ℕ and ℤ by their instances, a class by the resolver.
  /// [NativeUnsupported] otherwise. For [_classApplication], whose
  /// function [what] names.
  Expr _instanceFor(Expr goal, String what) {
    final (head, args) = appSpine(goal);
    final cls = head is Const ? '${head.name}' : '';
    // Lean might take a local instance at this carrier instead
    // ([_checkInstanceChoice]): decidability is written here by hand
    // (fixed: any local one refuses), a class resolved as Lean would
    // (two or more refuse).
    if (args.isNotEmpty) {
      _checkInstanceChoice(
        args.first,
        fixed: const {
          'DecidablePred',
          'DecidableEq',
          'Decidable',
        }.contains(cls),
      );
    }
    switch (cls) {
      case 'DecidablePred' when args.length == 2:
        final alpha = args[0];
        final p = liftLooseBVars(args[1], 1);
        return Lam(
          KName.parse('a'),
          alpha,
          _under([alpha], () => _decide(_headBeta(App(p, BVar(0))))),
        );
      case 'DecidableEq' when args.length == 1:
        return switch (args.single) {
          Const(name: final n) when '$n' == 'Nat' => _c('instDecidableEqNat'),
          Const(name: final n) when '$n' == 'Int' => _c('Int.instDecidableEq'),
          _ => throw NativeUnsupported('decidable equality for $what here'),
        };
      case 'Decidable' when args.length == 1:
        return _decide(args.single);
    }
    final found = _instancesResolved.resolve(goal, _localInstances());
    if (found == null) throw NativeUnsupported('no instance for $what here');
    return found;
  }

  /// A `Decidable p` instance for the proposition [p], as Lean's instance
  /// search finds it: `gcd m n = 1` by `Nat.instDecidableCoprime` (Lean
  /// sees `Nat.Coprime`, reducible, through it), equality and the order on
  /// ℕ by `instDecidableEqNat`/`Nat.decLe`/`Nat.decLt`, equality on ℤ by
  /// `Int.instDecidableEq`, and the connectives from their parts. For
  /// [_instanceFor], which synthesizes filters' predicates.
  Expr _decide(Expr p) {
    final (head, args) = appSpine(p);
    final name = head is Const ? '${head.name}' : '';
    bool isNat(Expr t) => t is Const && '${t.name}' == 'Nat';
    bool isInt(Expr t) => t is Const && '${t.name}' == 'Int';
    switch (name) {
      case 'Eq' when args.length == 3 && isNat(args[0]):
        final (g, gArgs) = appSpine(args[1]);
        if (g is Const &&
            '${g.name}' == 'Nat.gcd' &&
            gArgs.length == 2 &&
            _isNatOne(args[2])) {
          return mkApp(_c('Nat.instDecidableCoprime'), gArgs);
        }
        return mkApp(_c('instDecidableEqNat'), [args[1], args[2]]);
      case 'Eq' when args.length == 3 && isInt(args[0]):
        return mkApp(_c('Int.instDecidableEq'), [args[1], args[2]]);
      case 'LE.le' when args.length == 4 && isNat(args[0]):
        return mkApp(_c('Nat.decLe'), [args[2], args[3]]);
      case 'LT.lt' when args.length == 4 && isNat(args[0]):
        return mkApp(_c('Nat.decLt'), [args[2], args[3]]);
      case 'And' || 'Or' when args.length == 2:
        return mkApp(
          _c(name == 'And' ? 'instDecidableAnd' : 'instDecidableOr'),
          [args[0], args[1], _decide(args[0]), _decide(args[1])],
        );
      case 'Not' when args.length == 1:
        return mkApp(_c('instDecidableNot'), [args[0], _decide(args[0])]);
    }
    throw const NativeUnsupported('a filter by an undecided predicate');
  }

  /// Whether [e] is the numeral `1 : ℕ` as Lean writes it (`@OfNat.ofNat ℕ
  /// 1 (instOfNatNat 1)`). For [_decide].
  static bool _isNatOne(Expr e) {
    final (head, args) = appSpine(e);
    return head is Const &&
        '${head.name}' == 'OfNat.ofNat' &&
        args.length == 3 &&
        args[1] == NatLit(BigInt.one);
  }

  /// [e] with its head β-reduced (`(λ x, b) a` → `b[a]`), open arguments
  /// lifted ([instantiate1Open]). For [_instanceFor]'s pointwise
  /// predicates.
  static Expr _headBeta(Expr e) {
    final (head, args) = appSpine(e);
    var f = head;
    var i = 0;
    while (f is Lam && i < args.length) {
      f = instantiate1Open(f.body, args[i++]);
    }
    return mkApp(f, args.sublist(i));
  }

  /// The standard function heading the application [t] (`sqrt`) when the
  /// environment declares its Lean constant, or null. For [_t].
  StdEntry? _stdFunction(IrTerm t) {
    final (head, _) = ir.appSpine(t);
    if (head is! IrConst || !head.ref.isStd) return null;
    final entry = Prelude.byRef(head.ref);
    if (entry == null || entry.kind != StdKind.function) return null;
    return env?[KName.parse(entry.leanConstant)] == null ? null : entry;
  }

  /// The element type and universe of the set or finite set [s], and
  /// whether it is finite (`s : Finset.{u} α` gives `(α, u, true)`). For
  /// membership and bounded quantifiers ([_membership]).
  (Expr, Level, bool) _collectionElement(Expr s) {
    if (env?[KName.parse('Finset')] != null) {
      final type = TypeChecker(env!).whnfCore(_typeOf(s));
      final (head, args) = appSpine(type);
      if (head is Const &&
          '${head.name}' == 'Finset' &&
          args.length == 1 &&
          head.levels.length == 1) {
        return (args.single, head.levels.single, true);
      }
    }
    final (alpha, u) = _setElement(s);
    return (alpha, u, false);
  }

  /// `x ∈ s` for [s] a set or ([finite]) a finite set of [alpha] at the
  /// universe [u], as Lean elaborates it: `@Membership.mem α (Set α)
  /// (Set.instMembership α) s x`, or through `SetLike` for `Finset`
  /// (`@SetLike.instMembership (Finset α) α (Finset.instSetLike α)`).
  Expr _membership(
    Expr alpha,
    Level u,
    Expr s,
    Expr x, {
    required bool finite,
  }) {
    final collection = App(_c(finite ? 'Finset' : 'Set', [u]), alpha);
    final instance = finite
        ? mkApp(_c('SetLike.instMembership', [u, u]), [
            collection,
            alpha,
            App(_c('Finset.instSetLike', [u]), alpha),
          ])
        : App(_c('Set.instMembership', [u]), alpha);
    return mkApp(_c('Membership.mem', [u, u]), [
      alpha,
      collection,
      instance,
      s,
      x,
    ]);
  }

  /// The element type and universe of the set [s] (`s : Set.{u} α` gives
  /// `(α, u)`), its type inferred by the kernel. For [_binary]'s set
  /// operators and [_collectionElement].
  (Expr, Level) _setElement(Expr s) {
    if (env?[KName.parse('Set')] == null) {
      throw const NativeUnsupported('sets without the Mathlib snapshot');
    }
    final type = TypeChecker(env!).whnfCore(_typeOf(s));
    final (head, args) = appSpine(type);
    if (head is! Const ||
        '${head.name}' != 'Set' ||
        args.length != 1 ||
        head.levels.length != 1) {
      throw const NativeUnsupported('a set operation on a non-set');
    }
    return (args.single, head.levels.single);
  }

  /// `f ∘ g` as Lean elaborates it, `@Function.comp α β δ f g` with
  /// `g : α → β` and `f : β → δ` (non-dependent: their types are read off
  /// the kernel's inference), each universe the level of its type's sort.
  /// For [_binary].
  Expr _compose(Expr f, Expr g) {
    final tc = TypeChecker(env ?? (throw const NativeUnsupported('∘')));
    final fType = tc.whnf(_typeOf(f)), gType = tc.whnf(_typeOf(g));
    // Non-dependent: a body may mention the scope (loose variables from 1
    // on), not the Π's own binder (0).
    if (fType is! Pi ||
        gType is! Pi ||
        _hasLooseBVarBelow(fType.body, 1) ||
        _hasLooseBVarBelow(gType.body, 1)) {
      throw const NativeUnsupported('∘ of dependent or non-functions');
    }
    // The codomain, out from under the binder it does not use.
    final delta = instantiate1(fType.body, _c('Nat'));
    final alpha = gType.type, beta = fType.type;
    return mkApp(
      _c('Function.comp', [
        _sortLevel(alpha),
        _sortLevel(beta),
        _sortLevel(delta),
      ]),
      [alpha, beta, delta, f, g],
    );
  }

  /// The exponent [b] of a power on ℤ or ℝ, which must be a natural number
  /// (`HPow ℝ ℕ ℝ`): a real exponent (`x ^ y`, Mathlib's `rpow`) is outside
  /// the fragment, rather than an ill-typed term. For [_intBinary] and
  /// [_realBinary].
  Expr _natExponent(Expr Function() b) {
    final e = b();
    final type = _typeHint(e) ?? TypeChecker(env!).whnf(_typeOf(e));
    if (type is! Const || '${type.name}' != 'Nat') {
      throw const NativeUnsupported('a power whose exponent is not natural');
    }
    return e;
  }

  /// The `Init` instance of [cls]'s homogeneous class on ℕ.
  static String _natInstance(String cls) => switch (cls) {
    'HAdd' => 'instAddNat',
    'HSub' => 'instSubNat',
    'HMul' => 'instMulNat',
    'HDiv' => 'Nat.instDiv',
    'HMod' => 'Nat.instMod',
    _ => throw ArgumentError(cls),
  };
}

/// The regular hints of a native definition: one above the highest
/// definition its value unfolds to (Lean's definitional height), so lazy
/// δ-reduction unfolds it first.
Hints nativeHints(Expr value, KernelEnv env) {
  var h = 0;
  final seen = <Expr>{};
  void go(Expr e) {
    if (!seen.add(e)) return;
    switch (e) {
      case Const(:final name):
        final d = env[name];
        if (d is DefinitionDecl && d.hints is RegularHints) {
          final dh = (d.hints as RegularHints).height;
          if (dh + 1 > h) h = dh + 1;
        }
      case App(:final fn, :final arg):
        go(fn);
        go(arg);
      case Lam(:final type, :final body) || Pi(:final type, :final body):
        go(type);
        go(body);
      default:
    }
  }

  go(value);
  return RegularHints(h);
}
