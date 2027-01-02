// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../diagnostics/diagnostic.dart';
import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';
import '../ir/lean_maps.dart';
import '../proof/proof_planner.dart';
import '../source/source_file.dart';
import '../std/number_casts.dart';
import '../std/prelude.dart';
import '../version.dart';
import 'lean_names.dart';
import 'source_map.dart';

/// Thrown when the IR contains something with no faithful Lean rendering.
/// The generator never approximates (`doc/lean_backend.md` §2.1, after
/// ApolloVM's `UnsupportedSyntaxError`).
final class UnsupportedConstructError extends Error {
  final String message;

  UnsupportedConstructError(this.message);

  @override
  String toString() => 'UnsupportedConstructError: $message';
}

/// What the generated Lean prints last when it has stubbed theorems
/// (`#eval` of this string, since 0.67.0): its message shows Lean read the
/// whole file, so the stubs stand. For `ModuleVerification.ranToEnd`.
const moduleEndMarker = 'ProofLang: end of module';

/// A declaration whose axioms the kernel audit checks: one per obligation.
@immutable
final class AuditTarget {
  /// Fully qualified Lean name, as `#print axioms` reports it.
  final String leanName;
  final IrObligation obligation;
  final ProofPlan plan;

  const AuditTarget(this.leanName, this.obligation, this.plan);
}

/// One generated Lean module.
@immutable
final class LeanModuleOutput {
  final String proofLangModule;
  final String leanModule;

  /// Path relative to the Lean project root.
  final String path;
  final String text;
  final LeanSourceMap sourceMap;
  final List<AuditTarget> audits;

  /// Lean modules this one imports that ProofLang generated.
  final List<String> generatedImports;

  LeanModuleOutput({
    required this.proofLangModule,
    required this.leanModule,
    required this.path,
    required this.text,
    required this.sourceMap,
    required List<AuditTarget> audits,
    required List<String> generatedImports,
  }) : audits = List.unmodifiable(audits),
       generatedImports = List.unmodifiable(generatedImports);
}

/// Mathlib modules every generated file imports: what the `automatic`
/// portfolio's tactics need, plus the basic algebra/order/logic lemmas that
/// hand-written `by:` blocks most often use. Targeted rather than
/// `import Mathlib` (~1.5 s instead of ~40 s per Lean run; measured).
const List<String> baseLeanImports = [
  'Aesop',
  'Mathlib.Algebra.Order.Field.Basic',
  'Mathlib.Data.Set.Basic',
  'Mathlib.Order.Basic',
  'Mathlib.Tactic.ByContra',
  'Mathlib.Tactic.Linarith',
  'Mathlib.Tactic.NormNum',
  'Mathlib.Tactic.Positivity',
  'Mathlib.Tactic.Ring',
  'Mathlib.Tactic.FieldSimp',
];

/// IR → Lean 4 source, deterministically (`doc/lean_backend.md` §2).
final class LeanCodegen {
  final IrTerm? Function(ConstRef ref) typeOf;
  final IrStructure? Function(ConstRef ref) structureOf;

  /// The extern declaration behind [ref], if it is one: references to it are
  /// written as its Lean name, and its Lean module is imported.
  final IrExtern? Function(ConstRef ref) externOf;

  /// What a constant unfolds to as the elaborator reads the type of an
  /// applied local (`Environment.anyUnfolding`, since 0.135.0): an extern's
  /// unfolding or a definition's. When not given, an extern's alone, from
  /// [externOf].
  final IrTerm? Function(ConstRef ref) unfoldingOf;
  final ProofPlanner planner;

  /// Extra Mathlib imports from `prooflang.toml` (`[lean] imports`).
  final List<String> extraImports;

  /// Obligation id → the script an earlier build's search found for it
  /// (the build's search cache). A `search` obligation with a known script
  /// replays it first and searches only if the replay fails, so a found
  /// proof costs one run of its steps instead of a whole search.
  final Map<String, String> knownSearchScripts;

  /// Theorems an earlier build verified, whose key is unchanged (`verify
  /// --incremental`, since 0.67.0): each is written as an `axiom` of its
  /// statement, which Lean does not prove again and later declarations cite
  /// as before, and has no audit (its record is the earlier one). A mutual
  /// theorem is (since 0.70.0) only with its whole group, whose members
  /// are then axioms outside any `mutual` block (which takes none); the
  /// caller ([buildLean]) never stubs a group in part.
  final Set<ConstRef> stubbedTheorems;

  LeanCodegen({
    required this.typeOf,
    required this.structureOf,
    required this.externOf,
    required this.planner,
    IrTerm? Function(ConstRef ref)? unfoldingOf,
    this.extraImports = const [],
    this.knownSearchScripts = const {},
    this.stubbedTheorems = const {},
  }) : unfoldingOf =
           unfoldingOf ??
           ((ref) {
             final extern = externOf(ref);
             return extern == null ? null : unfoldingAsFunction(extern);
           });

  List<Diagnostic> get diagnostics => planner.diagnostics;

  LeanModuleOutput generate(IrModule module, {required String sourcePath}) =>
      _ModuleWriter(this, module, sourcePath).write();
}

/// Writes one module, tracking line numbers for the source map.
final class _ModuleWriter {
  final LeanCodegen gen;
  final IrModule module;
  final String sourcePath;

  final List<String> _lines = [];
  final List<SourceMapEntry> _map = [];
  final List<AuditTarget> _audits = [];

  /// The declaration being written, for self-references in recursion.
  ConstRef? _current;

  /// Whether the term being written is inside a cast's operand that does not
  /// tell its own type ([_tellsNatural]), so each natural numeral states its
  /// own, `(3 : ℕ)` (since 0.136.0). Set by [_term] at a cast, and restored
  /// after it.
  bool _ascribesNaturals = false;

  /// Whether the declaration being written states every argument of its
  /// constants, `@f a b` ([_writesCategoryStructure], since 0.144.0). Set
  /// with [_current], and read by [_needsExplicitForm].
  bool _statesArguments = false;

  /// The proof [_term] is writing for Lean to read before what is expected of
  /// it, `(… :)`, which it writes once (since 0.159.0).
  IrTerm? _readAlone;

  /// The Lean names of the proofs that a composition of functions has a property
  /// both have: `{α} {β} {γ} {g} {f} (hg) (hf)`. For [_term].
  static const _composedProperties = {
    'Function.Bijective.comp',
    'Function.Injective.comp',
    'Function.Surjective.comp',
  };

  /// The universe variables the declaration being written mentions (since
  /// 0.154.0). Set with [_current], and read by [_instanceBoundResultOf], which
  /// writes no other constant's.
  Set<String> _ownLevels = const {};

  /// The first name component of each of the module's declarations
  /// (`id`, of `OrderHom.id` imported as `Imported.id`), resolved once from
  /// [module] (since 0.98.0). Inside the module's namespace, Lean resolves
  /// a global of that name to the module's own declaration, so [_const]
  /// qualifies the global (`_root_.id`), as it does for a local.
  /// Not an extern's: it declares nothing in Lean (a comment), its uses
  /// are the Lean constant itself.
  late final Set<String> _moduleNamesResolved = {
    for (final d in module.decls)
      if (d is! IrExtern) d.ref.name.split('.').first,
  };

  _ModuleWriter(this.gen, this.module, this.sourcePath);

  int get _nextLine => _lines.length + 1;

  void _line([String text = '']) => _lines.add(text);

  LeanModuleOutput write() {
    // The planner may only cite theorems this module's Lean can name.
    gen.planner.enterModule(module.name, module.imports);
    final obligations = {
      for (final o in module.obligations) _originKey(o.origin): o,
    };
    // `if c then …` and `Finset.filter p` need `Decidable c` /
    // `DecidablePred p`, which a user-defined proposition has no instance
    // of. `open Classical` supplies one at low priority, so real instances
    // (e.g. `Nat.decEq` for `gcd(n, r) = 1`) still win and the terms stay
    // definitionally Mathlib's.
    // `Finset.image` likewise needs `DecidableEq` of the image's type.
    final needsClassical = _anyTerm(
      (t) =>
          t is IrIte ||
          (t is IrConst &&
              (t.ref == Prelude.filter.ref ||
                  t.ref == Prelude.finsetImage.ref)),
    );

    _line('-- Generated by ProofLang $prooflangVersion from $sourcePath.');
    _line('-- Do not edit: changes are overwritten by `prooflang build`.');
    for (final imp in [
      ..._imports(),
      if (_usesSearchResolved) LeanNames.searchModule,
    ]) {
      _line('import $imp');
    }
    _line();
    // No auto-bound implicits: an unknown name must be an error, never a
    // silently introduced variable (brief §17).
    _line('set_option autoImplicit false');
    // As Mathlib is built (since 0.147.0): at Lean's own depth, 1, search
    // gives up on instances Mathlib's statements use (the `Norm` of
    // `(F →L[𝕜] G) →L[𝕜] (E →L[𝕜] F) →L[𝕜] E →L[𝕜] G`).
    _line('set_option maxSynthPendingDepth 3');
    // The portfolio's `first | (tac; done) | …` is unused/unreachable by
    // design, and a structure named like its module (`Monoid` in
    // `Benchmark.Monoid`) follows from ProofLang's naming, not the author.
    _line('set_option linter.unusedTactic false');
    _line('set_option linter.unreachableTactic false');
    _line('set_option linter.dupNamespace false');
    // Mathlib's linter against a constructor it keeps for itself, which an
    // imported statement may have (since 0.148.0): `ModuleCat.of R M` is
    // `ModuleCat._mkInternal …`. Style, not soundness, and an error by default.
    if (_mentionsInternalConstructor()) {
      _line('set_option linter.internalConstructors false');
    }
    // Lean compares no `match` on a variable with the `casesOn` it stands for,
    // as "smart unfolding" keeps it closed (since 0.150.0). It changes what
    // elaboration tries, not what the kernel accepts.
    if (_mentionsCaseAnalysis()) {
      _line('set_option smartUnfolding false');
    }
    _line();
    _line('noncomputable section');
    if (needsClassical) _line('open Classical');
    // With autoImplicit off, universe variables must be declared.
    final universes = _universeVariables();
    if (universes.isNotEmpty) {
      _line('universe ${universes.map(LeanNames.component).join(' ')}');
    }
    _line();
    final ns = LeanNames.namespaceOf(module.name);
    _line('namespace $ns');
    final decls = module.decls;
    for (var i = 0; i < decls.length; i++) {
      final d = decls[i];
      // A run of mutual declarations of one kind is one Lean `mutual … end`
      // block: inductive types, and (since 0.53.0) definitions or theorems.
      // A stubbed mutual theorem group (since 0.70.0: `--incremental`
      // stubs a group whole or not at all) is axioms, outside any block.
      bool sameGroup(IrDecl x, IrDecl y) =>
          _mutualKind(x) != null &&
          _mutualKind(x) == _mutualKind(y) &&
          !gen.stubbedTheorems.contains(x.ref);
      final inBlock =
          _mutualKind(d) != null && !gen.stubbedTheorems.contains(d.ref);
      final opensMutual = inBlock && (i == 0 || !sameGroup(decls[i - 1], d));
      final closesMutual =
          inBlock && (i == decls.length - 1 || !sameGroup(d, decls[i + 1]));
      _line();
      if (opensMutual) {
        // A `mutual` block takes declarations only, not `set_option … in`:
        // a member's larger budget ([_needsSearchBudget]) wraps the block.
        final group = [
          for (final x in decls.skip(i))
            if (sameGroup(d, x)) x,
        ];
        if (group.any((x) => _needsSearchBudget(x, obligations))) {
          _line('set_option maxHeartbeats $_searchDeclarationHeartbeats in');
        }
        _line('mutual');
      }
      _current = d.ref;
      _statesArguments = _writesCategoryStructure(d);
      _ownLevels = _levelsOf(_termsOf(d));
      _decl(d, obligations);
      if (closesMutual) _line('end');
    }
    _current = null;
    _statesArguments = false;
    _line();
    _line('end $ns');
    _line();
    _line('end');
    if (_audits.isNotEmpty) {
      _line();
      _line('-- ProofLang kernel audit (doc/lean_backend.md §5).');
      for (final a in _audits) {
        _line('#print axioms ${a.leanName}');
      }
    }
    // With stubs, the end marker (only then: other modules' text, and so
    // their goldens and build keys, stay as they were).
    if (module.decls.any(
      (d) => d is IrTheorem && gen.stubbedTheorems.contains(d.ref),
    )) {
      _line();
      _line('#eval "$moduleEndMarker"');
    }
    return LeanModuleOutput(
      proofLangModule: module.name,
      leanModule: LeanNames.leanModuleOf(module.name),
      path: LeanNames.leanFileOf(module.name),
      text: '${_lines.join('\n')}\n',
      sourceMap: LeanSourceMap(_map),
      audits: _audits,
      generatedImports: [
        if (_usesSearchResolved) LeanNames.searchModule,
        for (final m in module.imports) LeanNames.leanModuleOf(m),
      ],
    );
  }

  /// Whether [d] is a theorem whose proof runs a search inside a
  /// structured proof, so that its declaration gets the larger heartbeat
  /// budget (see the [IrTheorem] case of [_decl]). For [_decl], and for
  /// [write], which gives a mutual group's the whole block.
  static bool _needsSearchBudget(
    IrDecl d,
    Map<String, IrObligation> obligations,
  ) {
    if (d is! IrTheorem) return false;
    final proof = obligations['thm:${d.ref.qualified}']?.proof;
    return proof is! IrStrategyProof && _specUsesSearch(proof);
  }

  /// The heartbeat limit a Lean tactic proof opens by setting (`set_option
  /// maxHeartbeats 1000000 in …`), or null (since 0.157.0). Written there it
  /// covers the proof alone, while a statement can be what takes long: [_decl]
  /// sets it for the whole theorem. An import writes such a proof for the few
  /// theorems that need it (`LeanToIr._pastLeansTimeLimit`).
  static String? _statedHeartbeats(IrProofSpec? proof) => proof is IrTacticProof
      ? RegExp(r'^\s*set_option\s+maxHeartbeats\s+(\d+)\s+in\b')
            .firstMatch(proof.text)
            ?.group(1)
      : null;

  /// The kind of `mutual` group [d] belongs to, or null when it is not
  /// mutual: consecutive declarations of one kind are one `mutual … end`
  /// block ([generate]); a mutual inductive group followed by a mutual
  /// definition group is two.
  static Object? _mutualKind(IrDecl d) => switch (d) {
    IrInductive(mutual: true) => IrInductive,
    // A group number of its own per run in the source (since 0.53.0).
    IrDefinition(:final mutualGroup?) => ('definition', mutualGroup),
    IrTheorem(:final mutualGroup?) => ('theorem', mutualGroup),
    _ => null,
  };

  /// Whether any obligation of the module (or any claim of a structured
  /// proof) uses `strategy search`, which needs the search support module.
  late final bool _usesSearchResolved = module.obligations.any(
    (o) => _specUsesSearch(o.proof),
  );

  static bool _specUsesSearch(IrProofSpec? p) => switch (p) {
    IrStrategyProof(:final name) => name == 'search',
    IrStructuredProof(:final steps, :final conclusion) =>
      steps.any(
            (s) => switch (s) {
              IrHave(:final proof) ||
              IrObtain(:final proof) => _specUsesSearch(proof),
              _ => false,
            },
          ) ||
          _specUsesSearch(conclusion),
    // A calculation's links are proofs too (null: `strategy automatic`).
    IrCalcProof(:final proofs) => proofs.any(_specUsesSearch),
    IrCasesProof(:final left, :final right) ||
    IrSplitProof(
      :final left,
      :final right,
    ) => _specUsesSearch(left) || _specUsesSearch(right),
    IrInductionProof(:final zero, :final succ) =>
      _specUsesSearch(zero) || _specUsesSearch(succ),
    IrStrongInductionProof(:final body) => _specUsesSearch(body),
    IrShapeCasesProof(:final cases) => cases.any(
      (c) => _specUsesSearch(c.proof),
    ),
    IrStructuralInductionProof(:final cases) => cases.any(
      (c) => _specUsesSearch(c.proof),
    ),
    _ => false,
  };

  static String _originKey(IrOrigin o) => switch (o) {
    TheoremOrigin(:final theorem) => 'thm:${theorem.qualified}',
    InstanceLawOrigin(:final instance, :final law) =>
      'law:${instance.qualified}:$law',
  };

  bool _anyTerm(bool Function(IrTerm) test) {
    var found = false;
    void check(IrTerm t) => visitTerm(t, (x, _) {
      if (test(x)) found = true;
    });
    for (final t in _allTerms()) {
      check(t);
    }
    return found;
  }

  Iterable<IrTerm> _allTerms() sync* {
    for (final d in module.decls) {
      yield* _termsOf(d);
    }
    for (final o in module.obligations) {
      yield* _typesOf(o.context);
      yield o.goal;
      yield* _proofTerms(o.proof);
    }
  }

  /// The types of [context]'s entries. For [_allTerms] and [_termsOf].
  static Iterable<IrTerm> _typesOf(List<IrContextEntry> context) =>
      context.map((e) => e.binder.type);

  /// The terms [d]'s generated Lean is written from, its proof aside. For
  /// [_allTerms] and [_writesCategoryStructure].
  Iterable<IrTerm> _termsOf(IrDecl d) sync* {
    switch (d) {
      case IrDefinition(
        :final params,
        :final type,
        :final value,
        :final terminationBy,
      ):
        yield* _typesOf(params);
        yield type;
        yield value;
        if (terminationBy != null) yield terminationBy;
      case IrTheorem(:final context, :final statement) ||
          IrAxiom(:final context, :final statement):
        yield* _typesOf(context);
        yield statement;
      case IrLaw(:final params, :final statement):
        yield* _typesOf(params);
        yield statement;
      case IrExtern(
        :final params,
        :final type,
        :final value,
        :final projection,
      ):
        yield* _typesOf(params);
        yield type;
        if (value != null) yield value;
        // Its projection's `rfl` check is over the constructor's
        // parameters (since 0.85.0), which may be another module's
        // extern: their universes and imports are this module's too.
        if (projection != null) {
          if (gen.externOf(projection.constructor) case final ctor?) {
            yield* _typesOf(ctor.params);
            yield IrConst(projection.constructor);
          }
        }
      case IrStructure(:final params, :final parents, :final fields):
        yield* _typesOf(params);
        yield* parents;
        yield* fields.map((f) => f.type);
      case IrCoercion(:final function, :final source, :final target):
        yield IrConst(function);
        yield source;
        yield target;
      case IrInductive(:final params, :final constructors, :final type):
        yield* _typesOf(params);
        yield type;
        for (final c in constructors) {
          yield* _typesOf(c.fields);
          if (c.result case final r?) yield r;
        }
      case IrInstance(:final target, :final fieldValues):
        yield target;
        yield* fieldValues.map((f) => f.$2);
    }
  }

  /// Whether [d] writes out a structure of Mathlib's category theory
  /// (`NatTrans.mk …`), gives a proof of one (`Cone.ext._proof_3 …`, whose
  /// type says which cones), or takes a component of what one of its
  /// constants gives (`(f ≫ g).1`, an arrow of a product category), so each
  /// of its constants states every argument ([_statesArguments], since
  /// 0.144.0).
  /// There Lean's elaborator meets a `NatTrans F G` where an arrow `F ⟶ G`
  /// is stated, or an object written out where a name is, before it knows
  /// the category or the objects, and takes the wrong ones or none.
  bool _writesCategoryStructure(IrDecl d) {
    bool isCategoryTheory(IrTerm head) =>
        head is IrConst && _isOfCategoryTheory(head.ref);
    // Such a proof's own check (since 0.147.0): its type is one Lean
    // abstracted, never read from text (`Cocone.whiskering._proof_2`).
    // Since 0.148.0 also one of another part of Mathlib that is about it
    // (`GrpCat.uliftFunctor._proof_1`).
    if (d is IrExtern &&
        d.leanName.contains('._proof_') &&
        (d.leanName.startsWith('CategoryTheory.') ||
            _termsOf(d)
                .any((t) => referencedConstants(t).any(_isOfCategoryTheory)))) {
      return true;
    }
    // An unfolding by a construction that takes a functor only a composition
    // mentions (since 0.155.0, `StructuredArrow.map₂`), as a definition's.
    if (d is IrExtern) {
      IrTerm? value = d.value;
      while (value is IrLam) {
        value = value.body;
      }
      final head = value == null ? null : appSpine(value).$1;
      if (head is IrConst &&
          isCategoryTheory(head) &&
          _takesFunctorOnlyComposed(head.ref)) {
        return true;
      }
    }
    // A definition that is one of its constructions (since 0.147.0):
    // `CostructuredArrow.map₂` is `Comma.map α (Discrete.natTrans …)`, whose
    // functor `F₂` only a composition's type mentions, and Mathlib names. So
    // is one by the module's own definition of such an object:
    // `isoFunctorOfIsoInverse i` is `isoInverseOfIsoFunctor i` at the
    // equivalences reversed, which `i` does not tell.
    if (d is IrDefinition) {
      IrTerm value = d.value;
      while (value is IrLam) {
        value = value.body;
      }
      final head = appSpine(value).$1;
      if (isCategoryTheory(head)) return true;
      if (head is IrConst && gen.externOf(head.ref) == null) {
        var result = gen.typeOf(head.ref);
        while (result is IrPi) {
          result = result.body;
        }
        if (result != null && isCategoryTheory(appSpine(result).$1)) {
          return true;
        }
      }
    }
    var found = false;
    for (final t in _termsOf(d)) {
      visitTerm(t, (x, _) {
        if (x is IrConst && isCategoryTheory(x)) {
          final lean = gen.externOf(x.ref)!.leanName;
          found |= lean.endsWith('.mk') || lean.contains('._proof_');
        } else if (x is IrApp) {
          final (head, args) = appSpine(x);
          found |=
              head is IrConst &&
              (head.ref == Prelude.fst.ref || head.ref == Prelude.snd.ref) &&
              args.length == 3 &&
              args.last is IrApp &&
              isCategoryTheory(appSpine(args.last).$1);
        }
      });
      if (found) return true;
    }
    return d is IrTheorem && _composesStructures(d);
  }

  /// Whether the theorem [d] composes as an arrow one of its own variables that
  /// it takes as the structure the arrows are (since 0.160.0): `(α ≫ β).f`, of
  /// `α : FormalCoproduct.Hom X Y`, which Mathlib's `@[simps]` states of the
  /// category that makes them arrows. Nothing in it tells Lean which category,
  /// before that is asked of `f`. For [_writesCategoryStructure].
  bool _composesStructures(IrTheorem d) {
    final types = _typesOf(d.context).toList();
    var body = d.statement;
    while (true) {
      if (body case IrPi(:final binder, body: final inner)) {
        types.add(binder.type);
        body = inner;
      } else if (body case IrQuant(
        kind: IrQuantKind.forall,
        :final binder,
        bound: null,
        body: final inner,
      )) {
        types.add(binder.type);
        body = inner;
      } else {
        break;
      }
    }
    bool isStructure(IrTerm type) {
      final head = appSpine(type).$1;
      return head is IrConst && _isOfCategoryTheory(head.ref);
    }

    return anySubterm(body, (t, depth) {
      if (t is! IrApp) return false;
      final (head, args) = appSpine(t);
      if (head is! IrConst ||
          args.length != 7 ||
          gen.externOf(head.ref)?.leanName !=
              'CategoryTheory.CategoryStruct.comp') {
        return false;
      }
      // {obj} [self] {X} {Y} {Z} (f) (g)
      return args.skip(5).any((arrow) {
        if (arrow is! IrBVar) return false;
        final at = types.length - 1 - (arrow.index - depth);
        return at >= 0 && at < types.length && isStructure(types[at]);
      });
    });
  }

  /// Whether [ref] has an implicit parameter that its explicit ones mention, but
  /// only inside a composition of functors (since 0.155.0): `Comma.map {F₁ F₂
  /// F} (α : F₁ ⋙ L' ⟶ L ⋙ F) (β : R ⋙ F ⟶ F₂ ⋙ R')`. Lean cannot tell `F₁`
  /// from an `α` between functors written another way, `fromPUnit L`. For
  /// [_writesCategoryStructure].
  bool _takesFunctorOnlyComposed(ConstRef ref) {
    final params = <IrBinder>[];
    for (var type = gen.typeOf(ref); type is IrPi; type = type.body) {
      params.add(type.binder);
    }
    bool isComposition(IrTerm t) {
      final (head, args) = appSpine(t);
      return args.isNotEmpty &&
          head is IrConst &&
          gen.externOf(head.ref)?.leanName == 'CategoryTheory.Functor.comp';
    }

    for (final (i, p) in params.indexed) {
      if (p.info != BinderInfo.implicit) continue;
      final (type, _) = appSpine(p.type);
      if (type is! IrConst ||
          gen.externOf(type.ref)?.leanName != 'CategoryTheory.Functor') {
        continue;
      }
      var composed = false;
      var alone = false;
      for (var j = i + 1; j < params.length; j++) {
        if (params[j].info != BinderInfo.explicit) continue;
        final index = j - 1 - i;
        if (!hasLooseBVar(params[j].type, index)) continue;
        final withoutCompositions = transformTerm(
          params[j].type,
          (t, _) => isComposition(t) ? const IrHole() : null,
        );
        if (hasLooseBVar(withoutCompositions, index)) {
          alone = true;
        } else {
          composed = true;
        }
      }
      if (composed && !alone) return true;
    }
    return false;
  }

  /// Whether [t] is a composition `f ≫ g` in a category (since 0.151.0).
  /// Beside a value [_isStructureOfArrows] holds of, [_term] writes an
  /// equation with every argument stated: Lean reads the arrows' types to
  /// find the category, and `f.toHom : X.Hom Y` names none, so it is left
  /// with `?X ⟶ ?Z` against `X.Hom Z` (`LocallyRingedSpace.comp_toHom`, whose
  /// type Mathlib ascribes).
  bool _isComposition(IrTerm t) {
    final (head, _) = appSpine(t);
    return head is IrConst &&
        gen.externOf(head.ref)?.leanName ==
            'CategoryTheory.CategoryStruct.comp';
  }

  /// Whether [t] is an extern applied whose declared result is a structure of
  /// arrows by its own name (`LocallyRingedSpace.Hom.toHom f :
  /// PresheafedSpace.Hom X Y`), not `X ⟶ Y`. For [_term]'s equations, with
  /// [_isComposition].
  bool _isStructureOfArrows(IrTerm t) {
    final (head, args) = appSpine(t);
    if (head is! IrConst || gen.externOf(head.ref) == null) return false;
    var result = gen.typeOf(head.ref);
    for (var i = 0; i < args.length; i++) {
      if (result is! IrPi) return false;
      result = result.body;
    }
    if (result == null) return false;
    final (type, _) = appSpine(result);
    if (type is! IrConst) return false;
    final name = gen.externOf(type.ref)?.leanName;
    return name != null && name.endsWith('.Hom') && name != 'Quiver.Hom';
  }

  /// Whether [t] mentions a quotient of a category (`CategoryTheory.Quotient`).
  /// For the definitions [_decl] writes.
  bool _mentionsQuotientCategory(IrTerm t) => referencedConstants(t)
      .any((ref) => gen.externOf(ref)?.leanName == 'CategoryTheory.Quotient');

  /// Whether [ref] is an extern of a constant of Mathlib's category theory
  /// (`CategoryTheory.Functor.obj`). For [_writesCategoryStructure] and the
  /// check of an extern's unfolding ([_decl]).
  bool _isOfCategoryTheory(ConstRef ref) =>
      gen.externOf(ref)?.leanName.startsWith('CategoryTheory.') ?? false;

  /// The terms written inside a proof (claim statements, calculation
  /// terms), which the generated Lean prints too, so their constants need
  /// imports and their universe variables declarations like any other.
  static Iterable<IrTerm> _proofTerms(IrProofSpec? p) sync* {
    switch (p) {
      case IrStructuredProof(:final steps, :final conclusion, :final goal):
        for (final s in steps) {
          switch (s) {
            case IrHave(:final statement, :final proof):
              yield statement;
              yield* _proofTerms(proof);
            case IrObtain(:final statement, :final proof):
              yield statement;
              yield* _proofTerms(proof);
            case IrIntro(:final entries):
              yield* entries.map((e) => e.binder.type);
            case IrUse(:final witness, goal: final after):
              yield witness;
              yield after;
            case IrSuppose(:final entry):
              yield entry.binder.type;
          }
        }
        if (goal != null) yield goal;
        yield* _proofTerms(conclusion);
      case IrCasesProof(:final disjunction, :final left, :final right):
        yield disjunction;
        yield* _proofTerms(left);
        yield* _proofTerms(right);
      case IrSplitProof(
        :final leftGoal,
        :final rightGoal,
        :final left,
        :final right,
      ):
        yield leftGoal;
        yield rightGoal;
        yield* _proofTerms(left);
        yield* _proofTerms(right);
      case IrInductionProof(
        :final zeroGoal,
        :final hypothesisType,
        :final succGoal,
        :final zero,
        :final succ,
      ):
        yield zeroGoal;
        yield hypothesisType;
        yield succGoal;
        yield* _proofTerms(zero);
        yield* _proofTerms(succ);
      case IrStrongInductionProof(:final hypothesisType, :final body):
        yield hypothesisType;
        yield* _proofTerms(body);
      case IrShapeCasesProof(:final cases):
        for (final c in cases) {
          yield* c.hypotheses;
          yield c.goal;
          yield* _proofTerms(c.proof);
        }
      case IrStructuralInductionProof(:final cases):
        for (final c in cases) {
          yield* c.fieldTypes;
          yield* c.hypothesisTypes;
          yield c.goal;
          yield* _proofTerms(c.proof);
        }
      case IrCalcProof(:final terms, :final proofs):
        yield* terms;
        for (final l in proofs) {
          yield* _proofTerms(l);
        }
      default:
        break;
    }
  }

  /// Whether the constant [ref] takes a type's topology: the prelude's
  /// `nhds` and `Continuous`, an extern's or a definition's
  /// `[TopologicalSpace(X)]`. Where a module uses one, at ℝ say, Lean
  /// searches the topology there, so [_imports] imports it. Read off its
  /// type, as a definition of another module may be the only one to name
  /// `nhds`.
  bool _takesTopology(ConstRef ref) {
    final type = gen.typeOf(ref) ?? Prelude.byRef(ref)?.type;
    return type != null &&
        referencedConstants(type).contains(_topologicalSpace);
  }

  /// The prelude's topology class. For [_takesTopology].
  static final ConstRef _topologicalSpace = Prelude.lookup('TopologicalSpace')!
      .ref;

  /// The Mathlib module that gives each number type its topology (since
  /// 0.131.0). The notion's own module declares none, so a limit in ℝ failed
  /// in Lean for want of a `TopologicalSpace ℝ`. The smallest module that
  /// has it, so the generated file stays quick to compile. For [_imports].
  static final Map<ConstRef, String> _topologyImports = {
    Prelude.nat.ref: 'Mathlib.Topology.Order',
    Prelude.int_.ref: 'Mathlib.Topology.Order',
    Prelude.rat.ref: 'Mathlib.Topology.Instances.Rat',
    Prelude.real.ref: 'Mathlib.Topology.MetricSpace.Pseudo.Defs',
    Prelude.complex.ref: 'Mathlib.Analysis.Complex.Basic',
  };

  /// The modules of the topologies on function types, subtypes and pairs
  /// (`ℝ × ℝ`, `ℕ → ℝ`), since 0.131.0. For [_imports].
  static const _topologyConstructionImports = [
    'Mathlib.Topology.Constructions',
    'Mathlib.Topology.Constructions.SumProd',
  ];

  /// The Mathlib modules of the instances a cast to [target] takes
  /// ([NumberCasts.instanceModules]), its entries' too (`ι → Matrix(n, n,
  /// R)`): none for a number type, or a type whose class or module gives
  /// them. For [_imports].
  Iterable<String> _castImports(IrTerm target) sync* {
    if (target case IrPi(:final body)) {
      yield* NumberCasts.instanceModules['']!;
      yield* _castImports(body);
      return;
    }
    final (head, args) = appSpine(target);
    if (head is! IrConst) return;
    final lean =
        gen.externOf(head.ref)?.leanName ?? Prelude.byRef(head.ref)?.leanName;
    final modules = NumberCasts.instanceModules[lean];
    if (modules == null) return;
    yield* modules;
    if (args.isNotEmpty) yield* _castImports(args.last);
  }

  /// Base imports, the Mathlib modules of every std constant and extern
  /// used (and of this module's own externs), the instances a cast takes
  /// ([_castImports]), the topologies of the types a limit or continuity may
  /// be at ([_topologyImports]), the configured extras, then the generated
  /// modules this one imports — sorted and de-duplicated, so the header is
  /// deterministic.
  List<String> _imports() {
    final mathlib = <String>{
      ...baseLeanImports,
      ...gen.extraImports,
      ...module.leanImports,
    };
    for (final d in module.decls) {
      if (d case IrExtern(:final leanModule?)) mathlib.add(leanModule);
    }
    final used = <ConstRef>{};
    for (final t in _allTerms()) {
      for (final ref in referencedConstants(t)) {
        used.add(ref);
        mathlib.addAll(Prelude.byRef(ref)?.leanImports ?? const []);
        if (gen.externOf(ref)?.leanModule case final m?) mathlib.add(m);
      }
      // The instances of a cast off the number tower (since 0.136.0), which
      // the target's own module need not reach.
      visitTerm(t, (x, _) {
        if (x is IrCoe) mathlib.addAll(_castImports(x.targetType));
      });
    }
    if (used.any(_takesTopology)) {
      mathlib.addAll(_topologyConstructionImports);
      for (final MapEntry(key: type, value: import)
          in _topologyImports.entries) {
        if (used.contains(type)) mathlib.add(import);
      }
    }
    return [
      ...(mathlib.toList()..sort()),
      for (final m in module.imports) LeanNames.leanModuleOf(m),
    ];
  }

  // ===================================================================
  // Declarations
  // ===================================================================

  void _region(
    void Function() write, {
    required SourceSpan? span,
    String? declaration,
  }) {
    final start = _nextLine;
    write();
    if (span != null) {
      _map.add(
        SourceMapEntry(
          leanStartLine: start,
          leanEndLine: _lines.length,
          span: span,
          kind: SourceMapKind.declaration,
          declaration: declaration,
        ),
      );
    }
  }

  /// [write]'s lines as one claim's (since 0.37.0): mapped to the claim's
  /// [span], inside its declaration [leanName]'s region. A tactic block in
  /// the claim's proof maps more finely still (the innermost entry wins).
  /// For [_emitPlan]'s `have` and `obtain` steps.
  void _claimRegion(
    SourceSpan? span,
    String leanName,
    String label,
    void Function() write,
  ) {
    final start = _nextLine;
    write();
    if (span == null) return;
    _map.add(
      SourceMapEntry(
        leanStartLine: start,
        leanEndLine: _lines.length,
        span: span,
        kind: SourceMapKind.claim,
        declaration: leanName,
        label: label,
      ),
    );
  }

  void _decl(IrDecl d, Map<String, IrObligation> obligations) {
    final name = LeanNames.component(d.ref.name);
    final full = LeanNames.declaration(d.ref);
    switch (d) {
      case IrDefinition(
        :final params,
        :final type,
        :final value,
        :final terminationBy,
        :final decreasingBy,
      ):
        gen.planner.recordDefinition(d.ref);
        _region(span: d.span, declaration: full, () {
          final scope = _Scope();
          final binders = _binders(params, scope);
          // As an extern's unfolding below (since 0.155.0): search finds the
          // category of a quotient of `Paths V`, a definition that is `V`, only
          // where it may unfold it (`Cat.FreeRefl.mk`, whose category Mathlib
          // leaves to be found from the functor's type).
          if (_termsOf(d).any(_mentionsQuotientCategory)) {
            _line('set_option backward.isDefEq.respectTransparency false in');
          }
          _line('def $name$binders : ${_term(type, scope)} :=');
          _line('  ${_term(value, scope)}');
          if (terminationBy != null) {
            _line('termination_by ${_term(terminationBy, scope)}');
          }
          if (decreasingBy != null) {
            _line('decreasing_by');
            for (final l in decreasingBy.text.split('\n')) {
              _line(l.isEmpty ? '' : '  $l');
            }
          }
        });
      case IrTheorem(:final context, :final statement):
        final o = obligations['thm:${d.ref.qualified}']!;
        if (gen.stubbedTheorems.contains(d.ref)) {
          // Verified before, unchanged since: its statement alone, which
          // the planner still indexes (later proofs cite it as before). A
          // mutual one (since 0.70.0) is stubbed with its whole group.
          _region(span: d.span, declaration: full, () {
            final scope = _Scope();
            final binders = _binders(context, scope);
            _line('-- verified by an earlier build (`verify --incremental`)');
            _line('axiom $name$binders :');
            _line('    ${_term(statement, scope)}');
          });
          gen.planner.recordTheorem(
            o.id,
            d.ref,
            statement: o.goal,
            context: o.context,
          );
          return;
        }
        _region(span: d.span, declaration: full, () {
          final scope = _Scope();
          final binders = _binders(context, scope);
          // A search inside a structured proof spends far more heartbeats
          // than the declaration's default budget under its own unlimited
          // `set_option` (it bounds itself, by depth and time). Heartbeats
          // count from the declaration's start, so the steps after it, and
          // the elaboration that ends the declaration, would then time out:
          // the declaration gets a larger budget too (since 0.26.0). Finite,
          // so a runaway alternative elsewhere in the proof still fails
          // this theorem, not the whole module at the driver's timeout.
          // A mutual theorem's is before its block's `mutual` ([write]).
          if (!d.mutual && _needsSearchBudget(d, obligations)) {
            _line('set_option maxHeartbeats $_searchDeclarationHeartbeats in');
          } else if (!d.mutual) {
            if (_statedHeartbeats(o.proof) case final heartbeats?) {
              _line('set_option maxHeartbeats $heartbeats in');
            }
          }
          _line('theorem $name$binders :');
          _line('    ${_term(statement, scope)} := by');
          _proof(o, scope, context);
        });
      case IrExtern(
        :final params,
        :final type,
        :final leanName,
        :final value,
        :final projection,
        :final levelParams,
      ):
        // No Lean declaration is created: references print the Lean name.
        // This `example` makes Lean check the extern's claim — that the
        // constant applied to the parameters has the declared type — so a
        // wrong signature is a Lean error (attributed to this extern, and
        // failing the module) instead of a silently wrong reading.
        _region(span: d.span, declaration: full, () {
          final scope = _Scope();
          final binders = _binders(params, scope);
          // Lean infers implicit and instance arguments, unless one is
          // fixed by nothing it sees (`hidden {α} {a : α} : α`'s `a`, since
          // 0.71.0): then every argument is written, `@hidden α a`. Only
          // then, so a hand-written extern whose implicit parameters are
          // not the constant's (fewer, or in another order) still checks.
          // Also where a later parameter hides an instance from Lean's search
          // (since 0.143.0, [_hidesInstance]).
          final explicitForm =
              _externHasUndeterminedImplicit(params, type) ||
              _hidesInstance(params) ||
              d.leanModule != null && _hasInstanceAtOwnDefinition(params);
          final args = [
            for (var i = 0; i < params.length; i++)
              if (explicitForm ||
                  params[i].kind != ContextKind.instance &&
                      params[i].binder.info == BinderInfo.explicit)
                // `@hn` of a hypothesis `∀ {p}, ∀ x : Fact p, …` (since
                // 0.143.0): Lean's own may have it as `∀ {p} [Fact p], …`,
                // the same type; bare, Lean would first introduce both and
                // compare what is left.
                ' ${_startsImplicit(params[i].binder.type) || _takesInstanceFirst(params[i].binder.type) ? '@' : ''}'
                    '${scope.nameAt(i)}',
          ].join();
          final applied =
              '${explicitForm ? '@' : ''}${LeanNames.dotted(leanName)}'
              '${levelParams.isEmpty ? _levelsOfSort(params, type) : _stated(levelParams.map(LevelParam.new))}'
              '$args';
          final typeText = _term(type, scope);
          _line('-- extern $name = $leanName');
          // Mathlib states many constants of algebraic geometry so (since
          // 0.154.0), as those of category theory are defined below: the
          // sections over `U` act on a module's only once both are unfolded
          // (`StructureSheaf.sectionsSubalgebraSubmodule`).
          // So it does the image an abelian category has by its coimage (since
          // 0.159.0), whose inverse is between objects equal once unfolded.
          if (leanName.startsWith('AlgebraicGeometry.') ||
              leanName.startsWith(
                'CategoryTheory.Abelian.OfCoimageImageComparisonIsIso.',
              )) {
            _line('set_option backward.isDefEq.respectTransparency false in');
          }
          _line('example$binders : $typeText :=');
          _line('  $applied');
          // Its unfolding (since 0.65.0), which ProofLang's checker used:
          // Lean confirms the constant is definitionally that term.
          // Parenthesized: `=` binds tighter than a connective at the
          // unfolding's top (`a ∧ ¬b ∨ b ∧ ¬a`).
          // A recursive one (since 0.88.0, a `match` mentioning the extern)
          // is no definitional equation at a variable (a structurally
          // recursive `def` unfolds only at a constructor): Lean checks
          // each arm, the match split at its patterns, by `rfl` — the
          // equations the checker reduces by.
          if (value != null) {
            final recursive = referencedConstants(value).contains(d.ref);
            final equation =
                '($applied : $typeText) = (${_term(value, scope)})';
            // Mathlib compiles many such definitions of category theory so
            // (since 0.148.0): the module structure of `(restrictScalars
            // f).obj M` is `M`'s own only once the functor is unfolded
            // (`ModuleCat.ExtendScalars.obj'`). It changes what elaboration
            // tries, not what the kernel accepts.
            if (referencedConstants(value).any(_isOfCategoryTheory)) {
              _line('set_option backward.isDefEq.respectTransparency false in');
            }
            if (_leavesProof(value)) {
              // A proof left out (`_`, since 0.148.0) is `rfl`'s to find, as
              // it compares the two sides. Lean fills no hole of a type it is
              // to prove, but does those of an ascription.
              _line('example$binders :=');
              _line('  (rfl : $equation)');
            } else {
              _line('example$binders :');
              _line('    $equation :=');
              _line(recursive ? '  by split <;> rfl' : '  rfl');
            }
          }
          // Its projection (since 0.85.0), which the checker reduced by.
          if (projection != null) {
            _projectionCheck(leanName, params, projection);
          }
        });
      case IrAxiom(:final context, :final statement):
        _region(span: d.span, declaration: full, () {
          final scope = _Scope();
          final binders = _binders(context, scope);
          _line('axiom $name$binders : ${_term(statement, scope)}');
        });
      case IrLaw(:final params, :final statement):
        _region(span: d.span, declaration: full, () {
          final scope = _Scope();
          final binders = _binders(params, scope);
          _line('def $name$binders : Prop :=');
          _line('  ${_term(statement, scope)}');
        });
      case IrCoercion(:final function, :final source, :final target):
        // ProofLang inserts the function itself; this instance lets
        // hand-written Lean (`by:` blocks, `↑x`) use the coercion too.
        _region(span: d.span, declaration: full, () {
          final scope = _Scope();
          _line(
            'instance $name : Coe ${_arg(source, scope)} '
            '${_arg(target, scope)} := ⟨${_name(function, scope)}⟩',
          );
        });
      case IrInductive(:final params, :final constructors, :final type):
        _region(span: d.span, declaration: full, () {
          final scope = _Scope();
          final binders = _binders(params, scope);
          final typeText = type == IrSort.type
              ? ''
              : ' : ${_term(type, scope)}';
          // The result type of every constructor: the type applied to its
          // parameters (Lean's constructor names live under the type).
          // Implicit and instance parameters are not written.
          final applied = [
            name,
            for (var i = 0; i < params.length; i++)
              if (params[i].kind != ContextKind.instance &&
                  params[i].binder.info == BinderInfo.explicit)
                scope.nameAt(i),
          ].join(' ');
          _line('inductive $name$binders$typeText where');
          for (final c in constructors) {
            // The parameters' scope, with what it knows of their types
            // (an implicit-typed `motive` applied in a field: `@motive …`).
            final inner = scope.copy();
            final fields = _binders(c.fields, inner);
            final result = c.result == null ? applied : _term(c.result!, inner);
            _line('  | ${LeanNames.component(c.name)}$fields : $result');
          }
        });
      case IrStructure():
        _region(span: d.span, declaration: full, () => _structure(d, name));
      case IrInstance():
        _instance(d, name, obligations);
    }
  }

  /// Whether the module declares or mentions an extern that is a constructor
  /// with an internal name (since 0.148.0, `GrpCat.Hom._mkInternal`), Mathlib's
  /// for those not to be used by hand. For [write].
  bool _mentionsInternalConstructor() {
    bool isInternal(String leanName) =>
        leanName.split('.').last.startsWith('_mk');
    return module.decls.any((d) => d is IrExtern && isInternal(d.leanName)) ||
        _anyTerm(
          (t) =>
              t is IrConst && isInternal(gen.externOf(t.ref)?.leanName ?? ''),
        );
  }

  /// Whether [ref] is Lean's constant that tells the cases of an inductive
  /// type apart, or one a `match` compiled to (since 0.150.0):
  /// `WalkingPair.casesOn`, `multispan.match_1`. For [_mentionsCaseAnalysis]
  /// and the arguments [_term] writes.
  bool _isCaseAnalysis(ConstRef ref) =>
      _caseAnalysisLeanName.hasMatch(gen.externOf(ref)?.leanName ?? '');

  /// The Lean names of [_isCaseAnalysis].
  static final _caseAnalysisLeanName = RegExp(r'\.(casesOn|match_\d+)$');

  /// Whether the module declares or mentions an extern that is a case
  /// analysis ([_isCaseAnalysis], since 0.150.0). For [write].
  bool _mentionsCaseAnalysis() =>
      module.decls.any((d) => d is IrExtern && _isCaseAnalysis(d.ref)) ||
      _anyTerm((t) => t is IrConst && _isCaseAnalysis(t.ref));

  /// Whether [unfolding], an extern's, leaves a proof to Lean (since
  /// 0.148.0): a hole where a constant takes an explicit argument
  /// (`FunctorMk(…, …, _, _)`). An instance left to Lean's search is a hole
  /// too, which Lean fills anywhere. For the extern case of [_decl].
  bool _leavesProof(IrTerm unfolding) {
    var found = false;
    visitTerm(unfolding, (t, _) {
      if (found || t is! IrApp) return;
      final (head, args) = appSpine(t);
      if (head is! IrConst) return;
      var type = gen.typeOf(head.ref);
      for (final a in args) {
        if (type is! IrPi) return;
        if (a is IrHole && type.binder.info == BinderInfo.explicit) {
          found = true;
          return;
        }
        type = type.body;
      }
    });
    return found;
  }

  /// Lean's check of a projection extern's claim (`projects field N of
  /// Ctor`, since 0.85.0), which ProofLang's checker reduced by: over the
  /// constructor's parameters (the structure's, then the fields), the
  /// projection at the structure's parameters applied to the constructor
  /// is the field, by `rfl`. Every argument is written (`@`), so neither
  /// side leaves Lean anything to infer. For the extern case of [_decl];
  /// [projectionLeanName] and [params] are the projection extern's.
  void _projectionCheck(
    String projectionLeanName,
    List<IrContextEntry> params,
    IrExternProjection projection,
  ) {
    final ctor = gen.externOf(projection.constructor);
    if (ctor == null) {
      throw UnsupportedConstructError(
        "a projection's constructor '${projection.constructor.qualified}' "
        'is no extern',
      );
    }
    final scope = _Scope();
    final binders = _binders(ctor.params, scope);
    final structureParams = projection.structureParams(params.length);
    final names = [
      for (var i = 0; i < ctor.params.length; i++) scope.nameAt(i),
    ];
    final built =
        '(@${LeanNames.dotted(ctor.leanName)}'
        '${_stated(ctor.levelParams.map(LevelParam.new))} '
        '${[for (var i = 0; i < names.length; i++)
          if (_takesInstanceFirst(ctor.params[i].binder.type)) '@${names[i]}' else names[i]].join(' ')})';
    final projected = [
      '@${LeanNames.dotted(projectionLeanName)}',
      ...names.take(structureParams),
      built,
    ].join(' ');
    // A field that takes an implicit argument first (since 0.144.0,
    // `Functor.map`) is written whole, `@map`: bare, Lean would fill it.
    final field = structureParams + projection.field;
    final whole = switch (ctor.params[field].binder.type) {
      IrPi(:final binder) || IrQuant(kind: IrQuantKind.forall, :final binder) =>
        binder.info != BinderInfo.explicit,
      _ => false,
    };
    _line('example$binders :');
    _line('    $projected = ${whole ? '@' : ''}${names[field]} :=');
    _line('  rfl');
  }

  String _binders(List<IrContextEntry> entries, _Scope scope) {
    final parts = <String>[];
    for (final e in entries) {
      final type = _term(e.binder.type, scope);
      final n = scope.push(e.binder.name);
      scope.noteType(n, e.binder.type);
      parts.add(switch (e) {
        // As Mathlib writes one (since 0.134.0): Lean rejects `[t : ι →
        // TopologicalSpace α]`. No argument of it is explicit in either
        // form, so the uses read the same.
        IrContextEntry(kind: ContextKind.instance)
            when _isUnsearchableFamily(e.binder.type) =>
          '{$n : $type}',
        IrContextEntry(kind: ContextKind.instance) => '[$n : $type]',
        IrContextEntry(binder: IrBinder(info: BinderInfo.implicit)) =>
          '{$n : $type}',
        _ => '($n : $type)',
      });
    }
    return parts.isEmpty ? '' : ' ${parts.join(' ')}';
  }

  /// The universe arguments (`.{u, v}`) an extern's signature check gives
  /// its constant, or nothing when Lean infers them (since 0.134.0): where
  /// the constant is a type in a `max` with the successor of a universe its
  /// parameters do not mention (`HasEquiv(α: Sort(u)) → Sort(max(u, v +
  /// 1))`), Lean cannot solve `max u (v + 1) =?= max u (?v + 1)`; it does
  /// solve `max s r =?= max s ?r` (`ULift`). In the order they are first
  /// mentioned, which is most often the order Lean declares them in; were
  /// it another, the check would fail, as without them. For [_decl]'s
  /// externs.
  static String _levelsOfSort(List<IrContextEntry> params, IrTerm type) {
    if (type is! IrSort) return '';
    final names = <String>{};
    var stuck = false;
    void level(IrLevel l, {bool inMax = false, bool succOfMax = false}) {
      switch (l) {
        case LevelNat():
          break;
        case LevelSucc(:final of):
          level(of, inMax: inMax, succOfMax: inMax);
        case LevelMax(:final a, :final b):
          level(a, inMax: true);
          level(b, inMax: true);
        case LevelParam(:final name):
          // New here, so no parameter mentions it.
          if (names.add(name) && succOfMax) stuck = true;
      }
    }

    for (final p in params) {
      visitTerm(p.binder.type, (t, _) {
        if (t is IrSort) level(t.level);
        // One a parameter's constant states, Lean takes from the argument
        // (since 0.143.0): `Prefunctor`'s `v₁`, from `[Quiver.{v₁, u₁} V]`.
        // Lean declares it as `Prefunctor.{v₁, v₂, u₁, u₂}`, not in the order
        // of mention, so the check failed.
        if (t is IrConst) {
          for (final l in t.levels) {
            names.addAll(l.parameters);
          }
        }
      });
    }
    // Only the result's own: a parameter's are Lean's to infer from it.
    stuck = false;
    level(type.level);
    return stuck ? '.{${names.join(', ')}}' : '';
  }

  /// Whether [type] is a family of instances with an argument that nothing
  /// after it mentions (`ι → TopologicalSpace(α)`, not `(i: ι) →
  /// TopologicalSpace(X(i))`): search could not tell which to take, so Lean
  /// allows no `[…]` binder of it. An instance argument is searched for in
  /// turn. So is an instance under a hypothesis (`a = 0 → Nonempty(ι)`,
  /// since 0.145.0), an implication between propositions. For [_binders].
  static bool _isUnsearchableFamily(IrTerm type) {
    var t = type;
    while (true) {
      if (t is IrBinary && t.op == IrBinaryOp.implies) return true;
      if (t is! IrPi) return false;
      if (t.binder.info != BinderInfo.instance && !hasLooseBVar(t.body, 0)) {
        return true;
      }
      t = t.body;
    }
  }

  void _structure(IrStructure s, String name) {
    final scope = _Scope();
    final binders = _binders(s.params, scope);
    var inherited = 0;
    final parents = <String>[];
    for (final p in s.parents) {
      parents.add(_term(p, scope));
      final (head, _) = appSpine(p);
      if (head is IrConst) {
        inherited += gen.structureOf(head.ref)?.fields.length ?? 0;
      }
    }
    final ext = parents.isEmpty ? '' : ' extends ${parents.join(', ')}';
    final own = s.fields.sublist(inherited);
    final keyword = s.isClass ? 'class' : 'structure';
    _line('$keyword $name$binders$ext${own.isEmpty ? '' : ' where'}');
    for (var i = 0; i < s.fields.length; i++) {
      final f = s.fields[i];
      if (i >= inherited) {
        _line('  ${LeanNames.component(f.name)} : ${_term(f.type, scope)}');
      }
      scope.pushExact(f.name);
    }
  }

  void _instance(
    IrInstance inst,
    String name,
    Map<String, IrObligation> obligations,
  ) {
    final structure = () {
      final (head, _) = appSpine(inst.target);
      return head is IrConst ? gen.structureOf(head.ref) : null;
    }();
    if (structure == null) {
      throw UnsupportedConstructError('instance of a non-structure');
    }
    // Each law is its own theorem, so the kernel audit can verify laws one
    // by one; the instance then refers to them.
    final lawNames = <String, String>{};
    for (final f in structure.fields.where((f) => f.kind == FieldKind.law)) {
      final o = obligations['law:${inst.ref.qualified}:${f.name}']!;
      final full = LeanNames.instanceLaw(inst.ref, f.name);
      final short = '$name.${LeanNames.component(f.name)}';
      lawNames[f.name] = short;
      _line();
      _region(span: o.span, declaration: full, () {
        final scope = _Scope();
        _line('theorem $short :');
        _line('    ${_term(o.goal, scope)} := by');
        _proof(o, scope, const []);
      });
    }
    _line();
    _region(span: inst.span, declaration: LeanNames.declaration(inst.ref), () {
      // An instance of a class is a Lean `instance`, so instance search
      // finds it; of a plain structure, an ordinary value.
      final keyword = structure.isClass ? 'instance' : 'def';
      _line('$keyword $name : ${_term(inst.target, _Scope())} where');
      final values = {for (final (n, v) in inst.fieldValues) n: v};
      for (final f in structure.fields) {
        final field = LeanNames.component(f.name);
        if (f.kind == FieldKind.law) {
          _line('  $field := ${lawNames[f.name]}');
        } else {
          _line('  $field := ${_term(values[f.name]!, _Scope())}');
        }
      }
    });
  }

  /// The proof of [o], after a `:= by` line. [context] are the obligation's
  /// binders, already pushed onto [scope].
  void _proof(IrObligation o, _Scope scope, List<IrContextEntry> context) {
    final plan = gen.planner.plan(o);
    final leanName = switch (o.origin) {
      TheoremOrigin(:final theorem) => LeanNames.declaration(theorem),
      InstanceLawOrigin(:final instance, :final law) => LeanNames.instanceLaw(
        instance,
        law,
      ),
    };
    _audits.add(AuditTarget(leanName, o, plan));
    if (o.origin case TheoremOrigin(:final theorem)) {
      // Recorded after planning, so a theorem is never its own lemma. An
      // indexed lemma that is itself unproved shows up as `sorryAx` in the
      // audit of every theorem using it, so it cannot fake a verification.
      gen.planner.recordTheorem(
        o.id,
        theorem,
        statement: o.goal,
        context: o.context,
      );
    }
    // A lone `by:` block keeps its historical 4-space indentation; every
    // other top-level plan starts at 2.
    _emitPlan(plan, scope, context, plan is TacticPlan ? 4 : 2, leanName);
  }

  /// Writes the tactic lines of [plan] at [indent] spaces. [context] are
  /// the binders the plan's goal is under, the last ones on [scope].
  /// [inSteps]: the plan is a step of a structured proof (or under one),
  /// where the automatic portfolio tries hypotheses early (see the
  /// [PortfolioPlan] case).
  void _emitPlan(
    ProofPlan plan,
    _Scope scope,
    List<IrContextEntry> context,
    int indent,
    String leanName, {
    bool inSteps = false,
  }) {
    final pad = ' ' * indent;
    switch (plan) {
      case SorryPlan():
        _line('${pad}sorry');
      case ReferencePlan(:final theorem):
        // Only explicit parameters: Lean infers implicit and instance ones.
        final args = [
          for (var i = 0; i < context.length; i++)
            if (context[i].kind != ContextKind.instance &&
                context[i].binder.info == BinderInfo.explicit)
              scope.nameAt(scope.length - context.length + i),
        ];
        _line(
          '${pad}exact ${LeanNames.declaration(theorem)}'
          '${args.map((a) => ' $a').join()}',
        );
      case PortfolioPlan(
        :final alternatives,
        :final absoluteValues,
        :final goal,
      ):
        _line('${pad}first');
        // A hypothesis applied, its premises closed by the arithmetic
        // tactics (since 0.25.0): what a `∀`/`→` fact in context gives an
        // `obtain` or a `have` (`hu (ε / 2) (by linarith)`). One alternative
        // per hypothesis, as `apply_assumption` commits to the first that
        // applies; `apply_assumption only [h]` rather than `apply h`, which
        // does not unfold a defined `h : ConvergesTo(u, a)` to its `∀`.
        // In a structured proof ([inSteps]) they come right after
        // `assumption`: they fail fast when the conclusion does not unify,
        // while `simp_all`, `nlinarith` and `aesop` can spend the
        // declaration's whole heartbeat budget over its many steps.
        // Elsewhere they come last, after the portfolio as it was: a
        // heartbeat timeout is not caught by `first`, so an alternative put
        // before the one that closed a goal could fail a theorem that
        // passed.
        final applied = [
          for (final h in _applicableHypotheses(scope, context))
            'apply_assumption only [$h] <;> '
                'first | assumption | linarith | omega | positivity | norm_num',
          // `linarith` with what `|·|` hides (since 0.27.0), as the native
          // one knows it: each `|t|` nonnegative and bounding `±t`, and a
          // goal `|t| < e` (or `≤`) split by `abs_lt` (`abs_le`) first.
          ?_absoluteValueAlternative(scope, context, absoluteValues),
          // The functions rewritten by their defining equations, then a
          // ring identity (since 0.29.0): `<;>`, as `simp only` may close
          // the goal itself.
          if (_definingEquations(scope, context) case final eqs
              when eqs.isNotEmpty)
            'simp only [${eqs.join(', ')}] <;> ring',
        ];
        final early = inSteps && alternatives.contains('assumption');
        for (final a in alternatives) {
          // Held back to the very end, below.
          if (a == 'decide') continue;
          _line('$pad  | (intros; $a; done)');
          if (early && a == 'assumption') {
            for (final h in applied) {
              _line('$pad  | (intros; $h; done)');
            }
          }
        }
        if (!early) {
          for (final h in applied) {
            _line('$pad  | (intros; $h; done)');
          }
        }
        // Since 0.27.0, after everything else: `(|m| + 1) * (ε / (|m| +
        // 1)) = ε`, a division by a term known nonzero, which `ring` does
        // not normalise. A `simp` with a discharger can run out of
        // heartbeats, which `first` does not catch, so it must not come
        // before an alternative that closes a goal.
        //
        // The supremum's and infimum's facts (since 0.38.0), `√t`'s (since
        // 0.41.0) and `xⁿ ≥ 0` (since 0.42.0), as `(try have := …)` steps:
        // what the native `linarith` knows of the atoms, for the
        // alternatives below that end in one.
        final facts = [
          ..._supremumFacts(scope, context, goal),
          ..._sqrtFacts(scope, context, goal),
          ..._powFacts(scope, context, goal),
        ];
        final factSteps = [for (final f in facts) '(try have := $f); '].join();
        // So first, a hypothesis with a quotient (since 0.43.0): multiplied
        // out by its denominator of known sign, then `linarith` (`x < e · d`
        // from `x / d < e`, `d > 0`) with the facts. A bounded rewrite and
        // one `linarith` per such hypothesis, at most
        // [_maxQuotientHypotheses].
        for (final h in _quotientHypotheses(scope, context)) {
          final rewrites = [
            for (final lemma in _quotientRewrites)
              'rw [$lemma (by linarith)] at $h',
          ].join(' | ');
          _line(
            '$pad  | (intros; (try simp only [gt_iff_lt, ge_iff_le] at $h); '
            '(first | $rewrites); ${factSteps}linarith; done)',
          );
        }
        // A sum over `range` (since 0.46.0): its last term split off and
        // an empty one 0, then a ring identity or linear arithmetic, as the
        // native prover substitutes `∑ k ∈ range (m + 1), f k = ∑ k ∈ range
        // m, f k + f m`. Before `field_simp`, as cheap.
        if (goal != null && _mentionsBigSum(goal)) {
          // (`done` first: the `simp only` may close the goal itself, as
          // `a + b = a + b` once split. `ring1`, not `ring`: Mathlib's
          // `ring` falls back to `ring_nf`, which succeeds without closing
          // the goal, and `first` would then never reach `linarith`.)
          _line(
            '$pad  | (intros; simp only [Finset.sum_range_succ, '
            'Finset.sum_range_zero] at *; (first | done | ring1 | linarith); '
            'done)',
          );
        }
        _line('$pad  | (intros; field_simp; done)');
        // The facts all before one `linarith`, as the native one has them
        // together. Late: each candidate is elaborated through the
        // definitions, and a heartbeat timeout escapes `first`.
        if (facts.isNotEmpty) {
          final s = [
            for (final f in facts) '(try have := $f)',
            '(first | refine abs_lt.mpr ⟨?_, ?_⟩ | refine abs_le.mpr ⟨?_, ?_⟩ '
                '| skip) <;> linarith',
          ].join('; ');
          _line('$pad  | (intros; $s; done)');
        }
        // The variables replaced by their equations, then a ring identity
        // (since 0.30.0). Last, never early: `subst_vars` terminates, but
        // `ring` on what it leaves may be slow, and a heartbeat timeout
        // escapes `first`; here it can only fail goals that every other
        // alternative failed already.
        if (_hasSubstitutableVariable(context)) {
          _line('$pad  | (intros; subst_vars; ring; done)');
        }
        // A goal with a quotient (since 0.42.0): cleared, then linear
        // arithmetic with the hypotheses (`g = (1 - rⁿ) / (1 - r)` from
        // `(1 - r) · g = 1 - rⁿ`); or an inequality multiplied out by its
        // positive denominator (`rⁿ / (1 - r) < ε` from `rⁿ < ε · (1 - r)`),
        // `>` and `≥` turned first. What the native prover does by its
        // field identities and the atoms' `d · (x / d) = x`. After the
        // others: two `field_simp` and four `linarith` runs.
        if (goal != null && _mentionsDivision(goal)) {
          _line('$pad  | (intros; field_simp; linarith; done)');
          for (final lemma in _quotientRewrites) {
            _line(
              '$pad  | (intros; (try simp only [gt_iff_lt, ge_iff_le]); '
              'rw [$lemma (by linarith)]; linarith; done)',
            );
          }
          // Each quotient in turn, a product's sign by `nlinarith` (since
          // 0.43.0): `x / a / b < e` for `a < 0 < b`, `x / (a · b) < e` for
          // `a · b < 0`. What the native prover clears at once, with the
          // denominators' signs multiplied. One rewrite, then up to two
          // more: not `repeat`, which in Lean 4.36 stopped after the first
          // (`x / a / b < e` left at `x / a < e · b`). The facts before the
          // `linarith`, as natively (`x / d < 1` from `x + rⁿ < d`, `0 ≤ r`).
          final rewrite =
              '(first | ${[for (final lemma in _quotientRewrites) 'rw [$lemma (by nlinarith)]'].join(' | ')})';
          _line(
            '$pad  | (intros; (try simp only [gt_iff_lt, ge_iff_le]); '
            '$rewrite; (try $rewrite); (try $rewrite); ${factSteps}linarith; '
            'done)',
          );
        }
        // A goal without variables by evaluation (since 0.33.0), after
        // every other alternative, `field_simp` and `subst_vars` included:
        // evaluating a large number can run out of heartbeats, which
        // `first` does not catch.
        if (alternatives.contains('decide')) {
          _line('$pad  | (intros; decide; done)');
        }
      case TacticPlan(:final text, :final span):
        final start = _nextLine;
        for (final l in text.split('\n')) {
          _line(l.isEmpty ? '' : '$pad$l');
        }
        if (span != null) {
          _map.add(
            SourceMapEntry(
              leanStartLine: start,
              leanEndLine: _lines.length,
              span: span,
              kind: SourceMapKind.tactic,
              declaration: leanName,
              leanIndent: indent,
            ),
          );
        }
      case InductionPlan(
        :final variable,
        :final intro,
        :final alternatives,
        :final unfold,
      ):
        // A parameter is already in scope under its (possibly renamed) Lean
        // name; a leading-∀ variable is introduced by name first, since
        // `intros` would make it inaccessible.
        String target = variable;
        if (intro.isEmpty) {
          for (var i = 0; i < context.length; i++) {
            if (context[i].binder.name == variable) {
              target = scope.nameAt(scope.length - context.length + i);
            }
          }
        } else {
          _line('${pad}intro ${intro.map(LeanNames.component).join(' ')}');
          target = LeanNames.component(variable);
        }
        _line('${pad}induction $target <;> first');
        if (unfold.isNotEmpty) {
          // The definitions' equations first, then the arithmetic closers
          // that typically finish an inductive step.
          final defs = unfold.map(LeanNames.declaration).join(', ');
          for (final closer in const ['', 'ring', 'omega', 'nlinarith']) {
            final then = closer.isEmpty ? '' : '; $closer';
            _line('$pad  | (intros; simp_all [$defs]$then; done)');
          }
        }
        for (final a in alternatives) {
          _line('$pad  | (intros; $a; done)');
        }
      case SearchPlan(
        :final depth,
        :final timeout,
        :final lemmas,
        :final obligationId,
      ):
        // The search runs many tactics: its own per-step heartbeat budget
        // and wall-clock limit replace the declaration's global budget. The
        // key (the obligation id) comes back in the found-message, so the
        // build can store the script.
        final names = _lemmaNames(lemmas);
        final search =
            'prooflang_search $depth ${timeout.inMilliseconds}'
            '${names.isEmpty ? '' : ' [${names.join(', ')}]'}'
            '${obligationId.isEmpty ? '' : ' "$obligationId"'}';
        final known = gen.knownSearchScripts[obligationId];
        if (known == null) {
          _line('${pad}set_option maxHeartbeats 0 in $search');
        } else {
          // Replay the stored script; if the statement's proof state has
          // changed under it (a lemma renamed, Mathlib bumped), search
          // again. `done` makes a replay that leaves goals fail over. The
          // heartbeat limit is lifted for the whole `first`: the search
          // found the script with an unlimited budget, and a heartbeat
          // exception in the replay is not caught by `first`, so it would
          // never reach the search.
          _line('${pad}set_option maxHeartbeats 0 in first');
          _line('$pad  | ($known; done)');
          _line('$pad  | ($search)');
        }
      // `obtain h | h : P ∨ Q := by …`, then each case as a bullet (since
      // 0.26.0).
      case CasesPlan(
        :final name,
        :final disjunction,
        :final disjunctionPlan,
        :final left,
        :final right,
        context: final cases,
      ):
        final inner = scope.child(name);
        final h = inner.last;
        _line('${pad}obtain $h | $h : ${_term(disjunction, scope)} := by');
        _emitPlan(
          disjunctionPlan,
          scope,
          cases,
          indent + 2,
          leanName,
          inSteps: true,
        );
        final caseContext = [
          ...cases,
          IrContextEntry(
            IrBinder(name, disjunction.left),
            ContextKind.hypothesis,
          ),
        ];
        _line('$pad·');
        _emitPlan(
          left,
          inner,
          caseContext,
          indent + 2,
          leanName,
          inSteps: true,
        );
        _line('$pad·');
        _emitPlan(
          right,
          inner,
          [
            ...cases,
            IrContextEntry(
              IrBinder(name, disjunction.right),
              ContextKind.hypothesis,
            ),
          ],
          indent + 2,
          leanName,
          inSteps: true,
        );
      // `refine ⟨?_, ?_⟩` for `∧`, `constructor` for `↔`, then each part
      // as a bullet (since 0.26.0).
      case SplitPlan(
        :final iff,
        :final left,
        :final right,
        context: final parts,
      ):
        _line(iff ? '${pad}constructor' : '${pad}refine ⟨?_, ?_⟩');
        for (final part in [left, right]) {
          _line('$pad·');
          _emitPlan(part, scope, parts, indent + 2, leanName, inSteps: true);
        }
      // `induction t with | leaf => … | node l r ihl ihr => …` (since
      // 0.34.0): each case's fields, then its hypotheses, under the scope's
      // names. `t` stays in the ProofLang context of each case, unused.
      // A mutual induction (since 0.53.0): `match t with`, each arm stating
      // its hypotheses as calls of the sibling theorems on the fields, which
      // Lean's structural recursion over the `mutual … end` block checks.
      // The theorem's context is `t`, after the group's shared variables
      // (since 0.68.0: `α`), which each call passes on unchanged
      // (`counts_copies α ks`). A sibling taking any of them, or its own
      // variable, implicitly (`{α : Type}`, an auto-bound `α`) is called
      // with every argument explicit, `@counts_copies α ks`.
      case MutualInductionPlan(
        :final proof,
        :final unfold,
        :final alternatives,
      ):
        final t = scope.nameAt(scope.length - 1);
        final shared = [
          for (var i = 0; i < context.length - 1; i++)
            scope.nameAt(scope.length - context.length + i),
        ];
        // The head of a call of [sibling]: `@` before its name when one of
        // its binders is not explicit.
        String callOf(ConstRef sibling) {
          final member = proof.members.firstWhere((m) => m.theorem == sibling);
          final implicit = [
            ...member.shared,
            ...member.context,
          ].any((e) => e.binder.info != BinderInfo.explicit);
          return '${implicit ? '@' : ''}${LeanNames.declaration(sibling)}';
        }
        final defs = unfold.map(LeanNames.declaration).join(', ');
        _line('${pad}match $t with');
        for (final c in proof.cases) {
          var inner = scope;
          final names = <String>[];
          for (final n in c.fieldNames) {
            inner = inner.child(n);
            names.add(inner.last);
          }
          final constructor = LeanNames.component(
            c.constructor.name.split('.').last,
          );
          _line('$pad| .${[constructor, ...names].join(' ')} =>');
          for (var h = 0; h < c.hypothesisFields.length; h++) {
            final ih = IrMutualCase.hypothesisName(h);
            inner = inner.child(ih);
            _line(
              '$pad    have ${inner.last} := '
              '${[callOf(c.hypothesisTheorems[h]), ...shared, names[c.hypothesisFields[h]]].join(' ')}',
            );
          }
          _line('$pad    first');
          if (defs.isNotEmpty) {
            for (final closer in const ['', 'ring', 'omega', 'nlinarith']) {
              final then = closer.isEmpty ? '' : '; $closer';
              _line('$pad      | (simp_all [$defs]$then; done)');
            }
          }
          for (final a in alternatives) {
            _line('$pad      | ($a; done)');
          }
        }
      case StructuralInductionPlan(
        :final variable,
        :final shapes,
        :final cases,
        context: final outer,
      ):
        final t = scope.nameAt(scope.length - outer.length + variable);
        _line('${pad}induction $t with');
        for (var i = 0; i < cases.length; i++) {
          final shape = shapes[i];
          var inner = scope;
          final names = <String>[];
          for (final n in [...shape.fieldNames, ...shape.hypothesisNames]) {
            inner = inner.child(n);
            names.add(inner.last);
          }
          final constructor = LeanNames.component(
            shape.constructor.name.split('.').last,
          );
          _line('$pad| ${[constructor, ...names].join(' ')} =>');
          _emitPlan(
            cases[i],
            inner,
            shape.contextAfter(outer),
            indent + 4,
            leanName,
            inSteps: true,
          );
        }
      // `cases n:` (since 0.33.0): the generalized hypotheses reverted,
      // `match n with | 0 => … | k + c => …` (whose cases state the goal at
      // `0`, …, `k + c` as ProofLang does), and each case's hypotheses
      // introduced again under the scope's names.
      case ShapeCasesPlan(
        :final variable,
        :final generalized,
        :final predecessor,
        :final cases,
        context: final outer,
      ):
        final base = scope.length - outer.length;
        final n = scope.nameAt(base + variable);
        final reverted = [for (final g in generalized) scope.nameAt(base + g)];
        if (reverted.isNotEmpty) _line('${pad}revert ${reverted.join(' ')}');
        _line('${pad}match $n with');
        for (var i = 0; i < cases.length; i++) {
          var inner = scope;
          final last = i == plan.offset;
          if (last) inner = inner.child(predecessor);
          final k = last ? inner.last : null;
          final again = <String>[];
          for (final g in generalized) {
            inner = inner.child(outer[g].binder.name);
            again.add(inner.last);
          }
          _line('$pad| ${last ? '$k + ${plan.offset}' : '$i'} =>');
          if (again.isNotEmpty) _line('$pad    intro ${again.join(' ')}');
          _emitPlan(
            cases[i],
            inner,
            plan.caseContext(i),
            indent + 4,
            leanName,
            inSteps: true,
          );
        }
      // `induction n using Nat.strongRecOn with | ind n ih => …` (since
      // 0.32.0): Lean's case names `n` again, as ProofLang keeps it, so
      // the scope's name for it is the case's.
      case StrongInductionPlan(
        :final variable,
        :final hypothesis,
        :final body,
        context: final outer,
      ):
        final n = scope.nameAt(scope.length - outer.length + variable);
        final inner = scope.child(hypothesis);
        _line('${pad}induction $n using Nat.strongRecOn with');
        _line('$pad| ind $n ${inner.last} =>');
        _emitPlan(
          body,
          inner,
          plan.bodyContext,
          indent + 4,
          leanName,
          inSteps: true,
        );
      // `induction n with | zero => … | succ k ih => …` (since 0.31.0). `n`
      // stays in the ProofLang context of each case, unused (its goals
      // have `0` and `k + 1` in its place), so the scope keeps its name:
      // the entries stay aligned with their Lean names.
      case InductionCasesPlan(
        :final variable,
        :final predecessor,
        :final hypothesis,
        :final zero,
        :final succ,
        context: final outer,
      ):
        final n = scope.nameAt(scope.length - outer.length + variable);
        final inner = scope.child(predecessor).child(hypothesis);
        final k = inner.nameAt(inner.length - 2), ih = inner.last;
        _line('${pad}induction $n with');
        _line('$pad| zero =>');
        _emitPlan(zero, scope, outer, indent + 4, leanName, inSteps: true);
        _line('$pad| succ $k $ih =>');
        // `↑(k + 1)` as `↑k + 1`, as ProofLang states the case: exactly
        // those casts, at any type (`push_cast` would also move casts the
        // case does not, `↑(2 * (k + 1))`, leaving Lean's goal unlike
        // ProofLang's).
        if (plan.castsPushed) _line('$pad    simp only [Nat.cast_succ]');
        _emitPlan(
          succ,
          inner,
          plan.succContext,
          indent + 4,
          leanName,
          inSteps: true,
        );
      case LemmaPlan(:final tactic, :final lemmas, :final alternatives):
        final names = _lemmaNames(lemmas);
        _line('${pad}intros');
        _line('$pad${tactic.lean} [${names.join(', ')}]');
        // Whatever the rewriting leaves (possibly nothing) is closed by the
        // portfolio; `all_goals` is a no-op when no goal remains.
        _line('${pad}all_goals first');
        for (final a in alternatives) {
          _line('$pad  | (intros; $a; done)');
        }
      case CalcPlan(:final terms, :final ops, :final links):
        // Lean's `calc`: the first link written out, the rest as `_ op t`,
        // each `:= by` its own plan.
        _line('${pad}calc');
        for (var i = 0; i < ops.length; i++) {
          final step = i == 0
              ? _term(IrBinary(ops[0], terms[0], terms[1]), scope)
              : '_ ${_leanOp(ops[i])} ${_operand(terms[i + 1], scope)}';
          _line('$pad    $step := by');
          _emitPlan(
            links[i],
            scope,
            plan.context,
            indent + 6,
            leanName,
            inSteps: inSteps,
          );
        }
      case StepsPlan(
        :final steps,
        :final conclusion,
        :final conclusionUnderSteps,
        :final conclusionContext,
      ):
        // One Lean tactic per step, each name joining the scope for the
        // steps after it, then the closing step in the same block:
        // - `have name : P := by …`;
        // - `intro x h`;
        // - `obtain ⟨x, h⟩ : ∃ x : T, P := by …`;
        // - `refine ⟨w, ?_⟩`.
        var inner = scope;
        for (final s in steps) {
          switch (s) {
            case HavePlan h:
              final statement = _term(h.statement, inner);
              // The claim's own proof sees the earlier steps, not itself.
              final before = inner;
              // Its type known (since 0.79.0): `h: ∀ {x}: …` applied in a
              // later step is `@h x …`.
              inner = inner.child(h.name, type: h.statement);
              final name = inner.last;
              _claimRegion(h.span, leanName, 'claim ${h.name}', () {
                _line('${pad}have $name : $statement := by');
                _emitPlan(
                  h.plan,
                  before,
                  h.context,
                  indent + 2,
                  leanName,
                  inSteps: true,
                );
              });
            case IntroPlan(:final entries):
              final names = <String>[];
              for (final e in entries) {
                inner = inner.child(e.binder.name, type: e.binder.type);
                names.add(inner.last);
              }
              _line('${pad}intro ${names.join(' ')}');
            case ObtainPlan o:
              final statement = _term(o.statement, inner);
              final before = inner;
              inner = inner.child(o.witness);
              final names = [inner.last];
              // `⟨x, h₁, h₂⟩`: Lean's anonymous constructor pattern takes
              // the right-nested `∧` apart, as the parts are (0.28.0).
              for (final h in o.hypotheses) {
                inner = inner.child(h);
                names.add(inner.last);
              }
              _claimRegion(o.span, leanName, 'obtain ${o.witness}', () {
                _line('${pad}obtain ⟨${names.join(', ')}⟩ : $statement := by');
                _emitPlan(
                  o.plan,
                  before,
                  o.context,
                  indent + 2,
                  leanName,
                  inSteps: true,
                );
              });
            case UsePlan(:final witness):
              _line('${pad}refine ⟨${_term(witness, inner)}, ?_⟩');
            case SupposePlan(:final entry):
              inner = inner.child(entry.binder.name, type: entry.binder.type);
              // `h : ¬G` exactly, as ProofLang and the native proof state it:
              // Batteries' `by_contra h` gives `h : q` on a goal `¬q`.
              _line(
                '${pad}refine Classical.byContradiction '
                '(fun ${inner.last} => ?_)',
              );
          }
        }
        // A closing calculation's terms mention the steps' scope, and a
        // goal the steps changed is under it.
        if (conclusionUnderSteps) {
          final closingContext = conclusion is CalcPlan
              ? conclusion.context
              : conclusionContext;
          _emitPlan(
            conclusion,
            inner,
            closingContext,
            indent,
            leanName,
            inSteps: true,
          );
        } else {
          _emitPlan(
            conclusion,
            scope,
            context,
            indent,
            leanName,
            inSteps: true,
          );
        }
    }
  }

  /// The portfolio alternative for the `|t|` of [absoluteValues] (under
  /// [context], named by [scope]), or null when there are none or the scope
  /// does not name the context. For [_emitPlan]'s automatic portfolio.
  String? _absoluteValueAlternative(
    _Scope scope,
    List<IrContextEntry> context,
    List<IrTerm> absoluteValues,
  ) {
    if (absoluteValues.isEmpty || scope.length != context.length) return null;
    final facts = [
      for (final t in absoluteValues) ...[
        for (final lemma in const ['abs_nonneg', 'le_abs_self', 'neg_abs_le'])
          '$lemma (${_term(t, scope)})',
        // `|p · q| = |p| · |q|` and `|p + q| ≤ |p| + |q|`, as the native
        // `linarith` knows them (since 0.35.0).
        if (t case IrBinary(
          op: final op && (IrBinaryOp.mul || IrBinaryOp.add),
          :final left,
          :final right,
        ))
          '${op == IrBinaryOp.mul ? 'abs_mul' : 'abs_add_le'} '
              '(${_term(left, scope)}) (${_term(right, scope)})',
      ],
    ];
    // A bound on `|t|` splits first. `refine … .mpr`, not `rw`: it unifies
    // through `>` (ProofLang writes `ε > |t|` as `GT.gt`), which `rw [abs_lt]`
    // does not match.
    return '(first | refine abs_lt.mpr ⟨?_, ?_⟩ | refine abs_le.mpr ⟨?_, ?_⟩ '
        '| skip) <;> linarith [${facts.join(', ')}]';
  }

  /// The supremum's facts for the portfolio (since 0.38.0; the infimum's
  /// since 0.41.0), each a term the alternative tries on its own (`try
  /// have`, as a candidate may not typecheck) before `linarith`: for each
  /// `Sup(T)` ([goal] or a hypothesis mentions it; `Sup` an extern of
  /// `sSup`), what the hypotheses about `T` give:
  /// - `le_csSup hb hx : x ≤ sSup T`, for each `hx : x ∈ T` and each other
  ///   hypothesis `hb` mentioning `T` (one that is `BddAbove T`, through
  ///   its definitions: `BoundedAbove(T)`);
  /// - `csSup_le hne hub : sSup T ≤ b`, for each two others (`hne`
  ///   nonemptiness, `hub` a bound);
  /// - for `Inf(T)` (`sInf`), `csInf_le` and `le_csInf` alike.
  ///
  /// The native `linarith` adds the same facts. At most
  /// [_maxSupremumFacts]; none when the scope does not name the context or
  /// there is no `Sup`/`Inf`. For [_emitPlan]'s portfolio.
  List<String> _supremumFacts(
    _Scope scope,
    List<IrContextEntry> context,
    IrTerm? goal,
  ) {
    if (goal == null || scope.length != context.length) return const [];
    // `sSup` or (since 0.41.0) `sInf`, the extern [t] applies, or null.
    String? kindOf(IrTerm t) {
      if (t is! IrApp || t.fn is! IrConst) return null;
      final name = gen.externOf((t.fn as IrConst).ref)?.leanName;
      return name == 'sSup' || name == 'sInf' ? name : null;
    }

    bool isSup(IrTerm t) => kindOf(t) != null;
    // The hypotheses (index, statement under the whole context).
    final hypotheses = [
      for (var i = 0; i < context.length; i++)
        if (context[i].kind == ContextKind.hypothesis)
          (i, shiftLooseBVars(context[i].binder.type, context.length - i)),
    ];
    final sets = <(IrTerm, String)>[];
    void collect(IrTerm term) => visitTerm(term, (t, depth) {
      final kind = depth == 0 ? kindOf(t) : null;
      if (kind != null) {
        final entry = ((t as IrApp).arg, kind);
        if (!sets.contains(entry)) sets.add(entry);
      }
    });
    collect(goal);
    for (final (_, type) in hypotheses) {
      collect(type);
    }
    if (sets.isEmpty) return const [];
    // [s] under [term]'s own binders too (`∃ y: y ∈ S`): shifted past them.
    // Not counting those inside `Sup(s)` or `Inf(s)` (`h: Sup(S) < 3`
    // bounds nothing).
    bool mentions(IrTerm term, IrTerm s) {
      var all = 0, inSup = 0;
      visitTerm(term, (t, depth) {
        final shifted = depth == 0 ? s : shiftLooseBVars(s, depth);
        if (t == shifted) all++;
        if (isSup(t) && (t as IrApp).arg == shifted) inSup++;
      });
      return all > inSup;
    }

    String nameOf(int i) => scope.nameAt(scope.length - context.length + i);
    final facts = <String>[];
    for (final (s, kind) in sets) {
      final (element, bound) = kind == 'sInf'
          ? ('csInf_le', 'le_csInf')
          : ('le_csSup', 'csSup_le');
      final memberships = [
        for (final (i, type) in hypotheses)
          if (type case IrBinary(op: IrBinaryOp.mem, :final right)
              when right == s)
            i,
      ];
      final others = [
        for (final (i, type) in hypotheses)
          if (!memberships.contains(i) && mentions(type, s)) i,
      ];
      for (final hb in others) {
        for (final hx in memberships) {
          facts.add('$element ${nameOf(hb)} ${nameOf(hx)}');
        }
      }
      for (final hne in others) {
        for (final hub in others) {
          if (hne != hub) facts.add('$bound ${nameOf(hne)} ${nameOf(hub)}');
        }
      }
    }
    return facts.take(_maxSupremumFacts).toList();
  }

  /// `√t`'s facts for the portfolio (since 0.41.0), each tried on its own
  /// before `linarith`: for each `sqrt(t)` [goal] or a hypothesis mentions
  /// ([_maxSqrtRoots] at most), `√t ≥ 0` (`Real.sqrt_nonneg`) and `√t · √t
  /// = t` when `0 ≤ t` (`Real.mul_self_sqrt`): by `norm_num` for a
  /// numeral, else `positivity` or `linarith` over the hypotheses (what the
  /// native `linarith` uses, the negated goal left out). For [_emitPlan]'s
  /// portfolio.
  List<String> _sqrtFacts(
    _Scope scope,
    List<IrContextEntry> context,
    IrTerm? goal,
  ) {
    if (goal == null || scope.length != context.length) return const [];
    final roots = <IrTerm>[];
    void collect(IrTerm term, int shift) => visitTerm(term, (t, depth) {
      if (depth == 0 &&
          t is IrApp &&
          t.fn is IrConst &&
          (t.fn as IrConst).ref == const ConstRef.std('sqrt')) {
        final operand = shiftLooseBVars(t.arg, shift);
        if (!roots.contains(operand)) roots.add(operand);
      }
    });
    collect(goal, 0);
    for (var i = 0; i < context.length; i++) {
      if (context[i].kind != ContextKind.hypothesis) continue;
      collect(context[i].binder.type, context.length - i);
    }
    return [
      for (final r in roots.take(_maxSqrtRoots)) ...[
        'Real.sqrt_nonneg (${_term(r, scope)})',
        'Real.mul_self_sqrt (show (0 : ℝ) ≤ ${_term(r, scope)} by '
            '${_isNumeral(r) ? 'norm_num' : 'first | positivity | linarith'})',
      ],
    ];
  }

  /// The facts `xⁿ ≥ 0` for the portfolio (since 0.42.0), each tried on its
  /// own before `linarith`: for each `x ^ n` [goal] or a hypothesis
  /// mentions whose exponent is no numeral up to 12 (a smaller one the
  /// ring's), `pow_nonneg` with `0 ≤ x` by `positivity` or `linarith` over
  /// the hypotheses: what the native `linarith` knows of such an atom. At
  /// most [_maxSqrtRoots]. For [_emitPlan]'s portfolio.
  List<String> _powFacts(
    _Scope scope,
    List<IrContextEntry> context,
    IrTerm? goal,
  ) {
    if (goal == null || scope.length != context.length) return const [];
    final powers = <(IrTerm, IrTerm)>[];
    void collect(IrTerm term, int shift) => visitTerm(term, (t, depth) {
      if (depth != 0 || t is! IrBinary || t.op != IrBinaryOp.pow) return;
      if (t.right case IrNatLit(:final value) when value <= BigInt.from(12)) {
        return;
      }
      final entry = (
        shiftLooseBVars(t.left, shift),
        shiftLooseBVars(t.right, shift),
      );
      if (!powers.contains(entry)) powers.add(entry);
    });
    collect(goal, 0);
    for (var i = 0; i < context.length; i++) {
      if (context[i].kind != ContextKind.hypothesis) continue;
      collect(context[i].binder.type, context.length - i);
    }
    return [
      for (final (base, exponent) in powers.take(_maxSqrtRoots))
        'pow_nonneg (show (0 : ℝ) ≤ ${_term(base, scope)} by first | '
            'positivity | linarith) (${_term(exponent, scope)})',
    ];
  }

  /// The Lean names of [context]'s hypotheses that are comparisons with a
  /// quotient (since 0.43.0), the latest first, at most
  /// [_maxQuotientHypotheses]: for the portfolio's alternatives that
  /// multiply one out. Empty when [scope] does not name the context.
  List<String> _quotientHypotheses(_Scope scope, List<IrContextEntry> context) {
    if (scope.length != context.length) return const [];
    const comparisons = {
      IrBinaryOp.lt,
      IrBinaryOp.le,
      IrBinaryOp.gt,
      IrBinaryOp.ge,
    };
    bool quotientComparison(IrTerm t) =>
        t is IrBinary && comparisons.contains(t.op) && _mentionsDivision(t);
    return [
      for (var i = context.length - 1; i >= 0; i--)
        if (context[i].kind == ContextKind.hypothesis &&
            quotientComparison(context[i].binder.type))
          scope.nameAt(scope.length - context.length + i),
    ].take(_maxQuotientHypotheses).toList();
  }

  /// The most hypotheses [_quotientHypotheses] gives (since 0.43.0): each
  /// an alternative of eight rewrites and a `linarith`.
  static const _maxQuotientHypotheses = 4;

  /// Mathlib's lemmas multiplying a comparison with a quotient out by its
  /// denominator, a side goal its sign: positive (`div_lt_iff₀ : 0 < c →
  /// (a / c < b ↔ a < b * c)` and the three like it, since 0.42.0) or
  /// negative (`…_of_neg`, flipped, since 0.43.0). For the portfolio's
  /// quotient alternatives, at the goal and at a hypothesis.
  static const _quotientRewrites = [
    'div_lt_iff₀',
    'div_le_iff₀',
    'lt_div_iff₀',
    'le_div_iff₀',
    'div_lt_iff_of_neg',
    'div_le_iff_of_neg',
    'lt_div_iff_of_neg',
    'le_div_iff_of_neg',
  ];

  /// Whether [t] has a finite sum of reals over `range(n)` anywhere (`∑ k
  /// ∈ range(n): f(k)` at ℝ), for the portfolio's alternative that splits
  /// one (since 0.46.0), what the native prover does there: a sum over
  /// another set, or at ℕ or ℤ, keeps the portfolio as it was.
  static bool _mentionsBigSum(IrTerm t) {
    var found = false;
    visitTerm(t, (s, _) {
      if (found || s is! IrApp) return;
      // The application's spine: `∑ α β S f`.
      final args = <IrTerm>[];
      IrTerm head = s;
      while (head is IrApp) {
        args.insert(0, head.arg);
        head = head.fn;
      }
      if (head is! IrConst || head.ref != Prelude.bigSum.ref) return;
      final real = args.any((a) => a is IrConst && a.ref == Prelude.real.ref);
      final overRange = args.any((a) {
        var h = a;
        while (h is IrApp) {
          h = h.fn;
        }
        return h is IrConst && h.ref == Prelude.range.ref;
      });
      if (real && overRange) found = true;
    });
    return found;
  }

  /// Whether [t] has a quotient (`/`) anywhere, for the portfolio's
  /// alternatives that clear one (since 0.42.0): every other goal's
  /// portfolio stays as it was.
  static bool _mentionsDivision(IrTerm t) {
    var found = false;
    visitTerm(t, (s, _) {
      if (s is IrBinary && s.op == IrBinaryOp.div) found = true;
    });
    return found;
  }

  /// Whether [t] is a numeral (`2`, `0.5`, or one cast): its sign is
  /// `norm_num`'s to check, with no search. For [_sqrtFacts].
  static bool _isNumeral(IrTerm t) =>
      t is IrNatLit || t is IrDecLit || (t is IrCoe && _isNumeral(t.term));

  /// The most `√t` [_sqrtFacts] gives facts of (since 0.41.0): two each,
  /// one with a nested `positivity`/`linarith` (heartbeats the whole
  /// declaration shares).
  static const _maxSqrtRoots = 4;

  /// The most candidate facts [_supremumAlternative] tries (since 0.38.0):
  /// each `try have` costs elaboration (heartbeats the whole declaration
  /// shares).
  static const _maxSupremumFacts = 12;

  /// The heartbeat budget (in Lean's thousands) of a theorem whose
  /// structured proof contains a search: fifty times Lean's default
  /// (200000), room for the searches it runs and the steps after them. See
  /// the theorem case of `_decl`.
  static const _searchDeclarationHeartbeats = 10000000;

  /// The most hypotheses [_applicableHypotheses] offers (latest first): each
  /// is one more portfolio alternative Lean tries when the others fail.
  static const _maxAppliedHypotheses = 8;

  /// The names of [context]'s hypotheses that define one of its function
  /// variables (since 0.29.0): `∀ y…: F(y…) = P` (unbounded `∀`s) or
  /// `F(a…) = P`, `F` a variable of the context, latest first. For the
  /// portfolio's `simp only [them] <;> ring` alternative, which `linarith`
  /// cannot stand in for under a quotient (`(k x - k a) / (x - a)` with
  /// `k x = f x + g x`). Empty when [scope] does not name the context.
  ///
  /// `simp only` must terminate: a heartbeat or recursion limit escapes
  /// `first`, failing the declaration. So an equation whose `P` mentions
  /// its own `F` (`f(x) = f(-x)`) is left out, and so is every equation on
  /// a cycle through the others (`f = g` with `g = f`).
  static List<String> _definingEquations(
    _Scope scope,
    List<IrContextEntry> context,
  ) {
    if (scope.length != context.length) return const [];
    // The context entry of [t]'s head when it is a context variable (a
    // bound variable past the [depth] `∀`s) applied to an argument.
    int? localFunction(IrTerm t, int depth, int position) {
      if (t is! IrApp) return null;
      var head = t.fn;
      while (head is IrApp) {
        head = head.fn;
      }
      if (head is! IrBVar || head.index < depth) return null;
      final entry = position - 1 - (head.index - depth);
      return entry >= 0 && context[entry].kind == ContextKind.variable
          ? entry
          : null;
    }

    // The context entries [t] mentions, under [depth] binders of its own.
    Set<int> mentioned(IrTerm t, int depth, int position) {
      final out = <int>{};
      visitTerm(t, (s, inner) {
        if (s is IrBVar && s.index >= depth + inner) {
          out.add(position - 1 - (s.index - depth - inner));
        }
      });
      return out;
    }

    // `(F's entry, the entries P mentions)` when [t] defines a function.
    (int, Set<int>)? definition(IrTerm t, int depth, int position) =>
        switch (t) {
          IrQuant(kind: IrQuantKind.forall, bound: null, :final body) =>
            definition(body, depth + 1, position),
          IrBinary(op: IrBinaryOp.eq, :final left, :final right) =>
            switch (localFunction(left, depth, position)) {
              final f? => (f, mentioned(right, depth, position)),
              null => null,
            },
          _ => null,
        };

    final definitions = <int, (int, Set<int>)>{
      for (var i = context.length - 1; i >= 0; i--)
        if (context[i].kind == ContextKind.hypothesis)
          i: ?definition(context[i].binder.type, 0, i),
    };
    // Whether the function [f] is reached again from what defines it.
    bool cyclic(int f) {
      final seen = <int>{};
      final pending = [
        for (final (g, uses) in definitions.values)
          if (g == f) ...uses,
      ];
      while (pending.isNotEmpty) {
        final g = pending.removeLast();
        if (g == f) return true;
        if (!seen.add(g)) continue;
        for (final (h, uses) in definitions.values) {
          if (h == g) pending.addAll(uses);
        }
      }
      return false;
    }

    return [
      for (final MapEntry(key: i, value: (f, _)) in definitions.entries)
        if (!cyclic(f)) scope.nameAt(i),
    ].take(_maxAppliedHypotheses).toList();
  }

  /// Whether one of [context]'s hypotheses is `x = P` or `P = x` for a
  /// variable `x` of the context that `P` does not mention (since 0.30.0):
  /// then `subst_vars; ring` may close a goal that is a ring identity once
  /// the variables are replaced (`c = a * (k * m)` from `c = b * m` and `b
  /// = a * k`), which `linarith` cannot (the products are its atoms). For
  /// the automatic portfolio ([_emitPlan]).
  static bool _hasSubstitutableVariable(List<IrContextEntry> context) {
    // The context entry the bound variable [t] names at [position], if it
    // is a variable.
    int? variable(IrTerm t, int position) {
      if (t is! IrBVar) return null;
      final entry = position - 1 - t.index;
      return entry >= 0 && context[entry].kind == ContextKind.variable
          ? entry
          : null;
    }

    bool mentions(IrTerm t, int entry, int position) {
      var found = false;
      visitTerm(t, (s, inner) {
        if (s is IrBVar && position - 1 - (s.index - inner) == entry) {
          found = true;
        }
      });
      return found;
    }

    for (var i = 0; i < context.length; i++) {
      if (context[i].kind != ContextKind.hypothesis) continue;
      final type = context[i].binder.type;
      if (type is! IrBinary || type.op != IrBinaryOp.eq) continue;
      for (final (side, other) in [
        (type.left, type.right),
        (type.right, type.left),
      ]) {
        final x = variable(side, i);
        if (x != null && !mentions(other, x, i)) return true;
      }
    }
    return false;
  }

  /// The Lean names of [context]'s hypotheses that `apply` could use on a
  /// goal: a `∀`, an implication, or a defined proposition
  /// (`ConvergesTo(u, a)`, which `apply` unfolds), latest first. Empty when
  /// [scope] does not name [context] entry for entry. For the automatic
  /// portfolio ([_emitPlan]).
  static List<String> _applicableHypotheses(
    _Scope scope,
    List<IrContextEntry> context,
  ) {
    if (scope.length != context.length) return const [];
    bool applicable(IrTerm t) => switch (t) {
      IrQuant(kind: IrQuantKind.forall) || IrPi() => true,
      IrBinary(op: IrBinaryOp.implies) => true,
      IrApp() => true,
      _ => false,
    };
    return [
      for (var i = context.length - 1; i >= 0; i--)
        if (context[i].kind == ContextKind.hypothesis &&
            applicable(context[i].binder.type))
          scope.nameAt(i),
    ].take(_maxAppliedHypotheses).toList();
  }

  /// A level in Lean syntax, parenthesized unless atomic.
  static String _levelArg(IrLevel l) {
    final text = _level(l);
    return text.contains(' ') ? '($text)' : text;
  }

  static String _level(IrLevel l) => switch (l) {
    LevelNat(:final value) => '$value',
    LevelParam(:final name) => LeanNames.component(name),
    LevelSucc(:final of) => '${_levelArg(of)} + 1',
    LevelMax(:final a, :final b) => 'max ${_levelArg(a)} ${_levelArg(b)}',
  };

  /// Lean's `.{u, max u v}`, or nothing for no [levels]: the ones stated for
  /// a constant (since 0.142.0, [IrConst.levels]), and those an extern's
  /// checks give its Lean constant.
  static String _stated(Iterable<IrLevel> levels) =>
      levels.isEmpty ? '' : '.{${levels.map(_level).join(', ')}}';

  /// The universe variables the module's terms mention, in first-use
  /// order (declared with `universe` at the top of the generated module).
  List<String> _universeVariables() {
    final names = <String>[];
    void level(IrLevel l) {
      switch (l) {
        case LevelParam(:final name):
          if (!names.contains(name)) names.add(name);
        case LevelSucc(:final of):
          level(of);
        case LevelMax(:final a, :final b):
          level(a);
          level(b);
        case LevelNat():
          break;
      }
    }

    for (final t in _allTerms()) {
      visitTerm(t, (x, _) {
        if (x is IrSort) level(x.level);
        if (x is IrConst) x.levels.forEach(level);
      });
    }
    // One no term mentions (`Small.{w, v}(α: Type(v))`'s `w`), which its
    // extern's check names (since 0.142.0).
    for (final d in module.decls) {
      if (d is IrExtern) {
        for (final u in d.levelParams) {
          level(LevelParam(u));
        }
      }
    }
    return names;
  }

  /// Lean names of strategy lemmas: a ProofLang declaration's generated
  /// name, or the Lean name as written.
  static List<String> _lemmaNames(List<IrLemmaRef> lemmas) => [
    for (final l in lemmas)
      l.ref != null
          ? LeanNames.declaration(l.ref!)
          : LeanNames.dotted(l.leanName!),
  ];

  // ===================================================================
  // Terms
  // ===================================================================

  /// Whether [t] prints as a single token or a bracketed form, so it never
  /// needs parentheses as an argument.
  bool _isAtomic(IrTerm t) => switch (t) {
    IrBVar() || IrConst() || IrHole() || IrStrLit() || IrBoolProp() => true,
    IrSort(:final level) => level.concrete == 0 || level.concrete == 1,
    // A non-ℕ numeral prints as `(n : T)`, already bracketed.
    IrNatLit() || IrDecLit() => true,
    IrCoe() || IrTuple() || IrSetLit() || IrSetOf() => true,
    IrUnary(op: IrUnaryOp.abs) => true,
    IrProj() => true,
    // A constant applied only to implicit/instance arguments prints as
    // the bare name (`Filter.atTop`, a class field), so needs no parens —
    // unless it needs the explicit `@f a …` form.
    IrApp() => switch (appSpine(t)) {
      (IrConst(:final ref), final args) =>
        _explicitArgs(ref, args).isEmpty && !_needsExplicitForm(t),
      _ => false,
    },
    _ => false,
  };

  /// Whether [ref] is a field of a class of the project (`MyMonoid.unit`,
  /// the only dotted user names, [LeanNames.declaration]): its instance
  /// argument fixes its carrier in Lean. For [_needsExplicitForm], which
  /// leaves those to Lean as before 0.98.0.
  bool _isClassField(ConstRef ref) {
    final parts = ref.name.split('.');
    if (parts.length != 2) return false;
    final structure = gen.structureOf(ConstRef(ref.module, parts.first));
    return structure != null &&
        structure.isClass &&
        structure.fields.any((f) => f.name == parts.last);
  }

  /// A project (or extern) constant applied only to implicit arguments,
  /// all of them known (no holes but instances): Lean could not infer them
  /// — nothing explicit mentions them — so the application is written `@f
  /// a₁ … aₙ`, an instance argument `_` (Lean synthesizes it in the `@`
  /// form too). Std constants are left to Lean (their instance arguments
  /// are holes, and the expected type determines the rest).
  ///
  /// With an instance hole, the `@` form is written when an implicit is a
  /// family (since 0.69.0: `@uniqueElim α _ (fun _ => β)`, which Lean's
  /// unifier does not recover from `β → α → β`), when [appliedFurther] (the
  /// call at its own arity that more arguments follow, `(@pick (ℕ → ℕ) _)
  /// 3`: Lean elaborates no argument of a function whose type it does not
  /// know yet), and, since 0.98.0, for any definition of the project; an
  /// extern's or class field's first-order implicit is left to the
  /// expected type, as before.
  ///
  /// With explicit arguments too, since 0.105.0: an imported extern given
  /// a family implicit as a λ ([_givesLambdaFamily]: `@Fin.insertNth n
  /// (fun _ => Option (Fin n)) i none some a`), whose family Lean does
  /// not recover from the expected type; and, as before, an eliminator
  /// applied to its motive.
  bool _needsExplicitForm(IrTerm t, {bool appliedFurther = false}) {
    final (head, args) = appSpine(t);
    if (head is! IrConst || args.isEmpty) return false;
    if (_givesInstance(head.ref, args)) return true;
    if (head.ref.isStd) return false;
    // An eliminator applied to its motive (since 0.82.0): Lean's elaborator
    // would infer the motive only as `elab_as_elim` against a known
    // expected type, so it is given, with every argument by position, as
    // the IR has them (`@Eq.rec α a (fun b h => C b) c b h`).
    if (gen.typeOf(head.ref) case final type?
        when (motiveParameter(type) ?? args.length) < args.length) {
      return true;
    }
    // An imported extern given a family implicit as a λ (since 0.105.0):
    // `@Fin.insertNth n (fun _ => Option (Fin n)) i none some a`, whose
    // `α` Lean does not recover from the expected type (it postpones `?α
    // a` against `Option (Fin n)` and fails), with explicit arguments too
    // ([_givesLambdaFamily]). A definition of the project too (since 0.139.0:
    // `Fin.insertNth_rev`'s `insertNth i a f (rev j)`, whose `α` Mathlib
    // names, `(α := fun _ ↦ α)`): as the last rule below, whose constants'
    // `@` form is always the term.
    final extern = gen.externOf(head.ref);
    final takesEveryArgument =
        (extern == null || extern.leanModule != null) &&
        !_isClassField(head.ref);
    if (takesEveryArgument && _givesLambdaFamily(head.ref, args)) return true;
    if (takesEveryArgument &&
        (_statesArguments ||
            _isOfConditionalArrow(head.ref, args) ||
            _provesOfBuiltMap(head.ref, args)) &&
        _knowsEveryImplicit(head.ref, args)) {
      return true;
    }
    if (_explicitArgs(head.ref, args).isNotEmpty) {
      return takesEveryArgument &&
          (_hasUndeterminedImplicit(head.ref, args) ||
              _provesOfAppliedImplicits(head.ref, args));
    }
    var type = gen.typeOf(head.ref);
    var instanceHole = false;
    var family = false;
    // Whether a class-typed implicit is stated (since 0.151.0):
    // `Functor.Monoidal.toLaxMonoidal`'s `{_ : MonoidalCategory D}` at
    // `endofunctorMonoidalCategory C`, which is no instance to Lean's search.
    // The bare name would lose it ("typeclass instance problem is stuck").
    // Or the constant is a proof (since 0.152.0): `IsOpenImmersion.base_open {C}
    // {_ : Category C} {X Y f} [self]`, whose bare name Lean elaborates before
    // it knows `f`, so the search for `self` is stuck too.
    final statesClass =
        _statesClassTypedImplicit(head.ref, args) ||
        takesEveryArgument && _isProposition(_typePast(head.ref, args.length));
    for (final a in args) {
      if (type is! IrPi) return !args.any((a) => a is IrHole);
      final info = type.binder.info;
      // Only an instance may be left to Lean (a hole); an implicit hole
      // has no `@` form, but one the other arguments' types settle.
      if (a is IrHole) {
        if (info != BinderInfo.instance &&
            !(statesClass && _isSettledBySearch(type.binder.type))) {
          return false;
        }
        instanceHole = true;
      }
      // A family, marked an output or not (`{β: outParam((x: α) →
      // Sort(u))}`, as an import writes Lean's, since 0.95.0).
      if ((info == BinderInfo.implicit || info == BinderInfo.strictImplicit) &&
          _withoutOutParam(type.binder.type) is IrPi) {
        family = true;
      }
      type = type.body;
    }
    // A definition of the project, or an imported extern (since 0.98.0):
    // its binders are the Lean constant's own (the generated Lean's, or
    // copied from Lean's by `import-lean`, which states the module it came
    // `from`), so `@f α _` is always its term, and the expected type may
    // not recover a first-order implicit when it is the same unknown
    // (`OrderHom.dual id = id`, which ProofLang states `id{α := α}`;
    // `OrderIso.prodComm{α := α, β := β}.symm`). Not a hand-written extern
    // (no `from`: its ProofLang binders need not be the Lean constant's,
    // and [_ascriptionOf] writes it) nor a class field ([_isClassField],
    // whose carrier its instance gives Lean), which keep the rule below.
    if (takesEveryArgument) return true;
    return !instanceHole || family || appliedFurther;
  }

  /// Whether [ref], a constant of category theory, is given an arrow that is a
  /// `dite` (since 0.155.0): `IsPullback (if h : j = i then eqToHom … else …)
  /// …`. Lean postpones both branches until it knows their type, whose ends are
  /// the implicit arguments of [ref] they were to tell; Mathlib names `P` in
  /// `isPullback_of_cofan_isVanKampen`. For [_needsExplicitForm].
  bool _isOfConditionalArrow(ConstRef ref, List<IrTerm> args) =>
      _isOfCategoryTheory(ref) &&
      args.any((a) {
        final (head, _) = appSpine(a);
        return head is IrConst && gen.externOf(head.ref)?.leanName == 'dite';
      });

  /// Whether an implicit argument of [ref] is a composition of maps or an
  /// identity ([mapCompositions], [identityMaps]), and an explicit one a proof
  /// (since 0.159.0): `f.map {g := MonoidHom.id M} (fun y => y.property)`, of `hy :
  /// ∀ y : S, g y ∈ T`. The proof's type is what the map does, `y ∈ S`, which
  /// tells Lean no `g`, as Mathlib's own statement names it. For
  /// [_needsExplicitForm].
  bool _provesOfBuiltMap(ConstRef ref, List<IrTerm> args) {
    var type = gen.typeOf(ref);
    var hasMap = false;
    var hasProof = false;
    for (final a in args) {
      if (type is! IrPi) break;
      final info = type.binder.info;
      if (info == BinderInfo.implicit || info == BinderInfo.strictImplicit) {
        final (head, _) = appSpine(a);
        final lean = head is IrConst ? gen.externOf(head.ref)?.leanName : null;
        hasMap =
            hasMap ||
            mapCompositions.contains(lean) ||
            identityMaps.contains(lean);
      } else if (info != BinderInfo.instance) {
        hasProof = hasProof || _isProposition(type.binder.type);
      }
      type = type.body;
    }
    return hasMap && hasProof;
  }

  /// Whether [args] give a value to an implicit parameter of [ref] that is a
  /// class's (`{a''' : MonoidalCategory D}`), not a hole (since 0.151.0). For
  /// [_needsExplicitForm].
  bool _statesClassTypedImplicit(ConstRef ref, List<IrTerm> args) {
    var type = gen.typeOf(ref);
    for (final a in args) {
      if (type is! IrPi) return false;
      final info = type.binder.info;
      if (a is! IrHole &&
          (info == BinderInfo.implicit || info == BinderInfo.strictImplicit) &&
          _isClassTyped(type.binder.type)) {
        return true;
      }
      type = type.body;
    }
    return false;
  }

  /// What [ref]'s type gives past its first [count] parameters, which it may
  /// mention as loose variables; a hole when it has fewer or its type is not
  /// known. For [_needsExplicitForm] and [_provesOfAppliedImplicits], which
  /// read only its form.
  IrTerm _typePast(ConstRef ref, int count) {
    var type = gen.typeOf(ref);
    for (var i = 0; i < count; i++) {
      if (type is! IrPi) return const IrHole();
      type = type.body;
    }
    return type ?? const IrHole();
  }

  /// Whether [ref] applied to [args] proves something of one implicit function
  /// applied to another's value, and no implicit is a hole but those search
  /// settles ([_isSettledBySearch]) (since 0.152.0):
  /// `Continuous.comp_aestronglyMeasurable {f g} (hg : Continuous g) (hf : …) :
  /// AEStronglyMeasurable (fun x => g (f x)) μ`. Where a proof of it for `g ∘
  /// ↑f` is expected, Lean compares the types first, and solves `?g (?f x)`
  /// some other way, which `hg` then does not fit. Or of one composed with a
  /// function that is none: `Monotone.dual {f} (hf : Monotone f) : Monotone
  /// (toDual ∘ f ∘ ofDual)`, given for `ofDual ∘ f ∘ toDual`, where Lean solves
  /// `OrderDual ?α` by `α`. For [_needsExplicitForm].
  bool _provesOfAppliedImplicits(ConstRef ref, List<IrTerm> args) {
    final result = _typePast(ref, args.length);
    if (!_isProposition(result)) return false;
    // The implicit parameters, by position.
    final implicits = <int>{};
    var type = gen.typeOf(ref);
    for (final (i, a) in args.indexed) {
      if (type is! IrPi) return false;
      final info = type.binder.info;
      if (info == BinderInfo.implicit || info == BinderInfo.strictImplicit) {
        if (a is IrHole && !_isSettledBySearch(type.binder.type)) return false;
        implicits.add(i);
      }
      type = type.body;
    }
    // Whether [t], under [depth] binders of the result, is an implicit
    // parameter.
    bool isImplicit(IrTerm t, int depth) =>
        t is IrBVar && implicits.contains(args.length - 1 - (t.index - depth));
    // …and whether it is one applied to arguments.
    bool appliesImplicit(IrTerm t, int depth) {
      final (head, applied) = appSpine(t);
      return applied.isNotEmpty && isImplicit(head, depth);
    }

    // Whether [t] is a function other than a parameter or a composition.
    bool isKnownFunction(IrTerm t) => t is! IrBVar && t is! IrBinary;
    return anySubterm(
      result,
      (t, depth) => switch (t) {
        IrApp(:final arg) =>
          appliesImplicit(t, depth) && appliesImplicit(arg, depth),
        IrBinary(op: IrBinaryOp.compose, :final left, :final right) =>
          isImplicit(left, depth) && isKnownFunction(right) ||
              isImplicit(right, depth) && isKnownFunction(left),
        _ => false,
      },
    );
  }

  /// Whether [args], some of them explicit, give [ref] an implicit that no
  /// explicit one tells Lean, and no implicit hole (since 0.136.0):
  /// `AddEquiv.mapMatrix : {m n α β} → [Add α] → [Add β] → α ≃+ β → Matrix
  /// m n α ≃+ Matrix m n β`, whose `m` and `n` only its result mentions.
  /// Lean then needs the expected type, which is not there in `f.mapMatrix =
  /// g.mapMatrix`: "don't know how to synthesize implicit argument `m`".
  ///
  /// An implicit is told by a parameter whose type mentions it: an explicit
  /// one, or an implicit one itself told (`{f: α → β}` by `h: Injective(f)`),
  /// or an instance's, once its class's inputs are told, for the outputs (`α`
  /// and `β` of `[FunLike F α β]` by `f: F`, [_classInputs]). Not `M` by
  /// `[MulSemiringAction M A]` and `A` (since 0.137.0): an input, which
  /// Lean's search waits for. Nor a family by a function whose own first
  /// parameters are hidden and which only applies it to them (since 0.152.0,
  /// [_mentionsBeyondOwnBinders]). For [_needsExplicitForm].
  bool _hasUndeterminedImplicit(ConstRef ref, List<IrTerm> args) {
    final params = <IrBinder>[];
    var type = gen.typeOf(ref);
    for (final a in args) {
      if (type is! IrPi) break;
      final info = type.binder.info;
      // One at a class-typed implicit (`{module_M : Module R M}`, which `f :
      // M →ₗ[R] M₂` gives) Lean solves as well written `_` (since 0.137.0).
      if (a is IrHole &&
          info != BinderInfo.instance &&
          info != BinderInfo.explicit &&
          !_isClassTyped(type.binder.type)) {
        return false;
      }
      params.add(type.binder);
      type = type.body;
    }
    final told = [for (final p in params) p.info == BinderInfo.explicit];
    // The type of parameter `j` mentions parameter `i` as the variable `j -
    // 1 - i`. Until nothing more is told.
    var changed = true;
    while (changed) {
      changed = false;
      for (var j = 0; j < params.length; j++) {
        final mentioned = [
          for (var i = 0; i < j; i++)
            if (_startsImplicit(params[j].type)
                ? _mentionsBeyondOwnBinders(params[j].type, j - 1 - i)
                : hasLooseBVar(params[j].type, j - 1 - i))
              i,
        ];
        final tells =
            told[j] ||
            (params[j].info == BinderInfo.instance &&
                _classInputs(params[j].type, j).every(
                  (i) => told[i] || params[i].info == BinderInfo.instance,
                ));
        if (!tells) continue;
        for (final i in mentioned) {
          if (told[i]) continue;
          // A proof of a class (`{re₁₂ : RingHomInvPair σ₁₂ σ₂₁}`) is told
          // only where it is itself an argument of the type (since
          // 0.137.0): two proofs are equal to Lean without a look inside,
          // so one built with it (`comp`'s `RingHomInvPair.triples₂ re₁₂`
          // in `LinearEquiv.ofLinearMap`'s `h₁`) tells nothing.
          if (_isPropClassTyped(params[i].type) &&
              !appSpine(params[j].type).$2
                  .any((a) => a is IrBVar && a.index == j - 1 - i)) {
            continue;
          }
          told[i] = true;
          changed = true;
        }
      }
    }
    return [
      for (var i = 0; i < params.length; i++)
        !told[i] && params[i].info != BinderInfo.instance && args[i] is! IrHole,
    ].contains(true);
  }

  /// Whether [type] mentions the loose variable [index] other than applied to
  /// a variable [type] itself binds (since 0.152.0). In `GradedRingHom.mk`'s
  /// `map_mem : ∀ {i a}, a ∈ 𝒜 i → f a ∈ ℬ i`, `𝒜` and `ℬ` are only so: Lean
  /// gives the argument `fun {i a} => …` before it knows `i`, and postpones `?𝒜
  /// i`. For [_hasUndeterminedImplicit].
  static bool _mentionsBeyondOwnBinders(IrTerm type, int index) {
    final withoutApplied = transformTerm(
      type,
      (t, depth) => switch (t) {
        IrApp(fn: IrBVar(index: final fn), arg: IrBVar(index: final arg))
            when fn == index + depth && arg < depth =>
          const IrHole(),
        _ => null,
      },
    );
    return hasLooseBVar(withoutApplied, index);
  }

  /// The parameters, by position, that the inputs of the class [type] (the
  /// type of the instance parameter at [position]) mention: its arguments but
  /// those at a parameter the class marks `outParam`, which instance search
  /// finds. For [_hasUndeterminedImplicit].
  Set<int> _classInputs(IrTerm type, int position) {
    // A family of instances (`[∀ i, Ring (π i)]`), past its own binders.
    // So for one of proofs (since 0.162.0), a `∀`: `[∀ F, HasLeftKanExtension L
    // F]` of `Functor.lanUnit` waits for the category `F` goes to, as well.
    var depth = 0;
    var body = type;
    while (true) {
      if (body is IrPi) {
        body = body.body;
      } else if (body case IrQuant(
        kind: IrQuantKind.forall,
        bound: null,
        body: final inner,
      )) {
        body = inner;
      } else {
        break;
      }
      depth++;
    }
    final (head, args) = appSpine(body);
    var classType = head is IrConst ? gen.typeOf(head.ref) : null;
    final inputs = <int>{};
    for (final a in args) {
      final parameter = classType;
      if (parameter is IrPi) {
        classType = parameter.body;
        final isOutput = !identical(
          _withoutOutParam(parameter.binder.type),
          parameter.binder.type,
        );
        if (isOutput) continue;
      }
      for (var i = 0; i < position; i++) {
        if (hasLooseBVar(a, depth + position - 1 - i)) inputs.add(i);
      }
    }
    return inputs;
  }

  /// Whether [args] give [ref] a family implicit (a parameter of a
  /// function type, `{α : Fin (n + 1) → Sort u}`) as a λ, and no implicit
  /// hole (an `@` form would have to write one `_`, which Lean then must
  /// infer all the same) but those search settles ([_isSettledBySearch],
  /// since 0.148.0: `ConcreteCategory.hom`'s, whose `{FC}` Lean otherwise
  /// solves as `@MonoidHom ↑X ↑X`). One given as a composition counts as a λ
  /// where an instance is of it (since 0.150.0): Lean solves the `f` of
  /// `biproduct.desc {f} [HasBiproduct f]` as `fun j => F.obj (f j)`, and its
  /// search then does not find the instance of `F.obj ∘ f`. For
  /// [_needsExplicitForm].
  bool _givesLambdaFamily(ConstRef ref, List<IrTerm> args) {
    var type = gen.typeOf(ref);
    var lambda = false;
    // The implicit parameters given as a composition, by position.
    final composed = <int>[];
    for (final (i, a) in args.indexed) {
      if (type is! IrPi) break;
      final parameter = type.binder.type;
      final info = type.binder.info;
      if (info == BinderInfo.instance &&
          composed.any((j) => hasLooseBVar(parameter, i - 1 - j))) {
        lambda = true;
      }
      if (a is IrBinary &&
          a.op == IrBinaryOp.compose &&
          info != BinderInfo.explicit &&
          info != BinderInfo.instance) {
        composed.add(i);
      }
      final implicit =
          info == BinderInfo.implicit || info == BinderInfo.strictImplicit;
      if (implicit && a is IrHole && !_isSettledBySearch(type.binder.type)) {
        return false;
      }
      if (implicit &&
          a is IrLam &&
          _withoutOutParam(type.binder.type) is IrPi) {
        lambda = true;
      }
      type = type.body;
    }
    return lambda;
  }

  /// [type] without an `outParam(…)` mark around it (since 0.95.0: an
  /// imported class or projection's output parameter keeps Lean's mark,
  /// which reads as its argument). For [_needsExplicitForm]'s family test.
  static IrTerm _withoutOutParam(IrTerm type) {
    if (type case IrApp(fn: IrConst(:final ref), :final arg)
        when ref == Prelude.outParam.ref) {
      return arg;
    }
    return type;
  }

  /// Whether an implicit parameter of the type [parameter] is one that search
  /// for a later instance settles, so that `_` may stand for it in the `@`
  /// form (since 0.148.0): a class's, or an output of one. In
  /// `ConcreteCategory.hom {C} {_ : Category C} {FC : outParam …} {CC : outParam
  /// …} … [ConcreteCategory C FC]`, all but `C`. For [_givesLambdaFamily] and
  /// [_knowsEveryImplicit].
  bool _isSettledBySearch(IrTerm parameter) =>
      !identical(_withoutOutParam(parameter), parameter) ||
      _isClassTyped(parameter);

  /// Whether argument [i] of [args] is a hole at an implicit parameter of
  /// [ref] that is a class's, which nothing written tells Lean (since
  /// 0.155.0): `GMonoid.gnpow {ι A} {_ : AddMonoid ι} [GMonoid A]` at a
  /// constant family `A := fun _ => R`. Only the later instance mentions it,
  /// and the one for such a family (`Monoid.gMonoid`) is one at any `AddMonoid
  /// ι`, so finding it does not say which; Lean does not search for an implicit
  /// itself. Written `inferInstance`, it does. For [_term]'s `@` form.
  bool _isInstanceNothingTells(ConstRef ref, List<IrTerm> args, int i) {
    if (args[i] is! IrHole) return false;
    // A family that takes no notice of its argument.
    if (!args.any((a) => a is IrLam && !hasLooseBVar(a.body, 0))) return false;
    var type = gen.typeOf(ref);
    var isImplicitClass = false;
    for (final (j, a) in args.indexed) {
      if (type is! IrPi) break;
      final binder = type.binder;
      if (j == i) {
        isImplicitClass =
            (binder.info == BinderInfo.implicit ||
                binder.info == BinderInfo.strictImplicit) &&
            _isClassTyped(binder.type);
        if (!isImplicitClass) return false;
      } else if (j > i &&
          a is! IrHole &&
          hasLooseBVar(binder.type, j - 1 - i)) {
        return false;
      }
      type = type.body;
    }
    return isImplicitClass;
  }

  /// Whether [ref] has an implicit parameter among those [args] are for, and
  /// each such one is given: an instance may be a hole, which Lean
  /// synthesizes in the `@` form too, but an implicit one may not, unless
  /// search settles it ([_isSettledBySearch], since 0.148.0). For
  /// [_needsExplicitForm], in a declaration that states its arguments.
  bool _knowsEveryImplicit(ConstRef ref, List<IrTerm> args) {
    var type = gen.typeOf(ref);
    var anyImplicit = false;
    for (final a in args) {
      if (type is! IrPi) break;
      final info = type.binder.info;
      if (info == BinderInfo.implicit || info == BinderInfo.strictImplicit) {
        if (a is! IrHole) {
          anyImplicit = true;
        } else if (!_isSettledBySearch(type.binder.type)) {
          return false;
        }
      }
      type = type.body;
    }
    return anyImplicit;
  }

  /// Whether [args], applied to [ref], give an instance parameter a value
  /// (since 0.75.0: `f{i}`, `doc/language_spec.md` §5.3), not a hole for
  /// instance search: Lean takes it only in the `@f _ i a b` form, every
  /// argument by position (the elaborator allows `f{i}` only where the
  /// parameters are the Lean constant's). For [_needsExplicitForm].
  bool _givesInstance(ConstRef ref, List<IrTerm> args) {
    var type = gen.typeOf(ref);
    for (final a in args) {
      if (type is! IrPi) return false;
      if (type.binder.info == BinderInfo.instance && a is! IrHole) return true;
      type = type.body;
    }
    return false;
  }

  /// Whether a local of type [type] (null: not known) applied to [count]
  /// arguments has one Lean would fill itself, read through the unfoldings
  /// of externs (since 0.134.0) and of definitions (since 0.135.0,
  /// [hiddenArguments], [LeanCodegen.unfoldingOf]). For [_term]'s
  /// applications of a local.
  bool _hidesArgument(IrTerm? type, int count) =>
      type != null && _hiddenArguments(type, count).contains(true);

  /// [hiddenArguments] with this generator's constants. For [_hidesArgument],
  /// and [_term]'s constants applied past their parameters.
  List<bool> _hiddenArguments(IrTerm type, int count) => hiddenArguments(
    type,
    count,
    gen.unfoldingOf,
    leanNameOf: (ref) =>
        gen.externOf(ref)?.leanName ?? Prelude.byRef(ref)?.leanName,
  );

  /// The type of the field [projection] reads (since 0.140.0), at its
  /// structure's arguments where the target's type tells them, else at holes
  /// (which binders it hides is then still told, but for a `≤` at a parameter);
  /// null when the structure is not known. For [_term]'s applied fields.
  IrTerm? _projectionType(IrProj projection, _Scope s) {
    final IrProj(:structure, :field, :target) = projection;
    final declared = gen.structureOf(structure);
    if (declared == null) return null;
    final targetType = target is IrProj
        ? _projectionType(target, s)
        : _leanTypeOf(target, s);
    final (head, args) = appSpine(targetType ?? const IrHole());
    final values = <IrTerm>[
      if (head == IrConst(structure) && args.length == declared.params.length)
        ...args
      else
        for (final _ in declared.params) const IrHole(),
    ];
    for (final f in declared.fields) {
      if (f.name == field) return instantiateTelescope(f.type, values);
      values.add(IrProj(structure, f.name, target));
    }
    return null;
  }

  /// How many parameters [ref]'s type declares (its leading Πs), or null
  /// when its type is unknown. For [_term]'s over-applied calls.
  int? _arity(ConstRef ref) {
    var type = gen.typeOf(ref);
    if (type == null) return null;
    var n = 0;
    for (; type is IrPi; type = type.body) {
      n++;
    }
    return n;
  }

  /// The type to ascribe an extern's application [t] (since 0.63.0), when
  /// it has an implicit argument its explicit ones do not fix
  /// ([hasUndeterminedImplicit]: `Function.const {α} β` given `β` alone,
  /// which an imported statement has ascribed its type in ProofLang too):
  /// Lean, as ProofLang, could not infer it, but does from the expected
  /// type. An ascription, not the `@` form: a hand-written extern need not
  /// list the Lean constant's binders, so its arguments cannot be passed
  /// by position. Null otherwise, or when a non-instance argument is a hole
  /// (the type would not be known), unless (since 0.104.0) it is at a
  /// class-typed implicit, which the importer leaves to Lean as an
  /// instance (`InfHomClass.map_inf`'s `{Min α}`): Lean solves it from
  /// the ascribed type, whose `min` its search gives the instance of. For
  /// [_term]'s applications.
  IrTerm? _ascriptionOf(IrTerm t) {
    final (head, args) = appSpine(t);
    // A big operator short of its function too (since 0.132.0): `Finset.sum
    // s` alone leaves Lean the summands' type, and its instance, unknown.
    if (head is! IrConst ||
        args.isEmpty ||
        (gen.externOf(head.ref) == null && !Prelude.isBigOperator(head.ref))) {
      return null;
    }
    final type = _typeAtLevels(head);
    if (type == null) return null;
    final unfixed = undeterminedImplicits(type, args.length);
    if (unfixed.isEmpty) return null;
    // A result type that mentions none of them tells Lean nothing (since
    // 0.137.0): `LinearEquiv σ M M₂`, whose `σ'` instance search finds, is a
    // `Type (max u v)` in the declaration's own universes, which conflict
    // with the application's. One that only applies a family (`α i`) does
    // mention it. Kept where an argument's type has a pattern Lean solves
    // (`a : ∀ i, π i`), which [undeterminedImplicits] counts as unfixed
    // here and as fixed with `resultFixes`.
    var declaredResult = type;
    for (var i = 0; i < args.length; i++) {
      if (declaredResult is! IrPi) return null;
      declaredResult = declaredResult.body;
    }
    // Nor does a `Type (max u v)` where every one is an argument's pattern
    // (since 0.151.0): `DirectLimit F₁ f₁`, whose `T` is in `f₁`'s type and
    // whose universes are the declaration's, not those of `F₁`. `Prop` has
    // none, and Lean needs it (`StrongLT a b`).
    if (declaredResult is IrSort &&
        declaredResult.level.concrete == null &&
        head.levels.isEmpty) {
      return null;
    }
    final fixedByNothing = undeterminedImplicits(
      type,
      args.length,
      resultFixes: true,
    );
    if (fixedByNothing.length == unfixed.length &&
        !unfixed.any(
          (i) => hasLooseBVar(declaredResult, args.length - 1 - i),
        )) {
      return null;
    }
    var rest = type;
    var statesInstance = false;
    for (final a in args) {
      if (rest is! IrPi) return null;
      final isInstance =
          rest.binder.info == BinderInfo.instance ||
          rest.binder.info != BinderInfo.explicit &&
              _isClassTyped(rest.binder.type);
      if (a is IrHole && !isInstance) return null;
      if (a is! IrHole && isInstance) statesInstance = true;
      rest = instantiate(rest.body, a);
    }
    final result = betaReduce(rest);
    // A function given no explicit argument, used as a value (since 0.137.0:
    // `Injective(RingHomClassToRingHom{…})`), also at a type whose instances
    // are left to search (`AlgHom R A B → RingHom A B`), written without
    // them: its arguments' types never come to tell Lean its implicits. Not
    // where an instance is stated: search would put another in that type.
    final holes = _explicitArgs(head.ref, args).isEmpty && !statesInstance
        ? _mentionsHoleButInstances(result)
        : _mentionsHole(result);
    return holes ? null : result;
  }

  /// Whether [t] holds a hole that is not a constant's instance argument
  /// (or one at a class-typed implicit), which the Lean text leaves out. For
  /// [_ascriptionOf].
  bool _mentionsHoleButInstances(IrTerm t) {
    // Holes are counted, not collected: `const IrHole()` is one object
    // everywhere, so one at an instance argument cannot be told from another.
    var instances = 0;
    var all = 0;
    // The applications that are another's `fn`: only a whole one is read.
    final innerApps = Set<IrApp>.identity();
    visitTerm(t, (x, _) {
      if (x is IrHole) all++;
      if (x is! IrApp) return;
      if (x.fn case final IrApp fn) innerApps.add(fn);
      if (innerApps.contains(x)) return;
      final (head, args) = appSpine(x);
      if (head is! IrConst) return;
      var type = gen.typeOf(head.ref) ?? Prelude.byRef(head.ref)?.type;
      for (final a in args) {
        if (type is! IrPi) return;
        final binder = type.binder;
        if (a is IrHole &&
            (binder.info == BinderInfo.instance ||
                binder.info != BinderInfo.explicit &&
                    _isClassTyped(binder.type))) {
          instances++;
        }
        type = type.body;
      }
    });
    return all > instances;
  }

  /// Whether an extern's signature check (`example params : type := c
  /// args`) would leave Lean an implicit argument that neither the explicit
  /// arguments nor the stated [type] fix (since 0.71.0): Mathlib's `hidden
  /// {α} {a : α} : α`, whose `a` only an `@` form can pass. Used by
  /// [_decl]'s `IrExtern` case, which then writes `@c` with every
  /// parameter (an imported extern lists the constant's binders in order).
  static bool _externHasUndeterminedImplicit(
    List<IrContextEntry> params,
    IrTerm type,
  ) {
    var pi = type;
    for (final e in params.reversed) {
      // An instance entry is Lean's instance search's, not unification's.
      final info = e.kind == ContextKind.instance
          ? BinderInfo.instance
          : e.binder.info;
      pi = IrPi(IrBinder(e.binder.name, e.binder.type, info: info), pi);
    }
    return hasUndeterminedImplicit(pi, params.length, resultFixes: true);
  }

  /// Whether an instance of [params] has a later parameter of the same type
  /// (since 0.143.0): `AEStronglyMeasurable`'s `[m : MeasurableSpace α]`
  /// before `{m₀ : MeasurableSpace α}`. Lean's search takes the latest local
  /// of a class's type, however it is bound, so it would find `m₀` for both.
  /// For [_decl]'s externs, which then write every argument.
  static bool _hidesInstance(List<IrContextEntry> params) {
    for (var i = 0; i < params.length; i++) {
      if (params[i].kind != ContextKind.instance) continue;
      for (var j = i + 1; j < params.length; j++) {
        // [i]'s type, under the binders between.
        final type = shiftLooseBVars(params[i].binder.type, j - i);
        if (Canonical.term(type) == Canonical.term(params[j].binder.type)) {
          return true;
        }
      }
    }
    return false;
  }

  /// Whether an instance of [params] is of a type that mentions a definition
  /// of the project (since 0.150.0): `[IsIso (Sigma.desc (inj c))]`, whose
  /// `inj` is the import's own `Cofan.inj`. Lean's search unfolds neither, so
  /// it does not find the one for the other. For [_decl]'s externs, which then
  /// write every argument.
  bool _hasInstanceAtOwnDefinition(List<IrContextEntry> params) => params.any(
    (p) =>
        p.kind == ContextKind.instance &&
        referencedConstants(p.binder.type).any(
          (ref) =>
              !ref.isStd &&
              gen.externOf(ref) == null &&
              gen.unfoldingOf(ref) != null,
        ),
  );

  /// Whether [type] is a Π or `∀` whose first binder is implicit or an
  /// instance, which Lean introduces by itself where it is expected. For
  /// [_decl]'s externs.
  static bool _startsImplicit(IrTerm type) => switch (type) {
    IrPi(:final binder) || IrQuant(:final binder, kind: IrQuantKind.forall) =>
      binder.info != BinderInfo.explicit,
    _ => false,
  };

  /// Whether a hypothesis or function of [type] takes an instance first
  /// (since 0.149.0), written as any other argument (`h₁: ∀ x: DecidableEq(ι):
  /// …`). Where Lean's own parameter is `∀ [DecidableEq ι], …`, a bare `h₁` is
  /// read as `fun [_] => h₁`, whose type still takes one; `@h₁` is `h₁` itself
  /// (`MultilinearMap.mk f @h₁ @h₂`), and the same everywhere else. So is one
  /// that takes it after hidden arguments (since 0.152.0: `hPQ : ∀ {R S}, ∀ x :
  /// CommRing R, …`). For a variable in [_term], the check of an extern in
  /// [_decl] and that of a projection ([_projectionCheck]).
  bool _takesInstanceFirst(IrTerm? type) {
    var t = type;
    while (true) {
      switch (t) {
        case IrPi(:final binder, :final body) ||
            IrQuant(
              :final binder,
              kind: IrQuantKind.forall,
              bound: null,
              :final body,
            ):
          if (_bindsInstance(binder)) return true;
          if (binder.info == BinderInfo.explicit) return false;
          t = body;
        default:
          return false;
      }
    }
  }

  /// Whether [binder] is an instance's, or one of a class written as any
  /// other argument. For [_takesInstanceFirst], and for a λ in [_arg].
  bool _bindsInstance(IrBinder binder) =>
      binder.info == BinderInfo.instance ||
      binder.info == BinderInfo.explicit && _isClassTyped(binder.type);

  /// Whether [type] is a class applied (an extern class's or the
  /// prelude's). For [_ascriptionOf] and [_takesInstanceFirst].
  bool _isClassTyped(IrTerm type) {
    final (head, _) = appSpine(type);
    return head is IrConst &&
        ((gen.externOf(head.ref)?.isClass ?? false) ||
            Prelude.byRef(head.ref)?.kind == StdKind.typeClass);
  }

  /// Whether [type] is an extern class applied whose instances are proofs
  /// (`RingHomInvPair(σ, σ')`). For [_hasUndeterminedImplicit].
  bool _isPropClassTyped(IrTerm type) {
    final (head, _) = appSpine(type);
    if (head is! IrConst) return false;
    final e = gen.externOf(head.ref);
    return e != null && e.isClass && e.type == IrSort.prop;
  }

  /// Whether [t] holds a hole. For [_ascriptionOf].
  static bool _mentionsHole(IrTerm t) {
    var found = false;
    visitTerm(t, (x, _) {
      if (x is IrHole) found = true;
    });
    return found;
  }

  bool _isNat(IrTerm type) =>
      type is IrHole || (type is IrConst && type.ref == Prelude.nat.ref);

  /// As a function argument: atomic, or parenthesized.
  ///
  /// A λ that takes an instance first is `@(fun (x : DecidableEq ι) => …)`
  /// (since 0.149.0), for the reason [_takesInstanceFirst] gives. So is a
  /// variable applied to some of its hidden arguments only (since 0.152.0),
  /// `@(@P 1)` of `P : {n m : ℕ} → Prop`: where `{m : ℕ} → Prop` is expected,
  /// Lean reads `(@P 1)` as `fun {m} => @P 1`, whose body still takes one.
  String _arg(IrTerm t, _Scope s) {
    final text = _term(t, s);
    if (_isAtomic(t)) return text;
    return switch (t) {
      IrLam(:final binder) when _bindsInstance(binder) => '@($text)',
      IrApp() when _leavesHiddenArgument(t, s) => '@($text)',
      _ => '($text)',
    };
  }

  /// Whether the application [t] is a variable's whose next argument is one
  /// its type hides ([_hiddenArguments]). For [_arg].
  bool _leavesHiddenArgument(IrTerm t, _Scope s) {
    final (head, args) = appSpine(t);
    final type = head is IrBVar ? s.typeOfBVar(head.index) : null;
    if (type == null) return false;
    final hidden = _hiddenArguments(type, args.length + 1);
    return hidden.length > args.length && hidden[args.length];
  }

  /// An operation at a type synonym with its type stated, `(Inv.inv z :
  /// Circle)`, or null for any other term (since 0.149.0). As an argument of
  /// an application written with every one, `@Subtype.val ℂ p (Inv.inv z)`,
  /// Lean reads it at the type the parameter has, `Subtype p`, which `Circle`
  /// unfolds to and which has no inverse of its own. A scalar action too (since
  /// 0.153.0): `(SMul.smul σ w : NumberField.InfinitePlace K)`, where the
  /// action is on the places and not on the subtype they are. For [_term].
  String? _operationAtSynonym(IrTerm t, _Scope s) {
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    final IrTerm carrier;
    if (head.ref == const ConstRef.std('inv') && args.isNotEmpty) {
      carrier = args.first;
    } else if (args.length == 5 &&
        gen.externOf(head.ref)?.leanName == 'SMul.smul') {
      // {M} {α} [SMul M α] (a) (b), of type α.
      carrier = args[1];
    } else {
      return null;
    }
    final (type, _) = appSpine(carrier);
    if (type is! IrConst || gen.externOf(type.ref)?.value == null) return null;
    return '(${_term(t, s)} : ${_term(carrier, s)})';
  }

  /// Argument [i] of [constant] applied to [args], with its type stated where
  /// that is an implicit argument of its own ([_implicitResultOf]) and another
  /// than the parameter's by a type synonym, or null (since 0.155.0): in
  /// `@Subtype.val (∀ i, G i) p (DFinsupp.sum W₀ f)`, the sum is in `lp G 2`,
  /// the elements of a subgroup of `PreLp G`, which is `∀ i, G i`. Lean takes
  /// the parameter's for the sum's own, and finds it no addition
  /// (`IsHilbertSum.linearIsometryEquiv_apply_dfinsupp_sum_single`). As
  /// [_printedExplicitArgs] does outside the `@` form. For [_term].
  String? _sumAtSynonym(IrConst constant, List<IrTerm> args, int i, _Scope s) {
    final a = args[i];
    if (a is! IrApp) return null;
    final own = _implicitResultOf(a, atSearched: true);
    if (own == null || _ascriptionOf(a) != null) return null;
    if (_synonymAscriptionOf(a, s) != null) return null;
    IrTerm? type = _typeAtLevels(constant);
    for (var j = 0; j < i; j++) {
      if (type is! IrPi && type != null) type = betaReduce(type);
      if (type is! IrPi) return null;
      type = instantiate(type.body, args[j]);
    }
    if (type is! IrPi) return null;
    final parameter = betaReduce(type.binder.type);
    if (_mentionsHoleButInstances(parameter) ||
        !_differsBySynonym(parameter, own)) {
      return null;
    }
    return '(${_term(a, s)} : ${_term(own, s)})';
  }

  /// As an operand of an infix operator: applications bind tighter than
  /// every infix operator, so they need no parentheses either.
  String _operand(IrTerm t, _Scope s) =>
      (_isAtomic(t) || t is IrApp) ? _term(t, s) : '(${_term(t, s)})';

  /// As what an arrow starts from (`t → …`, since 0.128.0): as [_operand],
  /// but an application [_term] writes with an ascription ([_ascriptionOf],
  /// [_synonymAscriptionOf]) gets parentheses of its own. Lean reads
  /// `(StrongLT a b : Prop) → q` as the binders `∀ StrongLT a b : Prop, q`,
  /// not as the hypothesis `StrongLT a b`: the statement lost its hypothesis,
  /// and `a` and `b` in `q` became propositions, so a false theorem could be
  /// verified. For [_term]'s two arrows, a Π that binds nothing and `implies`.
  String _arrowDomain(IrTerm t, _Scope s) =>
      t is IrApp && (_ascriptionOf(t) ?? _synonymAscriptionOf(t, s)) != null
      ? '(${_term(t, s)})'
      : _operand(t, s);

  /// An arrow from [domain] that binds nothing: `domain → rest`, or, from a
  /// class (since 0.145.0), `∀ _ : domain, rest`, the same type to Lean.
  /// Only a binder makes its type an instance for what follows, as Mathlib
  /// writes it (`∀ (P : Ideal R) (_ : P.IsMaximal), … P.primeCompl …`, whose
  /// `[P.IsPrime]` comes from it). [rest] is written by the caller, in its
  /// own scope. For [_term]'s two arrows.
  String _arrow(IrTerm domain, _Scope s, String rest) => _isClassTyped(domain)
      ? '∀ _ : ${_term(domain, s)}, $rest'
      : '${_arrowDomain(domain, s)} → $rest';

  /// The type of [constant] at this use's levels ([typeAtStatedLevels], since
  /// 0.142.0), or null when it is not known. For the types [_ascriptionOf],
  /// [_synonymAscriptionOf] and [_printedExplicitArgs] write and
  /// [_leanTypeOf] reads.
  IrTerm? _typeAtLevels(IrConst constant) {
    final type = gen.typeOf(constant.ref);
    if (type == null) return null;
    final parameters = gen.externOf(constant.ref)?.levelParams ?? const [];
    return typeAtStatedLevels(type, parameters, constant);
  }

  /// [constant] as Lean writes it, with the levels stated for it (since
  /// 0.142.0): `Cardinal.{u}`.
  String _const(IrConst constant, _Scope s) =>
      '${_name(constant.ref, s)}${_stated(constant.levels)}';

  /// [ref]'s Lean name, read as that constant under [s]. For [_const].
  String _name(ConstRef ref, _Scope s) {
    // The declaration being generated, recursively: its Lean name, except
    // an extern's (whose recursive unfolding, since 0.88.0, mentions it),
    // which has no declaration of its own but the Lean constant.
    if (ref == _current && gen.externOf(ref) == null) {
      return LeanNames.component(ref.name);
    }
    final String leanName;
    final String rawLeanName;
    if (Prelude.byRef(ref) case final std?) {
      leanName = std.leanName;
      rawLeanName = std.leanName;
    } else if (gen.externOf(ref) case final ext?) {
      leanName = LeanNames.dotted(ext.leanName);
      rawLeanName = ext.leanName;
    } else {
      return LeanNames.declaration(ref);
    }
    // A local of the same name would capture the Lean constant, and so
    // would a declaration of the project the module's namespace reaches
    // (since 0.98.0: `Imported.id` for Lean's `id`): qualify it.
    final short = leanName.split('.').first;
    return s.contains(short) ||
            _capturedByProject(rawLeanName.split('.').first) ||
            _capturedByModuleName(rawLeanName)
        ? '_root_.$leanName'
        : leanName;
  }

  /// Whether, inside the module's namespace `A.Pi`, Lean would resolve [leanName]
  /// (`Pi.algebra`) to a declaration of the module, `A.Pi.algebra`, by the
  /// module's own name (since 0.162.0): a module imported under its Lean name, as
  /// `import-lean --output-dir` writes it, is as often named for what it is about.
  /// For [_name].
  bool _capturedByModuleName(String leanName) {
    final parts = module.name.split('.');
    final own = '${module.name}.';
    for (var k = 1; k < parts.length; k++) {
      final resolved = '${parts.sublist(0, k).join('.')}.$leanName';
      if (resolved.startsWith(own) &&
          _moduleNamesResolved.contains(
            resolved.substring(own.length).split('.').first,
          )) {
        return true;
      }
    }
    return false;
  }

  /// Whether, inside the module's namespace `A.B`, Lean would resolve a
  /// name starting with [first] (unescaped: `x`, not `«x»`) to a
  /// declaration of the project rather than the Lean global (since
  /// 0.98.0): Lean tries `A.B.first`, then `A.first`, then `first`. So one
  /// of the module's own declarations ([_moduleNamesResolved]), a
  /// declaration of the project in an enclosing namespace (`A.first`,
  /// declared by module `A`, not an extern: those declare nothing), or an
  /// imported module under one (`A.first…`, where a dotted Lean name
  /// `first.x` would resolve). For [_const].
  bool _capturedByProject(String first) {
    if (_moduleNamesResolved.contains(first)) return true;
    final parts = module.name.split('.');
    // Each enclosing namespace, the root (k = 0) first.
    for (var k = 0; k < parts.length; k++) {
      final enclosing = parts.sublist(0, k).join('.');
      if (k > 0) {
        final candidate = ConstRef(enclosing, first);
        if (gen.typeOf(candidate) != null && gen.externOf(candidate) == null) {
          return true;
        }
      }
      final namespace = k == 0 ? first : '$enclosing.$first';
      if (module.imports.any(
        (m) => m == namespace || m.startsWith('$namespace.'),
      )) {
        return true;
      }
    }
    return false;
  }

  String _term(IrTerm t, _Scope s) {
    switch (t) {
      case IrSort(:final level):
        return switch (level.concrete) {
          0 => 'Prop',
          1 => 'Type',
          final int n => 'Type ${n - 1}',
          // A universe variable: `Type u` for `Sort (u+1)`, else `Sort l`.
          null => switch (level) {
            LevelSucc(:final of) => 'Type ${_levelArg(of)}',
            _ => 'Sort ${_levelArg(level)}',
          },
        };
      case IrBVar(:final index):
        // A function of an implicit argument, given itself (since 0.152.0:
        // `@P` in ProofLang too): bare, Lean would fill the argument in.
        final type = s.typeOfBVar(index);
        final fillsFirst =
            type is IrPi && type.binder.info == BinderInfo.implicit;
        return fillsFirst || _takesInstanceFirst(type)
            ? '@${s.bvar(index)}'
            : s.bvar(index);
      case IrFVar() || IrMVar():
        throw StateError('open term reached Lean generation: $t');
      case IrHole():
        return '_';
      case IrConst():
        return _const(t, s);
      case IrApp():
        final (head, args) = appSpine(t);
        // A case's type is the motive at a pattern, no form Lean solves an
        // implicit argument from (since 0.150.0), so a case analysis states
        // every argument it knows: `fun b => @Hom.snd J b` where `(match left
        // b with …) ⟶ …` is expected (`inclusionOfLinearOrder_map`).
        if (!_statesArguments && head is IrConst && _isCaseAnalysis(head.ref)) {
          _statesArguments = true;
          try {
            return _term(t, s);
          } finally {
            _statesArguments = false;
          }
        }
        // `(Function.Injective.comp hg hf :)` (since 0.159.0), which Lean reads
        // before it looks at what is expected: `Injective ⇑(g.comp f)`, which
        // `Injective (?g ∘ ?f)` is not solved against (`Affine.Simplex
        // .map_comp`). Mathlib writes `hg.comp hf`, read so too.
        if (head is IrConst &&
            args.length == 7 &&
            !identical(t, _readAlone) &&
            _composedProperties.contains(gen.externOf(head.ref)?.leanName)) {
          final outer = _readAlone;
          _readAlone = t;
          try {
            return '(${_term(t, s)} :)';
          } finally {
            _readAlone = outer;
          }
        }
        // `finsetFilter` without its predicate (since 0.130.0): Lean's
        // `Finset.filter` takes `[DecidablePred p]` after `p`, which the
        // prelude's type leaves out, so alone it has another type. As a λ,
        // equal to it by η, whose `p` search decides.
        if (head is IrConst &&
            head.ref == Prelude.filter.ref &&
            args.length == 1) {
          return '(fun (p : ${_operand(args.single, s)} → Prop) s => '
              '${_const(head, s)} p s)';
        }
        // Applied past its declared parameters (since 0.69.0: `default x`,
        // `default` at `α → β`): Lean elaborates no argument of a function
        // whose type it does not know yet, so the call at its own arity is
        // written with what fixes its type, then applied to the rest: with
        // every argument when they are all implicit (instance ones holes),
        // `(@default (α → β) _) x`; else ascribed, for an extern
        // ([_ascriptionOf]), `((f a : α → β) x)`.
        // An argument Lean fills itself is left out of the rest (since
        // 0.140.0): `(@Subgroup.subset_closure G _ k) hx`, whose `k ⊆ …` is
        // a `∀ ⦃x⦄, x ∈ k → …`.
        final arity = head is IrConst ? _arity(head.ref) : null;
        if (head is IrConst && arity != null && args.length > arity) {
          final ownArgs = args.sublist(0, arity);
          final own = mkApps(head, ownArgs);
          final hidden = _hiddenArguments(gen.typeOf(head.ref)!, args.length);
          bool isHidden(int i) => i < hidden.length && hidden[i];
          final rest = [
            for (var i = arity; i < args.length; i++)
              if (!isHidden(i)) _arg(args[i], s),
          ];
          final hidesSome = rest.length < args.length - arity;
          if (_needsExplicitForm(own, appliedFurther: true)) {
            final all = [for (final a in ownArgs) _arg(a, s)].join(' ');
            return ['(@${_const(head, s)} $all)', ...rest].join(' ');
          }
          if (_ascriptionOf(own) != null || hidesSome) {
            return [_arg(own, s), ...rest].join(' ');
          }
        }
        if (_needsExplicitForm(t)) {
          // Nothing explicit would let Lean infer the implicit arguments
          // (`leaf` of `Tree(ℕ)`): give them all, which the IR knows.
          final constant = head as IrConst;
          final written = [
            for (final (i, a) in args.indexed)
              if (_isInstanceNothingTells(constant.ref, args, i))
                'inferInstance'
              else
                _operationAtSynonym(a, s) ??
                    _sumAtSynonym(constant, args, i, s) ??
                    _arg(a, s),
          ];
          return '@${_const(constant, s)} ${written.join(' ')}';
        }
        // A local whose type has an implicit binder (since 0.79.0: `motive:
        // {a} → {b} → R(a, b) → Prop`): the IR gives every argument, so
        // `@motive a b h`, as Lean reads `@` on a local too.
        // Since 0.134.0 also where an extern's unfolding has it: `h:
        // SetPairwiseDisjoint s f`, a `∀ ⦃x⦄, x ∈ s → …`, is `@h x hx`.
        if (head case IrBVar(:final index)
            when s.implicitTypedBVar(index) ||
                _hidesArgument(s.typeOfBVar(index), args.length)) {
          return '@${s.bvar(index)} ${args.map((a) => _arg(a, s)).join(' ')}';
        }
        // A structure's field applied (since 0.140.0): an argument its type
        // hides is Lean's to fill, `H.sub hx` of `sub : s ⊆ k`.
        final fieldType = head is IrProj ? _projectionType(head, s) : null;
        final hiddenByField = fieldType == null
            ? const <bool>[]
            : _hiddenArguments(fieldType, args.length);
        final shown = head is IrConst
            ? _printedExplicitArgs(head, args, s)
            : [
                for (final (i, a) in args.indexed)
                  if (i >= hiddenByField.length || !hiddenByField[i])
                    _arg(a, s),
              ];
        // A λ applied is no argument: Lean takes no `@(fun …)` there.
        final h = head is IrLam ? '(${_term(head, s)})' : _arg(head, s);
        final call = shown.isEmpty ? h : '$h ${shown.join(' ')}';
        if (_ascriptionOf(t) ?? _synonymAscriptionOf(t, s) case final type?) {
          return '($call : ${_term(type, s)})';
        }
        return call;
      case IrLam():
        final parts = <String>[];
        var body = t as IrTerm;
        var inner = s;
        while (body is IrLam) {
          final type = _term(body.binder.type, inner);
          inner = inner.childBinder(
            body.binder.name,
            referenced: hasLooseBVar(body.body, 0),
            type: body.binder.type,
          );
          // Its binder kind (since 0.79.0): an implicit λ the elaborator
          // introduced (`fun {α : Type} => …`, against `{α : Type} → …`)
          // written explicit would take the next argument instead.
          parts.add(switch (body.binder.info) {
            BinderInfo.implicit => '{${inner.last} : $type}',
            BinderInfo.strictImplicit => '⦃${inner.last} : $type⦄',
            _ => '(${inner.last} : $type)',
          });
          body = body.body;
        }
        return 'fun ${parts.join(' ')} => ${_term(body, inner)}';
      case IrPi(:final binder, :final body):
        final type = _term(binder.type, s);
        final inner = s.child(binder.name, type: binder.type);
        if (binder.info == BinderInfo.instance) {
          return '[${inner.last} : $type] → ${_term(body, inner)}';
        }
        // Lean's binder information (since 0.79.0), even when the body does
        // not mention the binder: `{x : α} → β`, `⦃x : α⦄ → β`.
        if (binder.info == BinderInfo.implicit) {
          return '{${inner.last} : $type} → ${_term(body, inner)}';
        }
        if (binder.info == BinderInfo.strictImplicit) {
          return '⦃${inner.last} : $type⦄ → ${_term(body, inner)}';
        }
        if (!hasLooseBVar(body, 0)) {
          return _arrow(binder.type, s, _operand(body, inner));
        }
        return '(${inner.last} : $type) → ${_term(body, inner)}';
      case IrSigma(:final binder, :final body):
        final type = _term(binder.type, s);
        final inner = s.child(binder.name);
        return '(${inner.last} : $type) × ${_term(body, inner)}';
      case IrNatLit(:final value, :final type):
        if (_ascribesNaturals && type == Prelude.nat.term) {
          return '($value : ℕ)';
        }
        return _isNat(type) ? '$value' : '($value : ${_term(type, s)})';
      case IrDecLit(:final text, :final type):
        return '($text : ${_term(type, s)})';
      case IrStrLit(:final value):
        return '"${value.replaceAll('\\', r'\\').replaceAll('"', r'\"').replaceAll('\n', r'\n')}"';
      case IrProj(:final field, :final target):
        return '${_arg(target, s)}.${LeanNames.component(field)}';
      case IrIte(:final condition, :final thenBranch, :final elseBranch):
        return 'if ${_term(condition, s)} then ${_term(thenBranch, s)} '
            'else ${_term(elseBranch, s)}';
      case IrMatch(:final scrutinees, :final arms):
        final arm = arms.map((a) {
          var inner = s;
          for (var i = 0; i < a.vars.length; i++) {
            // Var i is BVar (n-1-i) in the body.
            inner = inner.childBinder(
              a.vars[i].name,
              referenced: hasLooseBVar(a.body, a.vars.length - 1 - i),
            );
          }
          final pats = a.patterns.map((p) => _term(p, inner)).join(', ');
          return '| $pats => ${_term(a.body, inner)}';
        });
        return 'match ${scrutinees.map((x) => _term(x, s)).join(', ')} with '
            '${arm.join(' ')}';
      case IrQuant(:final kind, :final binder, :final bound, :final body):
        final boundText = bound == null ? null : _operand(bound, s);
        final type = _term(binder.type, s);
        final inner = s.child(binder.name, type: binder.type);
        final x = inner.last;
        final b = _term(body, inner);
        // Over a set of instances (since 0.134.0: `∀ t ∈ T: IsOpen(s)`, `T`
        // a set of topologies), written out: Lean takes `t` as the instance
        // `IsOpen s` is at only where the binder states its type, which `∀ t
        // ∈ T` leaves to be found. The terms are the same.
        final ofInstances = boundText != null && _isClassTyped(binder.type);
        if (ofInstances && kind == IrQuantKind.forall) {
          return '∀ $x : $type, $x ∈ $boundText → ($b)';
        }
        if (ofInstances && kind == IrQuantKind.exists) {
          return '∃ $x : $type, $x ∈ $boundText ∧ ($b)';
        }
        return switch ((kind, boundText)) {
          // Lean's binder information (since 0.77.0): `∀ {x : α}, P`,
          // `∀ ⦃x : α⦄, P`, as the statement was elaborated (a premise
          // `exact @L …` passes must have its very type).
          (IrQuantKind.forall, null) when binder.info == BinderInfo.implicit =>
            '∀ {$x : $type}, $b',
          (IrQuantKind.forall, null)
              when binder.info == BinderInfo.strictImplicit =>
            '∀ ⦃$x : $type⦄, $b',
          (IrQuantKind.forall, null) => '∀ $x : $type, $b',
          (IrQuantKind.forall, final set?) => '∀ $x ∈ $set, $b',
          (IrQuantKind.exists, null) => '∃ $x : $type, $b',
          (IrQuantKind.exists, final set?) => '∃ $x ∈ $set, $b',
          (IrQuantKind.existsUnique, null) => '∃! $x : $type, $b',
          // Mathlib has no `∃! x ∈ S` binder notation; spell out its meaning.
          (IrQuantKind.existsUnique, final set?) =>
            '∃! $x : $type, $x ∈ $set ∧ ($b)',
        };
      case IrBinary(:final op, :final left, :final right):
        if (op == IrBinaryOp.implies) {
          return _arrow(left, s, _operand(right, s));
        }
        if (!_statesArguments &&
            op == IrBinaryOp.eq &&
            (_isComposition(left) && _isStructureOfArrows(right) ||
                _isComposition(right) && _isStructureOfArrows(left))) {
          _statesArguments = true;
          try {
            return _term(t, s);
          } finally {
            _statesArguments = false;
          }
        }
        if (op.opClass == IrOpClass.arithmetic) {
          final leftType = _leanTypeOf(left, s);
          final rightType = _leanTypeOf(right, s);
          if (_unfoldsToTypeOf(rightType, leftType)) {
            return '(show ${_term(rightType!, s)} from ${_term(left, s)}) '
                '${_leanOp(op)} ${_operand(right, s)}';
          }
          if (_unfoldsToTypeOf(leftType, rightType)) {
            return '${_operand(left, s)} ${_leanOp(op)} '
                '(show ${_term(leftType!, s)} from ${_term(right, s)})';
          }
        }
        return '${_operand(left, s)} ${_leanOp(op)} ${_operand(right, s)}';
      case IrUnary(op: IrUnaryOp.abs, :final operand):
        // `|(|a| - |b|)|` (since 0.149.0): to Lean `||` is the Boolean "or".
        final inner = _term(operand, s);
        return inner.startsWith('|') || inner.endsWith('|')
            ? '|($inner)|'
            : '|$inner|';
      case IrUnary(op: IrUnaryOp.not, :final operand):
        return '¬${_operand(operand, s)}';
      case IrUnary(op: IrUnaryOp.neg, :final operand):
        return '-${_operand(operand, s)}';
      case IrSetOf(:final binder, :final bound, :final predicate):
        final boundText = bound == null ? null : _term(bound, s);
        final type = _term(binder.type, s);
        // With its type (since 0.154.0), as a `∀`'s: a presieve `S`, which
        // hides an argument, is applied as `@S Y f`.
        final inner = s.child(binder.name, type: binder.type);
        final p = _term(predicate, inner);
        return boundText == null
            ? '{${inner.last} : $type | $p}'
            : '{${inner.last} ∈ $boundText | $p}';
      case IrSetLit(:final elementType, :final elements):
        final type = 'Set ${_arg(elementType, s)}';
        if (elements.isEmpty) return '(∅ : $type)';
        return '({${elements.map((e) => _term(e, s)).join(', ')}} : $type)';
      case IrTuple(:final elements):
        return '(${elements.map((e) => _term(e, s)).join(', ')})';
      case IrCoe(:final term, :final targetType):
        // `(↑3 : ℝ)` is no cast to Lean: it reads the untyped `3` at ℝ, and
        // `↑(max 2 3 - 5)` is a real difference, not a natural one's cast.
        final outer = _ascribesNaturals;
        _ascribesNaturals =
            outer || !_tellsNatural(term) || _raisesArithmetic(term);
        final String operand;
        try {
          operand = _arg(term, s);
        } finally {
          _ascribesNaturals = outer;
        }
        return '(↑$operand : ${_term(targetType, s)})';
      case IrBoolProp(:final value):
        return value ? 'True' : 'False';
    }
  }

  /// Whether the text of [t], a cast's operand, tells Lean its type whatever
  /// type is expected around it (since 0.136.0): a variable, a function in
  /// scope applied, a constant declared to give a number type (`card(s)`),
  /// or arithmetic with such an operand, which gives the others its type (`n
  /// - 1`; a power by its base alone). Not a numeral, nor a constant of any
  /// type at numerals (`max 2 3`), which Lean reads at the expected type.
  /// For [_term]'s casts: any other operand ascribes its natural numerals
  /// ([_ascribesNaturals]).
  bool _tellsNatural(IrTerm t) => switch (t) {
    IrBVar() => true,
    IrBinary(op: IrBinaryOp.pow, :final left) => _tellsNatural(left),
    IrBinary(:final op, :final left, :final right) =>
      op.opClass == IrOpClass.arithmetic &&
          (_tellsNatural(left) || _tellsNatural(right)),
    IrConst() || IrApp() => switch (appSpine(t)) {
      (IrBVar(), _) => true,
      (IrConst(:final ref), final args) => _givesNumberType(ref, args.length),
      _ => false,
    },
    _ => false,
  };

  /// Whether the arithmetic [t], a cast's operand, holds a power of a sum, a
  /// difference or a product (since 0.155.0): `↑(n * (d - 1) ^ 2)`. Lean waits
  /// for the exponent's type before it decides the power's, and by then has
  /// taken the cast's for the product's (`HMul ℕ ℕ ℝ`), so the exponent states
  /// its own. For [_term]'s casts, as [_tellsNatural].
  static bool _raisesArithmetic(IrTerm t) => switch (t) {
    IrBinary(op: IrBinaryOp.pow, left: IrBinary()) => true,
    IrBinary(:final op, :final left, :final right)
        when op.opClass == IrOpClass.arithmetic =>
      _raisesArithmetic(left) || _raisesArithmetic(right),
    _ => false,
  };

  /// Whether [ref] applied to [arity] arguments is declared to give one of
  /// the number types, by name. For [_tellsNatural].
  bool _givesNumberType(ConstRef ref, int arity) {
    var type = gen.typeOf(ref) ?? Prelude.byRef(ref)?.type;
    for (var i = 0; i < arity; i++) {
      if (type is! IrPi) return false;
      type = type.body;
    }
    return type is IrConst && Prelude.byRef(type.ref)?.numericRank != null;
  }

  /// Drops arguments for non-explicit parameters of [ref] (implicit type
  /// arguments, instance arguments): Lean infers them, and passing them
  /// positionally would be wrong.
  List<IrTerm> _explicitArgs(ConstRef ref, List<IrTerm> args) {
    var type = gen.typeOf(ref);
    final shown = <IrTerm>[];
    for (final a in args) {
      if (type is IrPi) {
        if (type.binder.info == BinderInfo.explicit) shown.add(a);
        type = type.body;
      } else {
        shown.add(a);
      }
    }
    return shown;
  }

  /// The arguments [_explicitArgs] keeps of [constant] applied to [args],
  /// printed; each stated at its parameter's type (since 0.103.0) where
  /// that type mentions an earlier implicit parameter and the type Lean
  /// reads off the argument ([_leanTypeOf]) differs from it where a type
  /// synonym is involved ([_differsBySynonym]): `InfHom.mk (show α → β
  /// from (DFunLike.coe f : OrderDual α → OrderDual β)) …`, whose implicit
  /// `α` the IR has, or a local `g : OrderDual α → OrderDual β` passed
  /// there. Lean, which is given no implicit here, would solve it from the
  /// argument's type (`OrderDual α`, and then look for `Min (OrderDual
  /// α)`); `show` gives it the parameter's type at the IR's arguments, as
  /// the ProofLang reprint's ascription does. Not an ascription: Lean's
  /// `(e : T)` elaborates to `e` itself, whose type the application then
  /// reads (checked against Mathlib's `InfHom.dual._proof_1`). Used by
  /// [_term]'s applications.
  List<String> _printedExplicitArgs(
    IrConst constant,
    List<IrTerm> args,
    _Scope s,
  ) {
    // [type] classifies the arguments as [_explicitArgs] does; [atArgs] is
    // the type at the arguments before (null once it is no Π, even
    // reduced).
    // [written] is [atArgs] as it is printed: a universe variable of the
    // constant's own declaration is no level of this use, so Lean is left to
    // infer it (since 0.148.0). `Subfunctor {C} (F : Cᵒᵖ ⥤ Type w)` at an `X :
    // SSet.{u}` has `show SimplexCategoryᵒᵖ ⥤ Type _ from X`.
    var type = _typeAtLevels(constant);
    IrTerm? atArgs = type;
    IrTerm? written = type == null || constant.levels.isNotEmpty
        ? type
        : mapLevels(type, (l) => l.replacing((_) => _inferredLevel));
    final infos = <BinderInfo>[];
    final printed = <String>[];
    for (final a in args) {
      if (type is! IrPi) {
        printed.add(_arg(a, s));
        continue;
      }
      final binder = type.binder;
      // A family at the arguments before is a Π once reduced.
      if (atArgs != null && atArgs is! IrPi) atArgs = betaReduce(atArgs);
      if (written != null && written is! IrPi) written = betaReduce(written);
      final at = atArgs is IrPi ? atArgs : null;
      final writtenAt = written is IrPi ? written : null;
      if (binder.info == BinderInfo.explicit) {
        final parameter = at == null ? null : betaReduce(at.binder.type);
        if (parameter != null &&
            _statesParameter(constant, binder.type, infos, parameter, a, s)) {
          // `show α → α from (List.prod l : Function.End α)` (since 0.141.0):
          // where an implicit argument is the application's type, Lean
          // solves it from the type shown, `α → α`, which has no product.
          final own = (_ascriptionOf(a) ?? _synonymAscriptionOf(a, s)) == null
              ? _implicitResultOf(a) ?? _instanceBoundResultOf(a, s)
              : null;
          final shown = own == null
              ? _arg(a, s)
              : '(${_term(a, s)} : ${_term(own, s)})';
          final stated = betaReduce((writtenAt ?? at!).binder.type);
          printed.add('(show ${_term(stated, s)} from $shown)');
        } else if (parameter != null &&
            !_mentionsHole(parameter) &&
            Prelude.hidesItsType(a) &&
            fixesImplicitAlone(gen.typeOf(constant.ref)!, infos.length)) {
          // `Filter.NeBot (Filter.atTop : Filter α)` (since 0.134.0): Lean,
          // as ProofLang, has nothing else to tell the type from. An empty
          // list's too (since 0.140.0).
          printed.add('(${_term(a, s)} : ${_term(parameter, s)})');
        } else {
          printed.add(_arg(a, s));
        }
      }
      infos.add(binder.info);
      atArgs = at == null ? null : instantiate(at.body, a);
      written = writtenAt == null ? null : instantiate(writtenAt.body, a);
      type = type.body;
    }
    return printed;
  }

  /// A level Lean infers, printed `_`: a name no declaration's universe
  /// variable has. For [_printedExplicitArgs].
  static const _inferredLevel = LevelParam('_');

  /// Whether the explicit argument [a] is stated at its parameter's type
  /// [parameter] (`show … from`, see [_printedExplicitArgs]), [declared]
  /// being that type as [constant] declares it, after parameters of kinds
  /// [infos]. For [_printedExplicitArgs] and [_synonymAscriptionOf], which
  /// must agree.
  bool _statesParameter(
    IrConst constant,
    IrTerm declared,
    List<BinderInfo> infos,
    IrTerm parameter,
    IrTerm a,
    _Scope s,
  ) =>
      // An instance hole Lean's search fills in the type shown (since
      // 0.147.0): `GaloisConnection (show Submodule R M → (Ideal R)ᵒᵈ from
      // Submodule.annihilator) …`, which Lean read at `Ideal R`. Not one the
      // declared type leaves to a parameter that is no instance at the use
      // (`Quotient.liftOn' {s₁ : Setoid α} …`'s `Setoid.r a b`). Nor a
      // proof's: read again from text, an operator in its proposition is one
      // at the type its place expects (`f (min a b)`, with `f : αᵒᵈ → βᵒᵈ`,
      // looks for `Min αᵒᵈ`), where Lean only compares the one it has.
      !(_mentionsHole(declared) && _takesClassImplicitly(constant)) &&
      !(_mentionsHole(parameter) && _isProposition(parameter)) &&
      !_mentionsHoleButInstances(parameter) &&
      _mentionsImplicitBefore(declared, infos) &&
      (_differsBySynonym(parameter, _leanTypeOf(a, s)) ||
          _givesAnotherSynonym(parameter, a, s));

  /// Whether [a] is a λ whose body is of a type synonym where [parameter], a
  /// function type, gives another type, or the reverse (since 0.150.0): `fun I
  /// => zeroLocus I`, a set, where `Ideal R → (Set _)ᵒᵈ` is expected
  /// (`PrimeSpectrum.gc`). Lean reads the order off the body, and so another
  /// than the IR has. The heads are compared alone: the rest of a body's type
  /// may be written in many ways. For [_statesParameter].
  bool _givesAnotherSynonym(IrTerm parameter, IrTerm a, _Scope s) {
    if (a is! IrLam) return false;
    var expected = parameter;
    IrTerm body = a;
    var inner = s;
    while (body is IrLam) {
      if (expected is! IrPi) return false;
      inner = inner.child(body.binder.name, type: body.binder.type);
      expected = expected.body;
      body = body.body;
    }
    final own = _leanTypeOf(body, inner);
    if (own == null || expected is IrPi) return false;
    final (ownHead, _) = appSpine(own);
    final (expectedHead, _) = appSpine(expected);
    return ownHead is IrConst &&
        expectedHead is IrConst &&
        ownHead.ref != expectedHead.ref &&
        (_isTypeSynonym(ownHead.ref) || _isTypeSynonym(expectedHead.ref));
  }

  /// Whether the extern [ref] unfolds to another type, `OrderDual α` to `α`.
  /// For [_givesAnotherSynonym].
  bool _isTypeSynonym(ConstRef ref) {
    final synonym = gen.externOf(ref);
    return synonym?.value != null && synonym!.type is IrSort;
  }

  /// Whether [synonym] is a type synonym at arguments and [other] what it
  /// unfolds to, by their heads (since 0.155.0): `GradedMonoid A` and `Sigma
  /// A`. An operation on one of each is at the synonym, which has the
  /// instance: Lean finds none for `Sigma A` and `GradedMonoid A` together
  /// (`GMonoid.gnpowRec_succ`'s `⟨_, gnpowRec n a.snd⟩ * a`). Null types are
  /// not known. For [_term]'s arithmetic, which states the operand's.
  bool _unfoldsToTypeOf(IrTerm? synonym, IrTerm? other) {
    if (synonym == null || other == null) return false;
    if (_mentionsHoleButInstances(synonym)) return false;
    final (head, _) = appSpine(synonym);
    final (otherHead, _) = appSpine(other);
    if (head is! IrConst ||
        otherHead is! IrConst ||
        head.ref == otherHead.ref) {
      return false;
    }
    final unfolding = gen.externOf(head.ref)?.value;
    if (unfolding == null || !_isTypeSynonym(head.ref)) return false;
    final (unfolded, _) = appSpine(unfolding);
    return unfolded is IrConst && unfolded.ref == otherHead.ref;
  }

  /// Whether the type [type] is, by its form, a proposition, under any
  /// binders (since 0.147.0): a connective, a relation, or a constant declared
  /// to give one. A variable's application (`p(a)`) is not told. For
  /// [_statesParameter].
  bool _isProposition(IrTerm type) {
    switch (type) {
      case IrPi(:final body):
        return _isProposition(body);
      case IrQuant() || IrUnary(op: IrUnaryOp.not):
        return true;
      case IrBinary(:final op):
        return op.opClass == IrOpClass.logic ||
            op.opClass == IrOpClass.relation;
      default:
        final (head, args) = appSpine(type);
        if (head is! IrConst) return false;
        var declared = gen.typeOf(head.ref) ?? Prelude.byRef(head.ref)?.type;
        for (var i = 0; i < args.length; i++) {
          if (declared is! IrPi) return false;
          declared = declared.body;
        }
        return declared == IrSort.prop;
    }
  }

  /// Whether [constant] takes an implicit argument that is a class's, `{s₁ :
  /// Setoid α}`, not `[Setoid α]` (since 0.147.0): inside its own type
  /// instance search finds it, and at a use nothing does. For
  /// [_statesParameter].
  bool _takesClassImplicitly(IrConst constant) {
    var type = gen.typeOf(constant.ref);
    while (type is IrPi) {
      final binder = type.binder;
      if ((binder.info == BinderInfo.implicit ||
              binder.info == BinderInfo.strictImplicit) &&
          _isClassTyped(binder.type)) {
        return true;
      }
      type = type.body;
    }
    return false;
  }

  /// The type to ascribe a constant's application [t] whose type is one of
  /// its implicit arguments, where an explicit one is stated at its
  /// parameter's type (since 0.140.0): `(SupSet.sSup (show Set α from s) :
  /// α)`, for `s : Set αᵒᵈ` and `αᵒᵈ` expected. Lean solves such an implicit
  /// from the expected type first (`αᵒᵈ`), before it reads the argument.
  /// Null otherwise. For [_term]'s applications and [_arrowDomain].
  IrTerm? _synonymAscriptionOf(IrTerm t, _Scope s) {
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    // [type] is the constant's as declared, [atArgs] at the arguments before.
    var type = _typeAtLevels(head);
    IrTerm? atArgs = type;
    final infos = <BinderInfo>[];
    var stated = false;
    for (final a in args) {
      // A family at the arguments before is a Π once reduced.
      if (atArgs != null && atArgs is! IrPi) atArgs = betaReduce(atArgs);
      if (type is! IrPi || atArgs is! IrPi) return null;
      if (type.binder.info == BinderInfo.explicit && !stated) {
        final parameter = betaReduce(atArgs.binder.type);
        stated = _statesParameter(
          head,
          type.binder.type,
          infos,
          parameter,
          a,
          s,
        );
      }
      infos.add(type.binder.info);
      atArgs = instantiate(atArgs.body, a);
      type = type.body;
    }
    return stated ? _implicitResultOf(t) : null;
  }

  /// The implicit argument of the constant's application [t] that is its
  /// type (`M` of `List.prod {M} l : M`), or null when its type is anything
  /// else, or the argument mentions a hole (with [atSearched], one that is no
  /// instance). Lean solves such an argument from the expected type first. For
  /// [_synonymAscriptionOf], [_printedExplicitArgs] and [_sumAtSynonym], which
  /// then state it.
  IrTerm? _implicitResultOf(IrTerm t, {bool atSearched = false}) {
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    var type = gen.typeOf(head.ref);
    final infos = <BinderInfo>[];
    for (var i = 0; i < args.length; i++) {
      if (type is! IrPi) return null;
      infos.add(type.binder.info);
      type = type.body;
    }
    if (type is! IrBVar) return null;
    final result = args.length - 1 - type.index;
    if (result < 0 || infos[result] == BinderInfo.explicit) return null;
    final holes = atSearched
        ? _mentionsHoleButInstances(args[result])
        : _mentionsHole(args[result]);
    return holes ? null : args[result];
  }

  /// The type of the constant's application [t] where it mentions an implicit
  /// argument an instance is of (since 0.150.0), or null: `ZeroHom.toFun f : A
  /// → Additive M`, shown at `A → M`. Lean solves `N` of `[Zero N]` from the
  /// type shown first, and `M` has no zero (`AddChar.toAddMonoidHomEquiv`).
  /// Nothing is left to solve in one written with every argument: its type
  /// would only leave out the instances it is at (`colimit.pre_post`). For
  /// [_printedExplicitArgs], which then states it.
  IrTerm? _instanceBoundResultOf(IrTerm t, _Scope s) {
    final (head, args) = appSpine(t);
    if (head is! IrConst || _needsExplicitForm(t)) return null;
    var type = gen.typeOf(head.ref);
    final infos = <BinderInfo>[];
    // The implicit parameters an instance parameter's class is at.
    final bound = <int>{};
    for (var i = 0; i < args.length; i++) {
      if (type is! IrPi) return null;
      if (type.binder.info == BinderInfo.instance) {
        for (var j = 0; j < i; j++) {
          if (infos[j] != BinderInfo.explicit &&
              hasLooseBVar(type.binder.type, i - 1 - j)) {
            bound.add(j);
          }
        }
      }
      infos.add(type.binder.info);
      type = type.body;
    }
    if (type == null ||
        !bound.any((j) => hasLooseBVar(type!, args.length - 1 - j))) {
      return null;
    }
    final own = _leanTypeOf(t, s);
    if (own == null || _mentionsHoleButInstances(own)) return null;
    if (head.levels.isNotEmpty) return own;
    // The universe variables of the constant's own declaration are none of this
    // one's (since 0.154.0): `sheafOver ℱ X : Sheaf K (Type v₂)`, whose `v₂` is
    // the level of `A` here. Lean infers them, as in [_printedExplicitArgs].
    // One this declaration has too stays: it may be what [own]'s arguments say.
    return mapLevels(
      own,
      (l) => l.replacing((p) => _ownLevels.contains(p) ? null : _inferredLevel),
    );
  }

  /// The universe variables [terms] mention. For [_ownLevels].
  static Set<String> _levelsOf(Iterable<IrTerm> terms) {
    final levels = <String>{};
    for (final t in terms) {
      mapLevels(t, (l) {
        levels.addAll(l.parameters);
        return l;
      });
    }
    return levels;
  }

  /// The type Lean reads off the argument [a] (under [s]): its
  /// ascription's, where [_term] writes one ([_ascriptionOf]), else a
  /// local's or a constant's type at its arguments, β-reduced; null when
  /// it is none of these or a type is not known. For
  /// [_printedExplicitArgs].
  IrTerm? _leanTypeOf(IrTerm a, _Scope s) {
    if (_ascriptionOf(a) case final ascribed?) return ascribed;
    final (head, args) = appSpine(a);
    var type = switch (head) {
      IrBVar(:final index) => s.typeOfBVar(index),
      IrConst() => _typeAtLevels(head),
      _ => null,
    };
    for (final x in args) {
      if (type == null) return null;
      if (type is! IrPi) type = betaReduce(type);
      if (type is! IrPi) return null;
      type = instantiate(type.body, x);
    }
    return type == null ? null : betaReduce(type);
  }

  /// Whether [parameter] and [argument] (an argument's type as Lean reads
  /// it; null: not known) differ where either mentions a type synonym (an
  /// extern that unfolds to a type, `OrderDual`): what Lean, solving an
  /// implicit from the argument's type, would solve otherwise than the
  /// IR has it. A difference that involves no synonym is left to Lean as
  /// before. For [_printedExplicitArgs].
  bool _differsBySynonym(IrTerm parameter, IrTerm? argument) {
    if (argument == null || _mentionsHoleButInstances(argument)) return false;
    bool mentionsSynonym(IrTerm t) {
      var found = false;
      visitTerm(t, (x, _) {
        if (x is IrConst && gen.externOf(x.ref)?.value != null) found = true;
      });
      return found;
    }

    // Levels aside (since 0.142.0), which a synonym does not change.
    return (mentionsSynonym(parameter) || mentionsSynonym(argument)) &&
        withoutConstantLevels(parameter) != withoutConstantLevels(argument);
  }

  /// Whether [type] (a parameter's, under the [infos] of the parameters
  /// before it, outermost first) mentions one of those that is implicit.
  /// For [_printedExplicitArgs].
  static bool _mentionsImplicitBefore(IrTerm type, List<BinderInfo> infos) {
    var found = false;
    visitTerm(type, (x, depth) {
      if (x case IrBVar(:final index) when index >= depth) {
        final k = infos.length - 1 - (index - depth);
        if (k >= 0 &&
            (infos[k] == BinderInfo.implicit ||
                infos[k] == BinderInfo.strictImplicit)) {
          found = true;
        }
      }
    });
    return found;
  }

  static String _leanOp(IrBinaryOp op) => switch (op) {
    IrBinaryOp.setMinus => '\\',
    _ => op.symbol,
  };
}

/// Names of the binders in scope (innermost last), made unique so that a
/// name printed for an outer variable is never captured by an inner one.
final class _Scope {
  final List<String> _names;

  /// The Lean names of the binders whose type is a function with an
  /// implicit binder (`motive: {a} → {b} → R(a, b) → Prop`, since 0.79.0),
  /// or an instance one (since 0.109.0, [noteType]):
  /// the IR applies them to every argument, implicit ones too, so an
  /// application is written `@motive a b h` ([LeanCodegen._term]). Names
  /// are unique in a scope, so a name identifies its binder.
  final Set<String> _implicitTyped;

  /// The types [noteType] recorded, by Lean name (unique in a scope), each
  /// with the number of binders before its own, under which its bound
  /// variables are read (since 0.103.0). [typeOfBVar] shifts it to where
  /// it is asked: what the codegen compares a local argument's type with
  /// its parameter's ([LeanCodegen._printedExplicitArgs]).
  final Map<String, (IrTerm, int)> _types;

  _Scope([
    List<String>? names,
    Set<String>? implicitTyped,
    Map<String, (IrTerm, int)>? types,
  ]) : _names = names ?? [],
       _implicitTyped = implicitTyped ?? {},
       _types = types ?? {};

  /// Whether bound variable [index] has a type with an implicit binder.
  bool implicitTypedBVar(int index) => _implicitTyped.contains(bvar(index));

  /// Bound variable [index]'s type, read here (its bound variables shifted
  /// past the binders since), or null when none was recorded.
  IrTerm? typeOfBVar(int index) {
    final position = _names.length - 1 - index;
    if (position < 0) return null;
    final (type, before) = _types[_names[position]] ?? (null, 0);
    if (type == null || before != position) return null;
    return shiftLooseBVars(type, _names.length - before);
  }

  /// Records that the binder just pushed, [name] as printed, has [type]:
  /// keeps it ([_types]), and marks it when that is a function with an
  /// implicit binder, or (since 0.109.0) an instance one (`h: [i: LE(α)] →
  /// α → …`): the IR gives that instance as a hole, which Lean, filling
  /// `[i]` by search on its own, would read as the next explicit argument
  /// unless the application is `@h _ a`.
  void noteType(String name, IrTerm type) {
    _types[name] = (type, _names.length - 1);
    var t = type;
    while (true) {
      final f = t is IrPi ? t : propositionAsFunction(t);
      if (f is! IrPi) return;
      if (f.binder.info == BinderInfo.implicit ||
          f.binder.info == BinderInfo.strictImplicit ||
          f.binder.info == BinderInfo.instance) {
        _implicitTyped.add(name);
        return;
      }
      t = f.body;
    }
  }

  int get length => _names.length;

  String get last => _names.last;

  bool contains(String name) => _names.contains(name);

  String nameAt(int i) => _names[i];

  String bvar(int index) {
    final i = _names.length - 1 - index;
    if (i < 0) throw StateError('loose bound variable #$index');
    return _names[i];
  }

  String _fresh(String name) {
    var raw = name == '_' || name.isEmpty ? 'x' : name;
    // Primed before it is quoted (since 0.134.0): `over'` is a name, `«over»'`
    // is not.
    while (_names.contains(LeanNames.component(raw))) {
      raw = "$raw'";
    }
    return LeanNames.component(raw);
  }

  /// Pushes a binder (mutating; for telescopes) and returns its Lean name.
  String push(String name) {
    final n = _fresh(name);
    _names.add(n);
    return n;
  }

  /// Pushes a structure field, whose Lean name must stay exactly as declared.
  void pushExact(String name) => _names.add(LeanNames.component(name));

  /// A copy to push onto without changing this scope: names and what is
  /// known of their types.
  _Scope copy() => _Scope([..._names], {..._implicitTyped}, {..._types});

  /// A new scope with one more binder (for terms; does not mutate this one).
  _Scope child(String name, {IrTerm? type}) {
    final c = _Scope([..._names], {..._implicitTyped}, {..._types});
    final n = c.push(name);
    if (type != null) c.noteType(n, type);
    return c;
  }

  /// Like [child], but a ProofLang wildcard `_` that nothing references
  /// stays a Lean `_` (an unused pattern variable or λ binder) instead of
  /// becoming a fresh name, which Lean would flag as unused.
  _Scope childBinder(String name, {required bool referenced, IrTerm? type}) {
    if (name != '_' || referenced) return child(name, type: type);
    return _Scope([..._names, '_'], {..._implicitTyped}, {..._types});
  }
}
