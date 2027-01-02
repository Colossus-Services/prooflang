// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';
import '../std/prelude.dart';
import '../syntax/lexer.dart';
import 'lean_export.dart';

/// Why a declaration (or part of one) could not be imported. Reported, never
/// approximated (the same contract as the Lean generator).
@immutable
final class ImportProblem {
  final String declaration;
  final String message;

  const ImportProblem(this.declaration, this.message);

  @override
  String toString() => '$declaration: $message';
}

final class _Unsupported implements Exception {
  final String message;

  const _Unsupported(this.message);
}

/// The result of converting an export: the externs the theorems need, the
/// theorems (with proofs that cite the original Lean theorem), semantic
/// hashes, and what could not be converted.
final class ImportedModule {
  final String module;
  final List<IrExtern> externs;

  /// Lean definitions whose bodies convert faithfully (the others are
  /// imported as externs instead).
  final List<IrDefinition> definitions;
  final List<IrTheorem> theorems;
  final Map<ConstRef, String> hashes;
  final List<ImportProblem> problems;

  /// ProofLang declaration → the Lean declaration it was imported from.
  final Map<ConstRef, String> origins;

  /// Lean modules the proofs need (where the cited theorems live), written
  /// as `import lean …` so the generated Lean can see them.
  final List<String> leanImports;

  /// The externs and definitions of reducible Lean definitions
  /// (`@[reducible]`, an `abbrev`: `Set.Elem`; or `@[instance_reducible]`),
  /// which Lean's instance search sees through (since 0.125.0): the
  /// self-check takes such a synonym and its unfolding for one type where an
  /// order relation compares (`OrderTypeCheck`), and any other (`WithTop`)
  /// for another.
  final Set<ConstRef> reducible;

  /// The theorems and definitions printed with implicit arguments named
  /// (since 0.140.0), by name, each with the constants whose implicit
  /// arguments it names, or null for every constant's: what the elaborator
  /// would infer otherwise than Lean's term has it (`DFunLikeCoe{F :=
  /// MulEquiv(G, G), …}(inv(e), x)` at `e: MulAut(G)`). The self-check finds
  /// which (`checkDroppingMismatches`); none at first.
  final Map<String, Set<ConstRef>?> statedImplicits;

  ImportedModule({
    required this.module,
    required List<IrExtern> externs,
    List<IrDefinition> definitions = const [],
    required List<IrTheorem> theorems,
    required Map<ConstRef, String> hashes,
    required List<ImportProblem> problems,
    required Map<ConstRef, String> origins,
    List<String> leanImports = const [],
    Set<ConstRef> reducible = const {},
    Map<String, Set<ConstRef>?> statedImplicits = const {},
  }) : reducible = Set.unmodifiable(reducible),
       statedImplicits = Map.unmodifiable(statedImplicits),
       externs = List.unmodifiable(externs),
       definitions = List.unmodifiable(definitions),
       theorems = List.unmodifiable(theorems),
       hashes = Map.unmodifiable(hashes),
       problems = List.unmodifiable(problems),
       origins = Map.unmodifiable(origins),
       leanImports = List.unmodifiable(leanImports);

  /// This module with the externs named in [names] opaque: without their
  /// unfoldings (since 0.65.0). What a bulk import keeps of an extern whose
  /// unfolding does not read back: the extern itself still does, and no
  /// hash changes (an extern's hash leaves its unfolding out).
  ImportedModule withoutUnfoldings(Set<String> names) => ImportedModule(
    module: module,
    externs: [
      for (final e in externs)
        e.value != null && names.contains(e.ref.name) ? e.opaque : e,
    ],
    definitions: definitions,
    theorems: theorems,
    hashes: hashes,
    problems: problems,
    origins: origins,
    leanImports: leanImports,
    reducible: reducible,
    statedImplicits: statedImplicits,
  );

  /// This module's externs and definitions alone (since 0.149.0). None of them
  /// mentions a theorem, so each reads back here as it does beside them, in a
  /// fraction of the time: what a bulk import checks while it settles which
  /// externs keep their unfoldings.
  ImportedModule withoutTheorems() => ImportedModule(
    module: module,
    externs: externs,
    definitions: definitions,
    theorems: const [],
    hashes: hashes,
    problems: problems,
    origins: origins,
    leanImports: leanImports,
    reducible: reducible,
    statedImplicits: statedImplicits,
  );

  /// This module with the proofs named in [names] left to Lean in every
  /// unfolding that cites one (since 0.148.0): `_` in its place, a hole. What a
  /// bulk import keeps of an unfolding whose proof does not read back
  /// (`Over.post`'s `Over.post._proof_5`): which proof it is does not matter,
  /// and before, the whole unfolding went. The proofs' own externs go where
  /// nothing else mentions them. [names] are proofs' only
  /// ([proofExterns]): the elaborator refuses `_` for anything else. With
  /// [within] (since 0.149.0), only in the unfoldings of the externs it names:
  /// those whose use of a proof does not read back, where the proof does. A λ
  /// giving such a proof is one itself, of a `∀`, and is left whole (since
  /// 0.149.0): `_` stands for an argument, not for a λ's body.
  ///
  /// With [lawsOnly] (since 0.150.0), only the proofs that are arguments of the
  /// constant an unfolding applies, the laws of the structure it writes out: one
  /// inside its data may be of what is not known to be a proposition, where `_`
  /// is refused (`Sieve.functor`'s, of `S.arrows (f ≫ g)`).
  ImportedModule leavingProofs(
    Set<String> names, {
    Set<String>? within,
    bool lawsOnly = false,
  }) {
    bool isLeft(IrTerm t) {
      if (t is IrLam) return isLeft(t.body);
      final (head, _) = appSpine(t);
      return head is IrConst &&
          head.ref.module == module &&
          names.contains(head.ref.name);
    }

    IrTerm withoutProofs(IrTerm value) {
      if (!lawsOnly) {
        return transformTerm(
          value,
          (t, _) => isLeft(t) ? const IrHole() : null,
        );
      }
      final (head, args) = appSpine(value);
      return mkApps(head, [
        for (final a in args) isLeft(a) ? const IrHole() : a,
      ]);
    }

    final withHoles = [
      for (final e in externs)
        if (e.value case final value?
            when within == null || within.contains(e.ref.name))
          e.withValue(withoutProofs(value))
        else
          e,
    ];
    final mentioned = {
      for (final e in withHoles) ...{
        for (final p in e.params) ...referencedConstants(p.binder.type),
        ...referencedConstants(e.type),
        if (e.value case final value?) ...referencedConstants(value),
      },
      for (final d in definitions) ...{
        for (final p in d.params) ...referencedConstants(p.binder.type),
        ...referencedConstants(d.type),
        ...referencedConstants(d.value),
      },
      for (final t in theorems) ...{
        for (final p in t.context) ...referencedConstants(p.binder.type),
        ...referencedConstants(t.statement),
      },
    };
    return ImportedModule(
      module: module,
      externs: [
        for (final e in withHoles)
          if (!names.contains(e.ref.name) ||
              mentioned.contains(e.ref) ||
              origins.containsKey(e.ref))
            e,
      ],
      definitions: definitions,
      theorems: theorems,
      hashes: hashes,
      problems: problems,
      origins: origins,
      leanImports: leanImports,
      reducible: reducible,
      statedImplicits: statedImplicits,
    );
  }

  /// The names of the externs that are proofs Lean abstracted from a
  /// definition's body (`Over.post._proof_5`), which [leavingProofs] may
  /// leave out (since 0.148.0).
  Set<String> get proofExterns => {
    for (final e in externs)
      if (e.leanName.contains('._proof_')) e.ref.name,
  };

  /// This module with [stated] as its [statedImplicits] and, when [only] is
  /// given, no theorem but those it names (since 0.140.0): the self-check
  /// tries the forms of a few theorems without reading the others again.
  ImportedModule statingImplicits(
    Map<String, Set<ConstRef>?> stated, {
    Set<String>? only,
  }) => ImportedModule(
    module: module,
    externs: externs,
    definitions: definitions,
    theorems: [
      for (final t in theorems)
        if (only == null || only.contains(t.ref.name)) t,
    ],
    hashes: hashes,
    problems: problems,
    origins: origins,
    leanImports: leanImports,
    reducible: reducible,
    statedImplicits: stated,
  );

  /// This module without the declarations named in [drop] and, transitively,
  /// every declaration that mentions one of them; each declaration of
  /// [drop] is reported with [reason], each dependent with the one it
  /// depends on (since 0.61.0; [reason] too before, which was not its
  /// own). For bulk imports (`--all`), where one declaration the
  /// self-check rejects should not sink the rest.
  ImportedModule without(Set<String> drop, String reason) {
    final removed = <ConstRef>{};
    // A dependent → the removed declaration it mentions, for its report.
    final dependsOn = <ConstRef, ConstRef>{};
    Set<ConstRef> mentions(IrDecl d) => switch (d) {
      // Not its projection clause's constructor (since 0.85.0): like an
      // unfolding, the clause is no dependency (below).
      IrExtern(:final params, :final type) => {
        for (final p in params) ...referencedConstants(p.binder.type),
        ...referencedConstants(type),
      },
      IrDefinition(:final params, :final type, :final value) => {
        for (final p in params) ...referencedConstants(p.binder.type),
        ...referencedConstants(type),
        ...referencedConstants(value),
      },
      IrTheorem(:final context, :final statement) => {
        for (final p in context) ...referencedConstants(p.binder.type),
        ...referencedConstants(statement),
      },
      _ => const {},
    };
    final all = <IrDecl>[...externs, ...definitions, ...theorems];
    for (final d in all) {
      if (drop.contains(d.ref.name)) removed.add(d.ref);
    }
    // What the definitions and theorems need, unfoldings aside: what they
    // mention, and what a needed extern's own signature mentions, in turn.
    // An extern not needed is there for an unfolding only (an equivalence
    // written out's auxiliary proofs, since 0.100.0, one of whose types may
    // mention another), and is removed unreported, as the unfolding is
    // (below): nothing that was asked for goes with it.
    // An extern that is a requested declaration (a definition imported as
    // one: it has an origin) is needed too, whatever mentions it.
    final externByRef = {for (final e in externs) e.ref: e};
    final needed = <ConstRef>{};
    final pending = [
      for (final d in [...definitions, ...theorems]) ...mentions(d),
      for (final e in externs)
        if (origins.containsKey(e.ref)) e.ref,
    ];
    while (pending.isNotEmpty) {
      final r = pending.removeLast();
      if (!needed.add(r)) continue;
      if (externByRef[r] case final e?) pending.addAll(mentions(e));
    }
    // Propagate to dependents until nothing changes.
    var changed = true;
    while (changed) {
      changed = false;
      for (final d in all) {
        if (removed.contains(d.ref)) continue;
        final cause = mentions(d).where(removed.contains).firstOrNull;
        if (cause != null) {
          removed.add(d.ref);
          dependsOn[d.ref] = cause;
          changed = true;
        }
      }
    }
    return ImportedModule(
      module: module,
      externs: [
        for (final e in externs)
          if (!removed.contains(e.ref))
            // An unfolding is no dependency (the extern reads without it):
            // one mentioning a removed declaration is dropped, keeping the
            // extern, opaque (since 0.65.0).
            switch (e.value) {
              final v? when referencedConstants(v).any(removed.contains) =>
                e.opaque,
              _ => e,
            }.withoutProjectionAt(removed),
      ],
      definitions: [
        for (final d in definitions)
          if (!removed.contains(d.ref)) d,
      ],
      theorems: [
        for (final t in theorems)
          if (!removed.contains(t.ref)) t,
      ],
      hashes: hashes,
      problems: [
        ...problems,
        for (final r in removed)
          if (needed.contains(r) || !externByRef.containsKey(r))
            ImportProblem(origins[r] ?? r.name, switch (dependsOn[r]) {
              final cause? =>
                'it depends on ${origins[cause] ?? cause.name}, which was '
                    'not imported',
              null => reason,
            }),
      ],
      origins: {
        for (final MapEntry(:key, :value) in origins.entries)
          if (!removed.contains(key)) key: value,
      },
      leanImports: leanImports,
      reducible: reducible.difference(removed),
      statedImplicits: statedImplicits,
    );
  }
}

/// Converts Lean declarations (as exported) to ProofLang IR
/// (`doc/lean_backend.md` §6: fidelity level 3 for statements; proofs cite
/// the original Lean theorem, so Lean itself confirms the statement).
///
/// Binders correspond one-for-one — each Lean `∀`/`λ` becomes one IR binder
/// (telescope entry, quantifier, λ or Π) — so de Bruijn indices carry over
/// unchanged. The one exception is a non-dependent proposition `P → Q`,
/// which is an IR implication without a binder: its body is shifted down.
final class LeanToIr {
  final LeanExport export;

  /// The ProofLang module the declarations are imported into.
  final String module;

  /// Lean names of constants that already *are* ProofLang declarations —
  /// a project's own, when offline verification converts its generated
  /// theorems back (`lib/src/kernel/statement_link.dart`): they become
  /// references to those declarations, not externs. [knownHash] gives
  /// their semantic hashes, [knownInstancePositions] which of their
  /// parameters are instances.
  final Map<String, ConstRef> knownConstants;
  final String? Function(ConstRef ref)? knownHash;
  final List<bool> Function(ConstRef ref)? knownInstancePositions;

  /// A known constant's full type (parameters as Π), for deciding which
  /// terms are propositions.
  final IrTerm? Function(ConstRef ref)? knownType;

  /// For a definition being converted back: how many parameters ProofLang
  /// declared (null: every leading λ is a parameter, as for imports).
  final int? Function(String leanName)? definitionArity;

  /// The projection functions of known structures, by Lean name
  /// (`Ns.Point.x`): the structure, the field, and the structure's number
  /// of parameters. `S.f params… t` converts to the field access `t.f`, as
  /// ProofLang elaborates it (offline verification links statements and
  /// definitions over a project's structures this way).
  final Map<String, (ConstRef, String, int)> knownProjections;

  /// The fields of known structures without parents, in order, by Lean
  /// name: a kernel projection `Proj S i t` converts to `t.f` with f the
  /// i-th field. (With parents, Lean's field numbering differs.)
  final Map<String, (ConstRef, List<String>)> knownStructureFields;

  /// The parent projections of known structures, by Lean name
  /// (`Ns.Ext.toBase`): the child structure and its number of parameters.
  /// Lean reaches an inherited field through them (`Base.x (Ext.toBase
  /// e)`); ProofLang flattens it (`e.x` on `Ext`), so a field access
  /// through such a chain converts to the access on the outermost child.
  final Map<String, (ConstRef, int)> knownParentProjections;

  /// For [knownConstants] that are polymorphic library constants of an
  /// extern (since 0.36.0: `SupSet.sSup` of `extern Sup(S: Set(ℝ)) → ℝ =
  /// sSup`), by Lean name: the leading arguments Lean's term has that the
  /// extern does not, each a constant (`Real`, `Real.instSupSet`). A term
  /// with other ones (another type, an instance built inline) is another
  /// statement, and does not convert.
  final Map<String, List<String>> knownImplicitArguments;

  /// Whether a theorem's implicit parameters (`{n : ℕ}`) stay implicit in
  /// its context, as ProofLang declared them (since 0.48.0). Offline
  /// verification needs it: a converted statement must hash as its
  /// ProofLang theorem, and the hash includes binder infos. Imports leave
  /// it off: an imported theorem takes every parameter explicitly.
  final bool keepImplicitTheoremBinders;

  /// Whether an operator may state a local instance that Lean's search would
  /// find or that has no other spelling, as imports do: `\` at a local
  /// `SDiff` as the extern `SDiff.sdiff` (since 0.126.0,
  /// [_sdiffAtInstance]), since 0.129.0 `≤`, `<`, `max` and `min` in a
  /// definition's body ([_bodyStatesInstance]), and since 0.139.0 the
  /// arithmetic operators and numerals ([_operatorAtInstance]). Offline
  /// verification turns it off: it converts Lean's terms back to compare
  /// their hashes with the ProofLang declarations', whose author may have
  /// written the plain operator. Stated, a correct one would hash otherwise
  /// and be reported as another statement; refused, it is linked by source,
  /// as before.
  final bool stateLocalInstances;

  /// Whether `≤`, `max` and `min` at a set's or a finite set's own instance
  /// are read as `⊆`, `∪` and `∩` (since 0.131.0; always before). Offline
  /// verification also converts with it off, to learn whether the source may
  /// have written the term as `s ≤ t`: read as any order is, stated or
  /// refused where another instance in scope may provide it
  /// ([_operatorInstanceMissed]).
  final bool readSetOperators;

  /// Projection functions by Lean name (since 0.85.0), beside the
  /// exporter's marks (`LeanDecl.projection`), which a certificate's
  /// constants lack: offline verification gives its project's projection
  /// externs (`PLift.down` → `PLift.up`, field 0), so a certified statement
  /// holding one at its constructor converts with the clause and hashes as
  /// the elaborator hashed its ProofLang statement, as the field.
  final Map<String, ({String constructor, int params, int field})>
  knownLeanProjections;

  /// The universe parameters the project's externs declare, by Lean name
  /// (since 0.142.0), for offline verification: an extern made here then
  /// declares just those, each of its uses stating every level, whatever the
  /// source leaves out. Null for an import, which decides itself
  /// ([_statedLevelParams]).
  final Map<String, List<String>>? knownLevelParams;

  LeanToIr(
    this.export, {
    required this.module,
    this.knownLevelParams,
    this.knownConstants = const {},
    this.knownHash,
    this.knownInstancePositions,
    this.knownType,
    this.definitionArity,
    this.knownProjections = const {},
    this.knownStructureFields = const {},
    this.knownParentProjections = const {},
    this.knownImplicitArguments = const {},
    this.keepImplicitTheoremBinders = false,
    this.stateLocalInstances = true,
    this.readSetOperators = true,
    this.opaqueDefinitions = const {},
    this.knownLeanProjections = const {},
  });

  /// [lean]'s projection: the exporter's mark, else [knownLeanProjections]
  /// (offline verification's, whose certificate constants carry none).
  /// One source for both its users: [_extern], which records the
  /// projection externs the hasher looks up ([_projectionExterns]), and
  /// [_projection], which states the clause; read apart, they could
  /// disagree, and a hash would reduce a redex the printed module does
  /// not.
  ({String constructor, int params, int field})? _leanProjection(String lean) =>
      export.constants[lean]?.projection ?? knownLeanProjections[lean];

  /// Lean definitions to import as externs (their signatures only), not as
  /// definitions (since 0.82.0): those whose converted body the self-check
  /// rejected in a bulk import (`checkDroppingMismatches`), kept as a body
  /// that does not convert is. `Function.update`, whose body converts since
  /// eliminators do (`Eq.ndrec`) but whose instance search, at a local
  /// family `DecidableEq(α)`, the checker does not do.
  final Set<String> opaqueDefinitions;

  final List<IrExtern> _externs = [];

  /// [_externs] by reference (since 0.85.0), kept with it ([_extern] adds,
  /// [_removeExternsFrom] removes): the hasher's projection lookups
  /// ([_projectionInfo]) find an extern at every application headed by a
  /// projection function, too often to scan the list.
  final Map<ConstRef, IrExtern> _externByRef = {};
  final Map<String, ConstRef> _externByLean = {};
  final Map<ConstRef, String> _hashes = {};
  final Set<String> _usedNames = {};

  late final SemanticHasher _hasher = SemanticHasher(
    (ref) => ref.isStd
        ? 'std:${ref.name}'
        : _hashes[ref] ?? knownHash?.call(ref) ?? _hashes[ref]!,
    // A projection at its constructor hashes as its field (since 0.85.0),
    // as the elaborator's hash has it once the extern states its clause.
    projectionOf: _projectionInfo,
  );

  /// The semantic hash of [decl], whose constants [convert] made or knew. For
  /// offline verification, which changes a converted declaration before it
  /// compares it (since 0.142.0).
  String hashDecl(IrDecl decl) => _hasher.hashDecl(decl);

  /// [ref]'s projection as the hasher reads it: what [_projection] would
  /// state for its extern now. A term holding a projection's redex holds
  /// its constructor, whose extern converting the term created, so the
  /// clause [convert] finally states is the one hashed here. Only the
  /// externs of Lean projection functions are searched for.
  ProjectionInfo? _projectionInfo(ConstRef ref) {
    if (!_projectionExterns.contains(ref)) return null;
    final e = _externByRef[ref];
    final p = e == null ? null : _projection(e);
    if (e == null || p == null) return null;
    return (
      constructor: p.constructor,
      params: p.structureParams(e.params.length),
      field: p.field,
    );
  }

  /// The externs of Lean projection functions (`LeanDecl.projection`): the
  /// only ones [_projectionInfo] looks up, so the hasher's lookup at every
  /// other application is a set test.
  final Set<ConstRef> _projectionExterns = {};

  /// Lean name → std entry, for the std constants that take no implicit
  /// arguments (those map one-to-one; others are imported as externs).
  static final Map<String, StdEntry> _stdByLean = {
    for (final e in Prelude.entries)
      if (e.type is! IrPi ||
          (e.type as IrPi).binder.info == BinderInfo.explicit)
        _leanCoreName(e.leanName): e,
  };

  /// Prelude Lean names use Mathlib notation for the number types; the
  /// exported `Expr`s use the constants behind it.
  static String _leanCoreName(String leanName) =>
      StdEntry.leanConstantOf(leanName);

  /// Externs used as the class of an instance parameter: printed as
  /// `extern class`, so ProofLang treats their binders as instances.
  final Set<ConstRef> _classExterns = {};

  /// Lean name → the ProofLang definition imported from it, so statements
  /// that mention an imported definition refer to it, not to an extern.
  final Map<String, ConstRef> _definitionByLean = {};

  /// The Lean names of the module's own definitions that its own instances
  /// are keyed on (since 0.112.0), and those they unfold to. An instance
  /// here is a global constant of the export's module
  /// ([LeanDecl.instanceReducible]) whose declared type concludes in a
  /// class ([_exportedClasses]; not `Nat.add`, instance-reducible too). It
  /// is keyed on what that conclusion mentions and, since 0.129.0, its
  /// instance hypotheses (not its other ones), followed through reducible
  /// definitions' values, as search unfolds them
  /// (`Complementeds.instBoundedOrder : BoundedOrder (Complementeds α)`,
  /// `Complementeds α := {a // IsComplemented a}`: `IsComplemented`).
  /// Closed over the module's own definitions a keyed one's value mentions,
  /// so each keyed one unfolds to externs only: an unfolding mentioning a
  /// ProofLang definition is not given ([_convertedUnfolding]), and the
  /// extern would be opaque where the definition was checked.
  ///
  /// [convert] imports them as externs, the Lean constants themselves, with
  /// their unfoldings, as it does a reducible definition: a ProofLang
  /// definition would generate a `def` of its own, another constant, at
  /// whose types Lean's search finds none of those instances (Lean confirms:
  /// `Bot {a // Imported.IsComplemented a}` fails), though the checker,
  /// reading the copy as its original, accepts the statements.
  Set<String> _instanceKeyedDefinitions() {
    final declarations = {
      for (final d in export.declarations)
        if (d.kind == 'definition') d.name: d,
    };
    if (declarations.isEmpty) return const {};
    final keyed = <String>{};
    final seen = <String>{};
    void visit(LeanExpr e) {
      for (final n in _leanConstantNames(e)) {
        if (!seen.add(n)) continue;
        if (declarations.containsKey(n)) keyed.add(n);
        // Through a reducible definition, which instance search unfolds.
        final c = declarations[n] ?? export.constants[n];
        if (c != null && c.reducible && c.value != null) visit(c.value!);
      }
    }

    for (final c in [...export.declarations, ...export.constants.values]) {
      if (!c.instanceReducible || c.module != export.module) continue;
      // The conclusion, past the binders: what search keys it on.
      var conclusion = c.type;
      while (conclusion is LeanPi) {
        conclusion = conclusion.body;
      }
      if (!_isClassApplied(conclusion)) continue;
      visit(conclusion);
      // And its instance hypotheses (since 0.129.0), which search must find
      // in turn: `SuccOrder (WithTop α)` needs `[∀ a, Decidable (succ a =
      // a)]`, and a theorem's own such binder, about the copy `Imported.succ`,
      // is none.
      for (var t = c.type; t is LeanPi; t = t.body) {
        if (t.info == LeanBinderInfo.instImplicit) visit(t.type);
      }
    }
    // An abbreviation of a class at the module's own terms (since 0.148.0):
    // `HomologicalComplex.HasHomology K i` is `(K.sc i).HasHomology`, and `K.sc
    // i` is `(shortComplexFunctor C c i).obj K`. A local instance of it is one
    // at that functor, not at a copy of it. Or of a family of them (since
    // 0.153.0): `GradedObject.HasMap X p` is `∀ j, HasCoproduct (X.mapObjFun p
    // j)`.
    for (final c in declarations.values) {
      final value = c.value;
      if (!c.reducible || value == null) continue;
      var body = value;
      while (body is LeanLam) {
        body = body.body;
      }
      final isFamily = body is LeanPi;
      while (body is LeanPi) {
        body = body.body;
      }
      if (isFamily
          ? _isClassApplied(body)
          : switch (_leanSpine(body).$1) {
              LeanConst(:final name) => _exportedClasses.contains(name),
              _ => false,
            }) {
        visit(body);
      }
    }
    keyed.addAll(_definitionsUsedAsInstances(declarations));
    // Closed over the own definitions a keyed one's value mentions.
    final work = [...keyed];
    while (work.isNotEmpty) {
      final value = declarations[work.removeLast()]?.value;
      if (value == null) continue;
      for (final n in _leanConstantNames(value)) {
        if (declarations.containsKey(n) && keyed.add(n)) work.add(n);
      }
    }
    return keyed;
  }

  /// Whether [type] is a class ([_exportedClasses]) applied, or an
  /// abbreviation of one (since 0.152.0): `FunLike (PMF α) α ℝ≥0∞`, which is
  /// `DFunLike (PMF α) α fun _ => ℝ≥0∞`, where no declaration of the export
  /// takes a `[FunLike …]`. For [_instanceKeyedDefinitions].
  bool _isClassApplied(LeanExpr type) {
    var head = _leanSpine(type).$1;
    // An abbreviation of an abbreviation, and so on; never the same twice.
    final seen = <String>{};
    while (head is LeanConst && seen.add(head.name)) {
      if (_exportedClasses.contains(head.name)) return true;
      final constant = export.constants[head.name];
      var value = constant?.value;
      if (value == null || !constant!.reducible) return false;
      while (value is LeanLam) {
        value = value.body;
      }
      head = _leanSpine(value!).$1;
    }
    return false;
  }

  /// The Lean names of those of [declarations], the module's own definitions
  /// by name, that a theorem's statement gives as an instance argument
  /// (since 0.133.0: `Filter.lawfulMonad : @LawfulMonad Filter Filter.monad`,
  /// `Filter.monad` being `@[instance_reducible]`). Lean compares instance
  /// arguments unfolding only such definitions, so a copy, `Imported.monad`,
  /// an ordinary `def`, does not match the original there, though the two
  /// are equal. Only those not registered as instances: a registered one is
  /// left to Lean's search, which finds the original, and stays a checked
  /// definition. For [_instanceKeyedDefinitions].
  Set<String> _definitionsUsedAsInstances(Map<String, LeanDecl> declarations) {
    final used = <String>{};
    // Shared subterms are visited once.
    final visited = Set<LeanExpr>.identity();
    void visit(LeanExpr e) {
      if (!visited.add(e)) return;
      switch (e) {
        case LeanApp():
          final (head, args) = _leanSpine(e);
          visit(head);
          var type = head is LeanConst
              ? (declarations[head.name] ?? export.constants[head.name])?.type
              : null;
          for (final a in args) {
            visit(a);
            if (type is! LeanPi) continue;
            final (instance, _) = _leanSpine(a);
            if (type.info == LeanBinderInfo.instImplicit &&
                instance is LeanConst) {
              final definition = declarations[instance.name];
              if (definition != null &&
                  definition.instanceReducible &&
                  definition.unregisteredInstance) {
                used.add(instance.name);
              }
            }
            type = type.body;
          }
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          visit(type);
          visit(body);
        case LeanLet(:final type, :final value, :final body):
          visit(type);
          visit(value);
          visit(body);
        case LeanProj(:final target):
          visit(target);
        default:
      }
    }

    for (final d in export.declarations) {
      if (d.kind == 'theorem') visit(d.type);
    }
    return used;
  }

  /// The module's definitions, each after those its type and its body mention
  /// (since 0.146.0), and otherwise in the export's order. For [convert].
  ///
  /// A definition mentioned before its turn is made an extern, as any other
  /// constant is, and then imported as a definition too: two names for one
  /// Lean constant (`limit` and `CategoryTheoryLimitsLimit`), which nothing
  /// here sees as equal, so what mentions both does not read back.
  List<LeanDecl> _definitionsInOrder() {
    final definitions = {
      for (final d in export.declarations)
        if (d.kind == 'definition') d.name: d,
    };
    final placed = <String>{};
    final ordered = <LeanDecl>[];
    void place(LeanDecl d) {
      if (!placed.add(d.name)) return;
      for (final e in [d.type, ?d.value]) {
        for (final name in _leanConstantNames(e)) {
          if (definitions[name] case final mentioned?) place(mentioned);
        }
      }
      ordered.add(d);
    }

    definitions.values.forEach(place);
    return ordered;
  }

  ImportedModule convert() {
    final definitions = <IrDefinition>[];
    final theorems = <IrTheorem>[];
    final problems = <ImportProblem>[];
    final origins = <ConstRef, String>{};
    final leanImports = <String>{};
    final instanceKeyed = _instanceKeyedDefinitions();
    // Definitions first: theorems may mention them.
    for (final d in _definitionsInOrder()) {
      if (_stdByLean[d.name] case final std?) {
        // Already in the prelude (statements map it there): nothing to
        // declare, and an extern of it would be a second spelling.
        problems.add(
          ImportProblem(
            d.name,
            "provided by the prelude as '${std.ref.name}'; not redeclared",
          ),
        );
        continue;
      }
      try {
        // A reducible definition (`abbrev Perm α := Equiv α α`) stays the
        // Lean constant, as an extern whose unfolding is its body (since
        // 0.65.0): instance search sees through it, which the `def` a
        // ProofLang definition generates would hide (`DFunLike (Perm α) …`
        // has no instance then).
        // Unless its type mentions an imported definition: it stays one,
        // its body checked. That was required until 0.84.0 (every extern
        // was declared first); it is kept since a definition that checks
        // is worth more than an extern, and making these abbrevs externs
        // is a separate change, unmeasured on the suite.
        // So is one the self-check rejected ([opaqueDefinitions]), whatever
        // its type mentions (since 0.84.0: `Relation.SymmGen.decidableRel :
        // DecidableRel (SymmGen r)`): the printer declares each extern after
        // the definitions it mentions ([ImportPrinter.declarationOrder]).
        // So is one the module's own instances are keyed on (since 0.112.0,
        // [_instanceKeyedDefinitions]: `IsComplemented`, under
        // `Complementeds.instBoundedOrder : BoundedOrder (Complementeds α)`):
        // the reprint's copy would be another constant, at whose types
        // Lean's search finds none of them.
        // So is one whose uses must state its levels (since 0.142.0,
        // [_statedLevelParams]: `Cardinal.aleph0.{u} : Cardinal.{u}`), which
        // only an extern declares; since 0.147.0 also where only some use
        // must ([_usedUnfixedResolved]: `Function.Surjective Ordinal.pred`).
        // So is an irreducible one (since 0.149.0,
        // `Algebra.TensorProduct.mul`): Lean does not unfold the constant, so
        // it took no theorem about a copy for the one about the constant.
        // So is an abbreviation of a class that some binder takes an instance
        // of (since 0.150.0): `[P.RespectsIso]`, `RespectsIso P` being
        // `P.Respects (isomorphisms C)`. Only an `extern class` is read as a
        // class, and Lean's search does not see through a definition.
        // So are two whose copy would read back but not serve ([_keptAsLeans]).
        // So is one with an `inferInstance` in its body, as before its uses
        // were read through (0.159.0): a copy states the instance it stands for
        // beside others left to search, and a body with any of these is not
        // unfolded (`LaxBraidedFunctor.toLaxMonoidalFunctor`, whose functor is
        // the one given).
        final asExtern =
            d.irreducible ||
            _keptAsLeans.contains(d.name) ||
            (d.value != null &&
                _leanConstantNames(d.value!).contains('inferInstance')) ||
            _instanceClassesResolved.contains(d.name) ||
            opaqueDefinitions.contains(d.name) ||
            instanceKeyed.contains(d.name) ||
            (knownLevelParams == null &&
                (_statedLevelParams(d).isNotEmpty ||
                    _usedUnfixedResolved.contains(d.name))) ||
            (d.reducible &&
                !_leanConstantNames(d.type).any(
                  // A keyed definition counts as the definition it was
                  // (since 0.112.0): an abbrev whose type mentions it stays
                  // a definition, as before.
                  (n) =>
                      _definitionByLean.containsKey(n) ||
                      instanceKeyed.contains(n),
                ));
        final def = asExtern ? null : _definition(d);
        if (def != null) {
          definitions.add(def);
          _definitionParams[def.ref] = def.params;
          _definitionTypes[def.ref] = def.type;
          origins[def.ref] = d.name;
          _hashes[def.ref] = _hasher.hashDecl(def);
          _definitionByLean[d.name] = def.ref;
        } else {
          // Not convertible: still importable as an extern, so statements
          // using it can be imported.
          final ref = _extern(d.name, decl: d);
          origins[ref] = d.name;
        }
      } on _Unsupported catch (e) {
        problems.add(ImportProblem(d.name, e.message));
      }
    }
    for (final d in export.declarations) {
      if (d.kind == 'definition') continue;
      if (d.kind != 'theorem') {
        problems.add(
          ImportProblem(
            d.name,
            'only theorems and definitions are imported (this is a '
            '${d.kind})',
          ),
        );
        continue;
      }
      try {
        final t = _theorem(d);
        theorems.add(t);
        origins[t.ref] = d.name;
        if (d.module case final m?) leanImports.add(m);
        _hashes[t.ref] = _hasher.hashDecl(t);
      } on _Unsupported catch (e) {
        problems.add(ImportProblem(d.name, e.message));
      }
    }
    // After everything else: an unfolding mentions only what the
    // declarations already need. Since 0.100.0 a structure written out may
    // add externs ([_convertingStructureLiteral]), whose own unfoldings are
    // computed in turn (`Function.RightInverse`'s, through which the
    // `Equiv.symm` literal's proofs check), until none is added. It ends:
    // only a literal adds a declaration with an unfolding of its own (any
    // unfolding may add an inductive type, which has none), and each Lean
    // constant is added once.
    final unfoldings = <ConstRef, IrTerm>{};
    for (var done = 0; done < _externs.length;) {
      final added = _externs.sublist(done);
      done = _externs.length;
      for (final e in added) {
        if (_unfolding(e) case final unfolding?) unfoldings[e.ref] = unfolding;
      }
    }
    final projections = <ConstRef, IrExternProjection>{
      for (final e in _externs) e.ref: ?_projection(e),
    };
    return ImportedModule(
      module: module,
      externs: _declarationOrder([
        for (final e in _externs)
          _classExterns.contains(e.ref) ||
                  unfoldings.containsKey(e.ref) ||
                  projections.containsKey(e.ref)
              ? IrExtern(
                  e.ref,
                  params: e.params,
                  type: e.type,
                  leanName: e.leanName,
                  leanModule: e.leanModule,
                  isClass: _classExterns.contains(e.ref),
                  value: unfoldings[e.ref],
                  projection: projections[e.ref],
                  levelParams: e.levelParams,
                  span: e.span,
                )
              : e,
      ]),
      definitions: definitions,
      theorems: theorems,
      hashes: _hashes,
      problems: problems,
      origins: origins,
      leanImports: leanImports.toList()..sort(),
      reducible: {
        for (final MapEntry(key: name, value: ref) in [
          ..._externByLean.entries,
          ..._definitionByLean.entries,
        ])
          if (_seenThrough(name)) ref,
      },
    );
  }

  // ===================================================================
  // Names
  // ===================================================================

  /// A valid, readable ProofLang name for a Lean binder name: Lean's
  /// hygienic names (`a._@._internal._hyg.0`) and anything that is not a
  /// ProofLang identifier become `x`. Uniqueness is handled by [_Scope].
  static String _binderName(String lean) {
    if (lean.contains('._@.') || lean.contains('_hyg') || lean.contains('.')) {
      return 'x';
    }
    return isProofLangIdentifier(lean) ? lean : 'x';
  }

  /// A ProofLang declaration name for a Lean constant: `Nat.Prime` →
  /// `NatPrime`, `Nat.exists_infinite_primes` → `exists_infinite_primes`
  /// for theorems (their namespace is the module's), unique in the module.
  String _declName(String lean, {required bool keepNamespace}) {
    final parts = lean.split('.');
    String base;
    if (keepNamespace) {
      base = [
        parts.first,
        for (final p in parts.skip(1))
          p.isEmpty ? p : p[0].toUpperCase() + p.substring(1),
      ].join();
      // A constant named like a prelude one it is not (since 0.131.0):
      // Mathlib's general `Prime` beside `Nat.Prime`, which the prelude
      // calls `Prime`, or the bare `nhds` of `pure ≤ nhds`, which stays an
      // extern. Its name would shadow the prelude's in every statement of
      // the module (`Prime(p) ↔ Prime(p)`), and the self-check refused them
      // all: `rootPrime`, `rootNhds`.
      if (Prelude.provides(base) || Prelude.instanceForms.containsKey(base)) {
        base = 'root${base[0].toUpperCase()}${base.substring(1)}';
      }
    } else {
      base = parts.last;
      // A theorem named like a prelude constant (`Monotone.max`) would
      // shadow it in its own statement (`max(f(x), g(x))` would then be
      // the theorem): it keeps its namespace, `Monotone_max` (since
      // 0.60.0). So does one named like an operator's form at an instance
      // (`LT.lt.le` would shadow `le{x}(a, b)`; since 0.75.0).
      if (parts.length > 1 &&
          (Prelude.provides(base) || Prelude.instanceForms.containsKey(base))) {
        base = '${parts[parts.length - 2]}_$base';
      }
    }
    if (!isProofLangIdentifier(base)) base = 'lean_${_usedNames.length}';
    // A disambiguating number goes before trailing primes, which must end
    // an identifier: `of_comp_iff'` → `of_comp_iff_2'`.
    final stem = base.replaceAll(RegExp(r"'+$"), '');
    final primes = base.substring(stem.length);
    var name = base;
    var i = 2;
    while (_usedNames.contains(name)) {
      name = '${stem}_${i++}$primes';
    }
    _usedNames.add(name);
    return name;
  }

  // ===================================================================
  // Declarations
  // ===================================================================

  /// The prelude classes that provide no operator ProofLang spells (a
  /// topology, finiteness, decidable equality): an instance of one beside
  /// an operator's never makes the operator ambiguous. For
  /// [_refuseOperatorInstance].
  static const _operatorFreeClasses = {
    'TopologicalSpace',
    'Fintype',
    'DecidableEq',
  };

  /// The prelude order classes: what may provide `≤`, `<`. `LE` and `LT`
  /// since 0.75.0, when they joined the prelude (as externs before, any
  /// class outside the prelude counted).
  static const _orderClasses = {
    'LE',
    'LT',
    'Preorder',
    'PartialOrder',
    'LinearOrder',
  };

  /// What may provide `≤` (and `≥`): [_orderClasses] but `LT`.
  static const _leProviders = {'LE', 'Preorder', 'PartialOrder', 'LinearOrder'};

  /// What may provide `<` (and `>`): [_orderClasses] but `LE`.
  static const _ltProviders = {'LT', 'Preorder', 'PartialOrder', 'LinearOrder'};

  /// The prelude classes that may provide `max` and `min` (Mathlib's `⊔`
  /// and `⊓`), since 0.75.0, when `Max` and `Min` joined the prelude.
  static const _latticeClasses = {'Max', 'Min', 'LinearOrder'};

  /// The prelude classes that may provide `\` (since 0.126.0): none, so
  /// `symmDiff_def`'s `[Max α]` does not compete with its `[SDiff α]`. A
  /// class outside the prelude still counts.
  static const _sdiffProviders = <String>{};

  /// The prelude additive classes: what may provide `+`, `-`, `0`.
  static const _additiveClasses = {
    'AddMonoid',
    'AddCommMonoid',
    'AddGroup',
    'AddCommGroup',
    'Ring',
    'CommRing',
    'Field',
  };

  /// The prelude multiplicative classes: what may provide `*`, `/`, `^`,
  /// `∣`, `1`.
  static const _multiplicativeClasses = {
    'Monoid',
    'CommMonoid',
    'Group',
    'CommGroup',
    'Ring',
    'CommRing',
    'Field',
  };

  /// The classes of one operator, none of them the prelude's, with the
  /// prelude classes that may provide each (since 0.139.0): `Inv(G)` beside
  /// `[g₁ g₂ : Group G]`, where `inv(a)` does not say which. For
  /// [_externInstanceMissed].
  static const _operatorClassProviders = {
    'Add': _additiveClasses,
    'Sub': _additiveClasses,
    'Neg': _additiveClasses,
    'Zero': _additiveClasses,
    'Mul': _multiplicativeClasses,
    'Div': _multiplicativeClasses,
    'Inv': _multiplicativeClasses,
    'One': _multiplicativeClasses,
  };

  /// Mathlib's additive classes beside the prelude's own whose parents are all
  /// additive (since 0.148.0): an instance of one gives no `1`, `*`, `/` or
  /// `⁻¹`. For [_externInstanceMissed], which otherwise takes any class it
  /// does not know for a possible provider.
  static const _additiveSemigroups = {
    'AddSemigroup',
    'AddCommSemigroup',
    'AddLeftCancelSemigroup',
    'AddRightCancelSemigroup',
    'AddLeftCancelMonoid',
    'AddRightCancelMonoid',
    'AddCancelMonoid',
    'AddCancelCommMonoid',
  };

  /// Whether the Lean term [e] (under [s]) mentions a bound variable that is
  /// neither a type (its type a sort, or a family of them: `β : ι → Type`)
  /// nor an instance ([_isInstanceLike]): an instance argument built from
  /// the declaration's other arguments (`(lift f inj).toLT`, or an explicit
  /// `(x : C α)` of a class not known as one, since 0.57.0). An index
  /// applied to an instance
  /// binder (`inst i`, of `[inst : ∀ i, LE (β i)]`) is the instance search
  /// finds too, and so is an instance at a type family applied to bound
  /// variables (`Set.instMembership (β i)`, since 0.96.0). For
  /// [_refuseOperatorInstance].
  bool _builtFromArguments(LeanExpr e, _Scope s) {
    // Whether an instance family [e] does not use is in scope
    // ([_unusedInstanceFamily]), resolved at the first type family applied
    // to bound variables, the only case that asks.
    bool? competingFamilyResolved;
    bool go(LeanExpr x, int depth) {
      switch (x) {
        case LeanBVar(:final index):
          if (index < depth) return false;
          if (_isInstanceLike(index - depth, s)) return false;
          return !_endsInSort(s.typeOf(index - depth));
        case LeanApp():
          final (head, args) = _leanSpine(x);
          // An instance binder applied to indices: each must be a bound
          // variable (of the instance term or the declaration).
          if (head is LeanBVar &&
              head.index >= depth &&
              _isInstanceLike(head.index - depth, s)) {
            return args.any((a) => a is! LeanBVar);
          }
          // A type family applied to bound variables (`β i`, `β : ι →
          // Type`), since 0.96.0: search builds an instance at that type as
          // at any other (`Set.instMembership (β i)` for `x i ∈ t i a`), and
          // the reprint states `i` where the instance is used, so the index
          // builds no other instance. Before, `i` counted as an argument the
          // instance was built from. An index that is computed (`β (⇑e a)`,
          // `Equiv.sigmaCongrLeft_apply`'s coercion) still counts: dropping
          // that instance leaves `β` to higher-order unification, which the
          // re-elaboration does not solve. So does a variable bound inside
          // the instance term (a `let`'s, whose value may be computed): each
          // index must be one of the declaration's.
          // Not while an instance family the term does not use is in scope
          // (`[inst₁ : ∀ i, LE (β i)]`): search may take `inst₁ i`, and the
          // competing-binder checks of [_operatorInstanceMissed] and
          // [_externInstanceMissed] compare only binders that are no Π.
          if (head is LeanBVar &&
              head.index >= depth &&
              _endsInSort(s.typeOf(head.index - depth)) &&
              args.every((a) => a is LeanBVar && a.index >= depth) &&
              !(competingFamilyResolved ??= _unusedInstanceFamily(e, s))) {
            return false;
          }
          return go(head, depth) || args.any((a) => go(a, depth));
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          return go(type, depth) || go(body, depth + 1);
        case LeanLet(:final type, :final value, :final body):
          return go(type, depth) || go(value, depth) || go(body, depth + 1);
        case LeanProj(:final target):
          return go(target, depth);
        default:
          return false;
      }
    }

    return go(e, 0);
  }

  /// Whether the Lean term [instance] is one search at the [carrier] type
  /// builds again (since 0.105.0): headed by a constant Lean unfolds at
  /// instance transparency (every instance is; a plain definition or
  /// axiom is not, and search would not take it), and every variable of
  /// the declaration's that it mentions, the carrier mentions too:
  /// `Fin.instOfNat (n + 1) (NeZero.succ …)` at `Fin (n + 1)`, whose `n`
  /// the carrier gives (the generated Lean's `(0 : Fin (n + 1))`). A
  /// variable bound inside [instance] does not count. Search may still
  /// take another instance (a competing local one, which
  /// [_operatorInstanceMissed] still refuses); the generated Lean's
  /// check decides. For [_app]'s numerals.
  ///
  /// With [instancesFrom] (since 0.116.0, for [_atStatedInstance]'s order
  /// operators), the instance may also mention an instance binder of that
  /// scope the carrier does not, when it is the scope's only instance at
  /// its type ([_soleInstanceAtItsType]), so search at that type takes it:
  /// `Subtype.instLE (Preorder.toLE inst) (· ∈ s)` at `Set.Elem s`, which
  /// search at `Set.Elem s` builds again from `inst`.
  bool _mentionsOnlyCarrier(
    LeanExpr instance,
    LeanExpr carrier, {
    _Scope? instancesFrom,
  }) {
    final (head, _) = _leanSpine(instance);
    if (head is! LeanConst ||
        !(export.constants[head.name]?.instanceReducible ?? false)) {
      return false;
    }
    final extra = _variablesOf(instance).difference(_variablesOf(carrier));
    if (instancesFrom == null) return extra.isEmpty;
    return extra.every((k) => _soleInstanceAtItsType(k, instancesFrom));
  }

  /// Whether [instance], a numeral's `OfNat`, is that of a category's zero
  /// arrow, `Zero.toOfNat0 (HasZeroMorphisms.zero X Y)`, at the one local
  /// instance of [s] that gives its category zero arrows (since 0.154.0):
  /// search at `X ⟶ Y` then finds it, whatever `X` and `Y` are. Stated, the
  /// `0` of `CokernelCofork f`'s unfolding was another spelling than the
  /// numeral of what is stated of one. For [_app]'s numerals.
  bool _isSearchedZeroArrow(LeanExpr instance, _Scope s) {
    final (toNumeral, own) = _leanSpine(instance);
    if (toNumeral is! LeanConst ||
        toNumeral.name != 'Zero.toOfNat0' ||
        own.length != 2) {
      return false;
    }
    // {C} [Category C] [self : HasZeroMorphisms C] (X) (Y)
    final (zero, args) = _leanSpine(own[1]);
    if (zero is! LeanConst ||
        zero.name != 'CategoryTheory.Limits.HasZeroMorphisms.zero' ||
        args.length != 5) {
      return false;
    }
    // Of an opposite category (since 0.155.0), the one its own gives, which is
    // how search finds one there: `(f.op : op Y ⟶ op X) = 0`.
    var self = args[2];
    while (true) {
      final (opposite, given) = _leanSpine(self);
      if (opposite is! LeanConst ||
          opposite.name != 'CategoryTheory.Limits.hasZeroMorphismsOpposite' ||
          given.isEmpty) {
        break;
      }
      self = given.last;
    }
    if (self is! LeanBVar) return false;
    final local = self.index;
    final (_, category) = appSpine(s.typeOf(local));
    if (category.isEmpty) return false;
    for (var k = 0; k < s.length; k++) {
      if (k == local) continue;
      final (head, classArgs) = appSpine(s.typeOf(k));
      if (head is IrConst &&
          classArgs.isNotEmpty &&
          classArgs.first == category.first &&
          _zeroArrowClasses.contains(_leanNameOfExtern(head.ref))) {
        return false;
      }
    }
    return true;
  }

  /// Mathlib's classes that give a category zero arrows. For
  /// [_isSearchedZeroArrow].
  static const _zeroArrowClasses = {
    'CategoryTheory.Limits.HasZeroMorphisms',
    'CategoryTheory.Preadditive',
    'CategoryTheory.Abelian',
  };

  /// The declaration's variables the Lean term [e] mentions, as indices at
  /// depth 0. For [_mentionsOnlyCarrier] and [_membershipMissed].
  static Set<int> _variablesOf(LeanExpr e) {
    final found = <int>{};
    void go(LeanExpr x, int depth) {
      switch (x) {
        case LeanBVar(:final index) when index >= depth:
          found.add(index - depth);
        case LeanApp(:final fn, :final arg):
          go(fn, depth);
          go(arg, depth);
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          go(type, depth);
          go(body, depth + 1);
        case LeanLet(:final type, :final value, :final body):
          go(type, depth);
          go(value, depth);
          go(body, depth + 1);
        case LeanProj(:final target):
          go(target, depth);
        default:
      }
    }

    go(e, 0);
    return found;
  }

  /// Mathlib's global `SetLike` instances whose own arguments are instances
  /// too, by Lean name (Mathlib v4.36.0's, as `#synth` gives them): those
  /// of the subobjects the elaborator reads `∈` at. For
  /// [_isMathlibMembership].
  static const _mathlibSetLikes = {
    'Subsemigroup.instSetLike',
    'AddSubsemigroup.instSetLike',
    'Submonoid.instSetLike',
    'AddSubmonoid.instSetLike',
    'Subgroup.instSetLike',
    'AddSubgroup.instSetLike',
    'Subsemiring.instSetLike',
    'Subring.instSetLike',
    'NonUnitalSubsemiring.instSetLike',
    'NonUnitalSubring.instSetLike',
    'Subfield.instSetLike',
    'TwoSidedIdeal.setLike',
    // `Ideal R`'s too.
    'Submodule.setLike',
    'SubMulAction.instSetLike',
    'Subalgebra.instSetLike',
    'NonUnitalSubalgebra.instSetLike',
    'StarSubalgebra.setLike',
    'IntermediateField.instSetLike',
    'Sylow.instSetLike',
    'UpperSet.instSetLike',
    'LowerSet.instSetLike',
    'TopologicalSpace.Opens.instSetLike',
    'TopologicalSpace.Closeds.instSetLike',
    // Since 0.143.0.
    'Order.Ideal.instSetLike',
    'Order.PFilter.instSetLike',
    'Flag.instSetLike',
    'SimpleGraph.ConnectedComponent.instSetLike',
    // Since 0.148.0.
    'SubAddAction.instSetLike',
    'TopologicalSpace.Compacts.instSetLike',
    'TopologicalSpace.NonemptyCompacts.instSetLike',
    'TopologicalSpace.PositiveCompacts.instSetLike',
    'TopologicalSpace.CompactOpens.instSetLike',
    'TopologicalSpace.Clopens.instSetLike',
    'TopologicalSpace.IrreducibleCloseds.instSetLike',
    'OpenSubgroup.instSetLike',
    'OpenAddSubgroup.instSetLike',
    'OpenNormalSubgroup.instSetLike',
    'ClosedSubgroup.instSetLike',
    'LieSubalgebra.instSetLike',
    'LieSubmodule.instSetLike',
    'Sublattice.instSetLike',
    'CompleteSublattice.instSetLike',
    'BooleanSubalgebra.instSetLike',
    'ConvexCone.instSetLike',
    'ValuationSubring.instSetLike',
    'NonUnitalStarSubalgebra.instSetLike',
    // Since 0.151.0.
    'AddGroupCone.instSetLike',
    'ClopenUpperSet.instSetLike',
    'ClosedAddSubgroup.instSetLike',
    'ClosedSubmodule.instSetLike',
    'ConvexBody.instSetLike',
    'DividedPowers.SubDPIdeal.instSetLike',
    'FiniteIndexNormalAddSubgroup.instSetLike',
    'FiniteIndexNormalSubgroup.instSetLike',
    'FirstOrder.Language.ElementarySubstructure.instSetLike',
    'FirstOrder.Language.Substructure.instSetLike',
    'FractionalIdeal.instSetLike',
    'GroupCone.instSetLike',
    'HomogeneousIdeal.setLike',
    'HomogeneousSubmodule.setLike',
    'HomogeneousSubsemiring.setLike',
    'Interval.setLike',
    'LieRinehartSubalgebra.instSetLike',
    'MeasureTheory.instSetLikeMeasuredSets',
    'NonUnitalStarSubsemiring.instSetLike',
    'instSetLikeNonemptyChain',
    'OpenNormalAddSubgroup.instSetLike',
    'Partition.instSetLike',
    'PointedCone.Face.instSetLike',
    'ProperCone.instSetLike',
    'instSetLikeRelLowerSet',
    'instSetLikeRelUpperSet',
    'RingCone.instSetLike',
    'RingPreordering.instSetLike',
    'SaturatedAddSubmonoid.instSetLike',
    'SaturatedSubmonoid.instSetLike',
    'SimpleGraph.ComponentCompl.setLike',
    'StarSubsemiring.setLike',
    'Sublocale.instSetLike',
    'Subrepresentation.instSetLike',
    'TopologicalSpace.OpenNhdsOf.instSetLike',
    'Topology.RelCWComplex.Subcomplex.instSetLike',
  };

  /// Mathlib's global `Membership` instance of a collection the elaborator
  /// reads `∈` at and that is no `SetLike`, by Lean name (since 0.143.0): a
  /// `Cofinal P`'s. For [_isMathlibMembership].
  static const _cofinalMembership = 'Order.Cofinal.instMembership';

  /// Whether [instance] is `SetLike.instMembership` at one of
  /// [_mathlibSetLikes], or [_cofinalMembership], and mentions no variable
  /// [collection] does not: what [_mentionsOnlyCarrier] tells of any
  /// registered instance. A
  /// certificate does not say which constants are registered, so offline
  /// verification, which converts from one, knows these by name; without
  /// it, `x ∈ H` beside `[Group G] [MeasurableSpace G]` was linked by no
  /// hash. For [_membershipMissed].
  bool _isMathlibMembership(LeanExpr instance, LeanExpr collection) {
    final (head, args) = _leanSpine(instance);
    if (head is! LeanConst) return false;
    final bool known;
    if (head.name == 'SetLike.instMembership' && args.length == 3) {
      final (setLike, _) = _leanSpine(args[2]);
      known = setLike is LeanConst && _mathlibSetLikes.contains(setLike.name);
    } else {
      known = head.name == _cofinalMembership;
    }
    return known &&
        _variablesOf(instance).difference(_variablesOf(collection)).isEmpty;
  }

  /// Why search may not find [instance], `∈`'s at the collection type
  /// [collection] (Lean terms, under [s]; [carrier] is [collection]
  /// converted), or null when it finds it (since 0.135.0; before,
  /// [_operatorInstanceMissed] alone). For [_app]'s `Membership.mem`.
  ///
  /// Only a `Membership` or a `SetLike` at the collection type gives `∈`:
  /// another one in scope that [instance] does not use is a competitor
  /// (`Membership α γ` is at its second argument, which the general check
  /// does not compare), and an order there (`[LE S]` beside `[SetLike S
  /// G]`) is none. An instance the collection's type fixes
  /// ([_mentionsOnlyCarrier], [_isMathlibMembership]: `Subgroup.instSetLike`,
  /// at the `Group G` that `Subgroup G` itself is at) has no other
  /// competitor: whatever search takes inside it, the type has already.
  String? _membershipMissed(
    LeanExpr instance,
    LeanExpr collection,
    IrTerm carrier,
    _Scope s,
  ) {
    const lean = 'Membership.mem';
    final used = _variablesOf(instance);
    final (carrierHead, _) = appSpine(carrier);
    for (var k = 0; k < s.length; k++) {
      if (used.contains(k) || !_isInstanceLike(k, s)) continue;
      var type = s.typeOf(k);
      var depth = 0;
      while (type is IrPi) {
        type = type.body;
        depth++;
      }
      final (head, classArgs) = appSpine(type);
      if (head is! IrConst || classArgs.length != 2) continue;
      final at = switch (_leanNameOfExtern(head.ref)) {
        'Membership' => classArgs[1],
        'SetLike' => classArgs[0],
        _ => null,
      };
      if (at == null) continue;
      // A family of them (`[∀ i, Membership (α i) (γ i)]`) may be at any
      // collection its head allows: `γ`'s, or any where the head is one of
      // the family's own binders.
      final atIt = depth == 0
          ? at == carrier
          : switch (appSpine(at).$1) {
              IrBVar(:final index) when index < depth => true,
              final atHead => atHead == shiftLooseBVars(carrierHead, depth),
            };
      if (atIt) {
        return '$lean where two instances may provide it (${s.nameOf(k)} '
            'and the one used)';
      }
    }
    if (_unregisteredInstance(instance) == null &&
        _unsearchableFamily(instance, s) == null &&
        (_mentionsOnlyCarrier(instance, collection) ||
            _isMathlibMembership(instance, collection))) {
      return null;
    }
    // No prelude class provides `∈`.
    return _operatorInstanceMissed(
      lean,
      instance,
      carrier,
      s,
      providers: const {},
    );
  }

  /// Whether an order relation's [instance] at [carrier] (Lean terms,
  /// under [s]) counts as one search builds again (since 0.116.0), for the
  /// `fromCarrier` of [_operatorInstanceMissed]: built from the arguments
  /// ([_builtFromArguments]), which alone would state or refuse it, yet
  /// mentioning only what the carrier does and the scope's sole instances
  /// at their types ([_mentionsOnlyCarrier] with `instancesFrom`). Only
  /// then: an instance not built from the arguments (`Preorder.toLE inst`)
  /// is read as before 0.116.0, without `fromCarrier`'s instance-family
  /// check. For [_app]'s `≤`, `<`, `≥`, `>` ([bin]) and
  /// [_atStatedInstance]'s `LE.le`, `LT.lt`.
  bool _orderInstanceRebuilt(LeanExpr instance, LeanExpr carrier, _Scope s) =>
      _builtFromArguments(instance, s) &&
      _mentionsOnlyCarrier(instance, carrier, instancesFrom: s);

  /// Whether the binder [k] of [s] is an instance ([_isInstanceLike]) of
  /// a class applied to a type no other instance of [s] has its class
  /// applied to (`[inst : Preorder α]`, with no `[LE α]` beside it): search
  /// at that type then has only [k] to take. Conservative: another instance
  /// at the type counts whatever its class. An instance binder (`[c : C
  /// α]`) counts whatever `C` is, known as a class or not
  /// ([_isInstanceLike] reads the binder); an explicit `(c : C α)` counts
  /// only once `C` is known as a class, as everywhere [_isInstanceLike]
  /// is asked (counting every constant applied at the type would count
  /// the operands too, `a b : Set.Elem s` at `α`). For
  /// [_mentionsOnlyCarrier] with its `instancesFrom`.
  bool _soleInstanceAtItsType(int k, _Scope s) {
    if (!_isInstanceLike(k, s)) return false;
    IrTerm? classTypeOf(int j) {
      final (head, classArgs) = appSpine(s.typeOf(j));
      return head is IrConst && classArgs.isNotEmpty ? classArgs.first : null;
    }

    final type = classTypeOf(k);
    if (type == null) return false;
    for (var j = 0; j < s.length; j++) {
      if (j != k && _isInstanceLike(j, s) && classTypeOf(j) == type) {
        return false;
      }
    }
    return true;
  }

  /// Which of [args], given to the local [index] of [s], are instances that
  /// search finds, holes as an extern's are (since 0.152.0): `P f` of `P : ∀ {R
  /// S} [CommRing R] [CommRing S], (R →+* S) → Prop` reads back with its two so.
  /// Only a binder that is the sole instance at its type
  /// ([_soleInstanceAtItsType]), and only before an explicit argument: the
  /// printer writes the others by position, `@P(R, S, i, j, f)`. For [_app].
  Set<int> _searchedInstances(int index, List<LeanExpr> args, _Scope s) {
    final searched = <int>{};
    // Those after the last explicit argument so far.
    final pending = <int>{};
    var type = s.typeOf(index);
    for (final (i, a) in args.indexed) {
      final IrBinder binder;
      switch (type) {
        case IrPi(binder: final b, :final body) ||
            IrQuant(
              kind: IrQuantKind.forall,
              bound: null,
              binder: final b,
              :final body,
            ):
          binder = b;
          type = body;
        default:
          return searched;
      }
      if (binder.info == BinderInfo.explicit) {
        searched.addAll(pending);
        pending.clear();
      } else if (binder.info == BinderInfo.instance &&
          a is LeanBVar &&
          _soleInstanceAtItsType(a.index, s)) {
        pending.add(i);
      }
    }
    return searched;
  }

  /// Whether [s] has an instance family (`[inst : ∀ i, LE (β i)]`, a binder
  /// whose type is a Π ending in a class) that the instance term [e] does
  /// not use, of a class that may provide an operator (not a proposition
  /// class, `∀ i, Nonempty (α i)`). Search may take such a family's member
  /// where [e] is dropped, and the competing-binder checks compare only
  /// binders that are no Π, so [_builtFromArguments] keeps an instance at a
  /// family applied (`Set.instMembership (β i)`) while one is in scope.
  bool _unusedInstanceFamily(LeanExpr e, _Scope s) {
    final used = <int>{};
    void collect(LeanExpr x, int depth) {
      switch (x) {
        case LeanBVar(:final index) when index >= depth:
          used.add(index - depth);
        case LeanApp(:final fn, :final arg):
          collect(fn, depth);
          collect(arg, depth);
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          collect(type, depth);
          collect(body, depth + 1);
        case LeanLet(:final type, :final value, :final body):
          collect(type, depth);
          collect(value, depth);
          collect(body, depth + 1);
        case LeanProj(:final target):
          collect(target, depth);
        default:
      }
    }

    collect(e, 0);
    for (var k = 0; k < s.length; k++) {
      if (used.contains(k) || !_isInstanceLike(k, s)) continue;
      var type = s.typeOf(k);
      if (type is! IrPi) continue;
      while (type is IrPi) {
        type = type.body;
      }
      final (head, _) = appSpine(type);
      if (head is! IrConst) continue;
      final prelude = Prelude.byRef(head.ref);
      final isProp = prelude == null
          ? _isPropClass(head.ref)
          : _isPropClassNamed(prelude.leanName);
      if (!isProp) return true;
    }
    return false;
  }

  /// Whether bound variable [index] of [s] is an instance as Lean takes
  /// one: an instance binder, or any binder of a known class (Lean makes
  /// every local of a class type a local instance; the generated Lean's
  /// `(inst : Group G)` is one). A class outside the prelude is known once
  /// an instance parameter of an extern named it ([_classExterns]); an
  /// unknown one counts as a value, which only refuses more. For
  /// [_builtFromArguments] and [_refuseOperatorInstance].
  bool _isInstanceLike(int index, _Scope s) {
    if (s.isInstance(index)) return true;
    var type = s.unshiftedTypeOf(index);
    while (type is IrPi) {
      type = type.body;
    }
    final (head, _) = appSpine(type);
    return head is IrConst &&
        (Prelude.byRef(head.ref)?.kind == StdKind.typeClass ||
            _classExterns.contains(head.ref));
  }

  /// Whether [type] is a sort or a function type ending in one (a type
  /// family). For [_builtFromArguments].
  static bool _endsInSort(IrTerm type) {
    var t = type;
    while (t is IrPi) {
      t = t.body;
    }
    return t is IrSort;
  }

  /// [e]'s head and arguments (`f a b` is `f`, `[a, b]`). For
  /// [_builtFromArguments].
  static (LeanExpr, List<LeanExpr>) _leanSpine(LeanExpr e) {
    final args = <LeanExpr>[];
    var x = e;
    while (x is LeanApp) {
      args.add(x.arg);
      x = x.fn;
    }
    return (x, args.reversed.toList());
  }

  /// Refuses [lean], an operator ProofLang spells without its instance
  /// argument [instance] (it is found by search), at carrier [carrier]
  /// (under [s]), when search may find another one (since 0.57.0):
  /// - when [instance] is built from the declaration's arguments
  ///   ([_builtFromArguments]);
  /// - when another instance binder in scope, over the same carrier, may
  ///   provide the operator too (`LE.ext`'s `(x y : LE α)`, or `(x : LE α)
  ///   [Preorder α]`): which one `a ≤ b` means is not stated in ProofLang.
  ///   A binder of [providers] (prelude classes; null: any but the
  ///   operator-free ones) or of a class outside the prelude counts, unless
  ///   it takes more than the carrier (a mixin, `OrderBot α [LE α]`, which
  ///   provides no operator of its own).
  ///
  /// For [_app]'s operators. Where the operator has a form at an explicit
  /// instance (`≤`, `<`, `max`, `min`), it is that form instead, since
  /// 0.75.0 ([_atStatedInstance]).
  void _refuseOperatorInstance(
    String lean,
    LeanExpr instance,
    IrTerm carrier,
    _Scope s, {
    Set<String>? providers,
    bool fromCarrier = false,
  }) {
    final missed = _operatorInstanceMissed(
      lean,
      instance,
      carrier,
      s,
      providers: providers,
      fromCarrier: fromCarrier,
    );
    if (missed != null) {
      throw _Unsupported('$missed: which one is not stated in ProofLang');
    }
  }

  /// The operator [lean] applied to [args] (under [s]), whose instance is the
  /// argument [instance], as Lean's constant with every argument by position,
  /// the instance in braces (since 0.139.0; refused before):
  /// `HMulHMul{instHMul{SetMul}}(s, t)`, the product of two sets by
  /// Mathlib's `Set.mul`, an instance only in its `Pointwise` scope. Null
  /// where search finds the instance ([_operatorInstanceMissed], with its
  /// [providers] and [fromCarrier]), so the operator says it.
  ///
  /// The instances inside the one stated are read as any extern's: a hole
  /// where search finds them, stated where it may not ([_statedInstances]).
  /// Beside a rival ([_rivalInstance], an instance family among them) each is
  /// stated ([_statesEveryInstance]): with `[g₁ g₂ : Group G]`, the product
  /// at `g₁` is `HMulHMul{instHMul{…{g₁}}}(a, b)`, as `instHMul`'s own
  /// `Mul(G)` does not show that a `Group(G)` provides it.
  /// Still refused with [stateLocalInstances] off. For [_app]'s operators
  /// but the order relations, `max` and `min` ([_atStatedInstance]) and `\`
  /// ([_sdiffAtInstance]).
  IrTerm? _operatorAtInstance(
    String lean,
    List<LeanExpr> args,
    int instance,
    _Scope s, {
    required Set<String>? providers,
    bool fromCarrier = false,
  }) => _operatorAtInstances(
    lean,
    args,
    {instance: providers},
    s,
    fromCarrier: fromCarrier,
  );

  /// [_operatorAtInstance] for an operator that takes several instances, the
  /// arguments [instances], each with the prelude classes that may provide it
  /// (null: any but the operator-free ones). Where search may miss one, all
  /// are stated: `abs{…, …}(x)`, of a lattice and a group (since 0.141.0;
  /// refused before). For [_app]'s `|x|`.
  IrTerm? _operatorAtInstances(
    String lean,
    List<LeanExpr> args,
    Map<int, Set<String>?> instances,
    _Scope s, {
    bool fromCarrier = false,
  }) {
    final carrier = _term(args[0], s);
    String? missed;
    for (final MapEntry(key: instance, value: providers) in instances.entries) {
      missed ??= _operatorInstanceMissed(
        lean,
        args[instance],
        carrier,
        s,
        providers: providers,
        fromCarrier: fromCarrier,
      );
    }
    if (missed == null) return null;
    if (!stateLocalInstances) {
      throw _Unsupported('$missed: which one is not stated in ProofLang');
    }
    bool hasRival(int instance) =>
        _unusedInstanceFamily(args[instance], s) ||
        _rivalInstance(
              lean,
              args[instance],
              carrier,
              s,
              providers: instances[instance],
            ) !=
            null;
    return mkApps(IrConst(_extern(lean)), [
      for (var i = 0; i < args.length; i++)
        _statingEveryInstance(
          instances.containsKey(i) && hasRival(i),
          () => _term(args[i], s),
        ),
    ]);
  }

  /// Whether the instance term being converted states every instance inside
  /// it, for [_operatorAtInstance] beside a rival; set by
  /// [_statingEveryInstance] and read by [_statedInstances].
  bool _statesEveryInstance = false;

  /// [convert]'s result, with [_statesEveryInstance] as [every] meanwhile. For
  /// [_operatorAtInstance], and for what is no part of the instance it
  /// states: an extern's own type ([_extern]) and an argument that is no
  /// instance ([_app]), such as the type the instance is at.
  T _statingEveryInstance<T>(bool every, T Function() convert) {
    final outer = _statesEveryInstance;
    _statesEveryInstance = every;
    try {
      return convert();
    } finally {
      _statesEveryInstance = outer;
    }
  }

  /// The constants of any type (`α`) that only pass on the instance search
  /// finds, or one given: no sign that search misses it. For
  /// [_unregisteredInstance].
  static const _instanceWrappers = {'inferInstance', 'inferInstanceAs', 'id'};

  /// The definition in the instance term [instance] that builds an instance
  /// but is not registered as one ([LeanDecl.unregisteredInstance]), or null
  /// when it holds none (since 0.129.0): Lean's search finds no term built
  /// with it. `IsSimpleOrder.lattice`'s body, `@LinearOrder.toLattice α
  /// IsSimpleOrder.linearOrder`, was printed with its instance left to
  /// search, which Lean rejected. Followed through instance arguments only:
  /// a type the instance is at may mention one harmlessly. For
  /// [_operatorInstanceMissed] and [_externInstanceMissed].
  String? _unregisteredInstance(LeanExpr instance) {
    var term = instance;
    while (term is LeanLam) {
      term = term.body;
    }
    final (head, args) = _leanSpine(term);
    if (head is! LeanConst) return null;
    final constant = export.constants[head.name];
    if (constant == null) return null;
    if (constant.unregisteredInstance) return head.name;
    // Nor one an operation on a class's instances gives (since 0.134.0),
    // whose own type names no class: `t₁ ⊓ t₂`, `⊤` and `⨅ i, t i` of
    // topologies (`Min.min : α → α → α`, at `α := TopologicalSpace X`).
    // Left to search, `continuous_iInf_dom` read `Continuous(f) →
    // Continuous(f)`.
    if (_leanPiBody(constant.type) is LeanBVar &&
        !_instanceWrappers.contains(head.name)) {
      return head.name;
    }
    var type = constant.type;
    for (final a in args) {
      if (type is! LeanPi) return null;
      if (type.info == LeanBinderInfo.instImplicit) {
        if (_unregisteredInstance(a) case final name?) return name;
      }
      type = type.body;
    }
    return null;
  }

  /// The name of a binder of [s] the instance term [instance] takes a member
  /// of, a family whose class does not mention its argument (`t i` of `t :
  /// ι → TopologicalSpace α`), or null when it takes none (since 0.134.0):
  /// search finds no `i` for it, so the member is stated. An argument that
  /// is an instance is searched for in turn. Followed, as
  /// [_unregisteredInstance], through instance arguments only. For
  /// [_externInstanceMissed] and [_operatorInstanceMissed].
  String? _unsearchableFamily(LeanExpr instance, _Scope s) {
    String? visit(LeanExpr e, int depth) {
      var term = e;
      var locals = depth;
      while (term is LeanLam) {
        term = term.body;
        locals++;
      }
      final (head, args) = _leanSpine(term);
      if (head is LeanBVar) {
        final binder = head.index - locals;
        if (binder < 0 || !_isInstanceLike(binder, s)) return null;
        var type = s.typeOf(binder);
        while (type is IrPi) {
          if (type.binder.info != BinderInfo.instance &&
              !hasLooseBVar(type.body, 0)) {
            return s.nameOf(binder);
          }
          type = type.body;
        }
        return null;
      }
      if (head is! LeanConst) return null;
      var type = export.constants[head.name]?.type;
      for (final a in args) {
        if (type is! LeanPi) return null;
        if (type.info == LeanBinderInfo.instImplicit) {
          if (visit(a, locals) case final name?) return name;
        }
        type = type.body;
      }
      return null;
    }

    return visit(instance, 0);
  }

  /// Why search may not find [instance], the instance argument of the
  /// operator [lean] at [carrier], or null when it finds it: the checks
  /// of [_refuseOperatorInstance], which refuses on them, and
  /// [_atStatedInstance], which states the instance instead. With
  /// [fromCarrier] (since 0.105.0: the instance mentions only what the
  /// carrier does, [_mentionsOnlyCarrier]), an instance built from the
  /// arguments is one search builds again at the carrier, and only the
  /// competing-binder check applies.
  String? _operatorInstanceMissed(
    String lean,
    LeanExpr instance,
    IrTerm carrier,
    _Scope s, {
    Set<String>? providers,
    bool fromCarrier = false,
  }) {
    if (_unregisteredInstance(instance) case final name?) {
      return '$lean at $name, which is not registered as an instance';
    }
    if (_unsearchableFamily(instance, s) case final name?) {
      return '$lean at a member of $name, which search cannot choose';
    }
    if (!fromCarrier && _builtFromArguments(instance, s)) {
      return '$lean at an instance built from the arguments';
    }
    // An instance family the instance does not use (`[inst₁ : ∀ i, Zero
    // (β i)]`), which search at the carrier may take: the competing-binder
    // check below compares only binders that are no Π, and
    // [_builtFromArguments], which refuses it otherwise, is skipped.
    if (fromCarrier && _unusedInstanceFamily(instance, s)) {
      return '$lean at an instance built from the arguments';
    }
    return _rivalInstance(lean, instance, carrier, s, providers: providers);
  }

  /// That another binder of [s] may provide the operator [lean] at
  /// [carrier], or an instance inside its [instance], as the reason to
  /// refuse or state it, or null when none does. For
  /// [_operatorInstanceMissed], and [_operatorAtInstance], which then states
  /// what is inside the instance too.
  String? _rivalInstance(
    String lean,
    LeanExpr instance,
    IrTerm carrier,
    _Scope s, {
    Set<String>? providers,
  }) {
    final used = <int>{};
    void collect(LeanExpr x, int depth) {
      switch (x) {
        case LeanBVar(:final index) when index >= depth:
          used.add(index - depth);
        case LeanApp(:final fn, :final arg):
          collect(fn, depth);
          collect(arg, depth);
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          collect(type, depth);
          collect(body, depth + 1);
        // A binder used only inside a `let` is used (since 0.105.0;
        // before, it was taken for a competing instance).
        case LeanLet(:final type, :final value, :final body):
          collect(type, depth);
          collect(value, depth);
          collect(body, depth + 1);
        case LeanProj(:final target):
          collect(target, depth);
        default:
      }
    }

    collect(instance, 0);
    for (var k = 0; k < s.length; k++) {
      if (used.contains(k)) continue;
      final (head, classArgs) = appSpine(s.typeOf(k));
      if (head is! IrConst || classArgs.isEmpty) continue;
      if (classArgs.first != carrier) continue;
      // The class at the carrier alone; or (since 0.105.0) a numeral's
      // `OfNat` at it (`(z : OfNat α 0)`), whose second argument is the
      // literal: conservatively, at any literal.
      final ofNat =
          Prelude.byRef(head.ref) == null &&
          _leanNameOfExtern(head.ref) == 'OfNat';
      if (classArgs.length != 1 && !(lean == 'OfNat.ofNat' && ofNat)) {
        continue;
      }
      final prelude = Prelude.byRef(head.ref);
      // Lean takes any local of a class type as an instance, an explicit
      // `(x : LE α)` too; a binder `(f : Filter α)` of an extern that is
      // no class provides nothing.
      if (!_isInstanceLike(k, s)) continue;
      // A class outside the prelude may provide it, unless it is a
      // proposition (`Nonempty α`, `Nontrivial α`: no data, so no
      // operator; since 0.60.0).
      final mayProvide = prelude == null
          ? !_isPropClass(head.ref)
          : prelude.kind == StdKind.typeClass &&
                (providers?.contains(prelude.leanName) ??
                    !_operatorFreeClasses.contains(prelude.leanName));
      if (mayProvide) {
        return '$lean where two instances may provide it (${s.nameOf(k)} '
            'and the one used)';
      }
    }
    final inner = _competingInnerInstance(used, {carrier}, s);
    if (inner != null) {
      return '$lean where two instances may provide it (${s.nameOf(inner)} '
          'and the one used)';
    }
    return null;
  }

  /// A binder of [s] that competes with one the instance term uses at a
  /// type other than the carriers (since 0.117.0), or null when none does.
  /// [used] holds the binders the instance term mentions; [carriers] the
  /// types its own competing-binder check already compares at. Search
  /// building the instance at the carrier (`Foo.instLE (Preorder.toLE
  /// inst)` at `Foo.Sub α P`) searches again at each type an inner
  /// instance is at (`LE α`), where another binder (`[inst₂ : Preorder
  /// α]`) may be taken instead of the one the term uses. Such a binder
  /// counts when it is an instance ([_isInstanceLike]) of a class at that
  /// type alone that may provide the used binder's class
  /// ([_mayProvideInnerInstance]); one the term uses too when of the same
  /// class or prelude family ([_sameClassFamily]: `[x y : Preorder α]`
  /// both used at `α × α`, where one search at `LE α` cannot build both).
  /// An instance family (`[inst : ∀ i, Preorder (β i)]`)
  /// counts on either side, at the type its head gives ([_instanceSite]).
  /// Before 0.117.0 only the carrier was compared, and `≤` was read where
  /// search may take the other instance. For [_operatorInstanceMissed].
  int? _competingInnerInstance(Set<int> used, Set<IrTerm> carriers, _Scope s) {
    // The used instance binders' classes and the types they are at, but
    // those at a carrier, which the caller's own check compares.
    final usedSites = [
      for (final k in used)
        if (k < s.length && _isInstanceLike(k, s))
          if (_instanceSite(k, s) case final site?)
            if (site.type == null || !carriers.contains(site.type)) site,
    ];
    if (usedSites.isEmpty) return null;
    for (var j = 0; j < s.length; j++) {
      if (!_isInstanceLike(j, s)) continue;
      final competitor = _instanceSite(j, s);
      // A class at more than the type (a mixin, `OrderBot α [LE α]`)
      // provides no operator of its own, as at the carrier.
      if (competitor == null || competitor.arity != 1) continue;
      for (final site in usedSites) {
        if (site.binder == j || !_sameInstanceType(site, competitor)) continue;
        // Two binders the term both uses compete only as one class or two
        // prelude classes of one family (`[x y : Preorder α]`): a class and
        // a mixin over it (`[x : Lattice α] [x' : BoundedOrder α]`, whose IR
        // type drops the `LE α` it takes from `x`; `Complementeds`'s
        // instances use both) are not, and an extern's hierarchy is not
        // known here to tell them apart.
        final mayProvide = used.contains(j)
            ? _sameClassFamily(competitor.cls, site.cls)
            : _mayProvideInnerInstance(competitor.cls, site.cls);
        if (mayProvide) return j;
      }
    }
    return null;
  }

  /// The class instance binder [k] of [s] is of, and the type it is at,
  /// the class's first argument (`Preorder` and `α` of `[inst : Preorder
  /// α]`), with the class's number of arguments, or null when its type is
  /// no class applied. For an instance family (`[inst : ∀ i, Preorder (β
  /// i)]`, since 0.117.0) the type is known only by its head, out of the
  /// family's own binders (`β`), or not at all when that head is one of
  /// them or no variable nor constant (`anyType`). For
  /// [_competingInnerInstance].
  _InstanceSite? _instanceSite(int k, _Scope s) {
    var type = s.typeOf(k);
    var depth = 0;
    while (type is IrPi) {
      type = type.body;
      depth++;
    }
    final (head, classArgs) = appSpine(type);
    if (head is! IrConst || classArgs.isEmpty) return null;
    final at = classArgs.first;
    final (atHead, _) = appSpine(at);
    if (depth == 0) {
      return (
        binder: k,
        cls: head.ref,
        arity: classArgs.length,
        type: at,
        head: atHead,
        anyType: false,
      );
    }
    final IrTerm? familyHead = switch (atHead) {
      IrBVar(:final index, :final name) when index >= depth => IrBVar(
        index - depth,
        name,
      ),
      IrConst() => atHead,
      _ => null,
    };
    return (
      binder: k,
      cls: head.ref,
      arity: classArgs.length,
      type: null,
      head: familyHead,
      anyType: familyHead == null,
    );
  }

  /// Whether the instance sites [a] and [b] ([_instanceSite]) may be at one
  /// type: the same type for two binders, the same head where a family is
  /// known only by its head, and always where a family's type is not
  /// known. For [_competingInnerInstance].
  static bool _sameInstanceType(_InstanceSite a, _InstanceSite b) {
    if (a.type != null && b.type != null) return a.type == b.type;
    if (a.anyType || b.anyType) return true;
    return a.head == b.head;
  }

  /// Extern classes whose instances are data yet provide no class of the
  /// prelude's order, lattice, additive or multiplicative families (a
  /// default element, a unique one), measured in 0.117.0:
  /// `OrderIso.prodUnique`'s `[Unique β]` beside its `[Preorder β]`. For
  /// [_mayProvideInnerInstance].
  static const _operatorFreeExternClasses = {'Unique', 'Inhabited'};

  /// The other prelude classes that may provide decidable equality or
  /// finiteness, each asked of Lean's instance search (since 0.136.0): a
  /// linear order the first, none the second. The matrix `1` over `[Fintype
  /// n] [DecidableEq n]` uses the second alone. For
  /// [_mayProvideInnerInstance].
  static const _finitenessProviders = {
    'DecidableEq': {'LinearOrder'},
    'Fintype': <String>{},
  };

  /// Whether an instance of the class [competitor] may provide what an
  /// instance of the class [used] does at the same type (since 0.117.0),
  /// decided on the pair:
  /// - the same class always;
  /// - a proposition class never (no data);
  /// - beside a used `DecidableEq` or `Fintype`, a prelude class of
  ///   [_finitenessProviders]' alone (since 0.136.0), and any extern class;
  /// - beside a used class outside the prelude's families (an extern, whose
  ///   hierarchy is not known here, or another prelude class), any other;
  /// - beside a used class of a prelude family (the order and lattice
  ///   classes, the additive ones, the multiplicative ones): a prelude
  ///   class of that family; an extern class unless one of
  ///   [_operatorFreeExternClasses]; `DecidableEq` only beside
  ///   `LinearOrder`, which provides it; no other operator-free class.
  ///
  /// So `[Inhabited α]` competes with a used `[Unique α]`, and `[d :
  /// DecidableEq α]` with a used `[LinearOrder α]`, but neither with a
  /// used `[Preorder α]`. For [_competingInnerInstance].
  bool _mayProvideInnerInstance(ConstRef competitor, ConstRef used) {
    if (competitor == used) return true;
    final c = Prelude.byRef(competitor);
    if (c == null ? _isPropClass(competitor) : c.kind != StdKind.typeClass) {
      return false;
    }
    final u = Prelude.byRef(used);
    if (c != null) {
      final providers = _finitenessProviders[u?.leanName];
      if (providers != null) return providers.contains(c.leanName);
    }
    final family = u == null ? null : _preludeClassFamily(u.leanName);
    if (family == null) return true;
    if (c == null) {
      return !_operatorFreeExternClasses.contains(
        _leanNameOfExtern(competitor),
      );
    }
    if (c.leanName == 'DecidableEq') return u!.leanName == 'LinearOrder';
    return family.contains(c.leanName);
  }

  /// The prelude class family the class named [leanName] belongs to (the
  /// order and lattice classes, the additive ones, the multiplicative
  /// ones), or null. For [_mayProvideInnerInstance] and
  /// [_sameClassFamily].
  static Set<String>? _preludeClassFamily(String leanName) => [
    {..._orderClasses, ..._latticeClasses},
    _additiveClasses,
    _multiplicativeClasses,
  ].where((f) => f.contains(leanName)).firstOrNull;

  /// Whether the classes [a] and [b] are one class, or two prelude classes
  /// of one family ([_preludeClassFamily]): the competitors among the
  /// binders an instance term uses together (since 0.117.0). For
  /// [_competingInnerInstance].
  static bool _sameClassFamily(ConstRef a, ConstRef b) {
    if (a == b) return true;
    final pa = Prelude.byRef(a);
    final pb = Prelude.byRef(b);
    if (pa == null || pb == null) return false;
    return _preludeClassFamily(pa.leanName)?.contains(pb.leanName) ?? false;
  }

  /// The order and lattice operators with a form at an explicit instance
  /// ([Prelude.instanceForms]), by Lean name, with the prelude classes
  /// that may provide each. For [_atStatedInstance].
  static final Map<String, (StdEntry, Set<String>)> _instanceFormsByLean = {
    for (final e in Prelude.instanceForms.values)
      e.leanName: (
        e,
        switch (e.leanName) {
          'Max.max' => const {'Max', 'LinearOrder'},
          'Min.min' => const {'Min', 'LinearOrder'},
          'LT.lt' => _ltProviders,
          _ => _leProviders,
        },
      ),
  };

  /// `@LE.le α i a b` (and `LT.lt`, `Max.max`, `Min.min`) at an instance
  /// [i] search may miss ([_operatorInstanceMissed]), as the operator's
  /// form at that instance (since 0.75.0; refused before): `le{i}(a, b)`,
  /// the same arguments. Partially applied too, `@LE.le α i` (`LE.ext`'s
  /// `x.le`), which is `le{i}`. Null where search finds it (the operator,
  /// as before), [head] has no such form, or it is applied past its four
  /// (`Pi.sup_apply`'s `(f ⊔ g) i`: an extern, as before).
  ///
  /// Also where search finds [i] at `α`, but Lean would read the written
  /// `≤` or `<` at another type (since 0.124.0, [_readsAtAnotherType]): the
  /// instance's type then says which.
  IrTerm? _atStatedInstance(String head, List<LeanExpr> args, _Scope s) {
    final (form, providers) = _instanceFormsByLean[head] ?? (null, null);
    if (form == null || args.length < 2 || args.length > 4) return null;
    final carrier = _term(args[0], s);
    final missed = _operatorInstanceMissed(
      head,
      args[1],
      carrier,
      s,
      providers: providers,
      // An order relation's instance search at the carrier builds again
      // (since 0.116.0, [_orderInstanceRebuilt]): `≤` at `Set.Elem s` by
      // `Subtype.instLE` of the declaration's sole `Preorder α`, as
      // `OrderIso`'s unfolding reads it, not `le{SubtypeInstLE}`. Not
      // `max`, `min`, which [_stdWithImplicits] refuses without it.
      fromCarrier:
          (head == 'LE.le' || head == 'LT.lt') &&
          _orderInstanceRebuilt(args[1], args[0], s),
    );
    // Not `max`, `min`: calls, whose arguments are ascribed the type they
    // are at (`min((a: Complementeds(α)), …)`).
    final relation = head == 'LE.le' || head == 'LT.lt';
    if (missed == null &&
        !(relation && _readsAtAnotherType(args, s)) &&
        !_bodyStatesInstance(args[1])) {
      return null;
    }
    return mkApps(IrConst(form.ref), [
      carrier,
      for (final a in args.skip(1)) _term(a, s),
    ]);
  }

  /// Whether an operator at [instance] states it for being in a definition's
  /// body (since 0.129.0 for `≤`, `<`, `max` and `min`, as `\` since
  /// 0.126.0): always at a local instance, a binder or one a class's parent
  /// projections reach (`Preorder.toLE x`). The plain operator drops it, so
  /// `IsTop` at two orders of one type unfolded to one term, and the
  /// checker took the two for equal. Never with [stateLocalInstances] off.
  /// For [_atStatedInstance] and [_statedInstances].
  ///
  /// Not in an extern's unfolding: `OrderIso`'s is met at instances the
  /// checker does not read as search's (`SubtypeInstLE`) and at `⊆`, and
  /// stating there cost 16 theorems of `Order.Hom.Basic` and
  /// `Order.Hom.Set`.
  bool _bodyStatesInstance(LeanExpr instance) {
    if (!stateLocalInstances ||
        !_convertingDefinitionBody ||
        _convertingUnfolding) {
      return false;
    }
    var root = instance;
    while (true) {
      final (head, args) = _leanSpine(root);
      if (head is LeanBVar) return true;
      if (head is! LeanConst ||
          args.isEmpty ||
          !_isParentProjection(head.name)) {
        return false;
      }
      root = args.last;
    }
  }

  /// [relation] (`le{i}`, on [carrier]) with its arguments swapped, applied to
  /// [operands], those Lean gives the `≥` or `>` it stands for: `le{i}(b, a)`
  /// for `a ≥ b`. Lacking some, a λ over them (`@GE.ge α i` given as a
  /// relation is `λ x: α ↦ λ y: α ↦ le{i}(y, x)`), equal to Lean's by η.
  /// For [_app].
  IrTerm _reversed(
    IrTerm relation,
    IrTerm carrier,
    List<IrTerm> operands,
    _Scope s,
  ) {
    switch (operands) {
      case [final a, final b]:
        return mkApps(relation, [b, a]);
      case [final a]:
        final y = s.child('y', carrier).innermost;
        return IrLam(
          IrBinder(y, carrier),
          mkApps(shiftLooseBVars(relation, 1), [
            IrBVar(0, y),
            shiftLooseBVars(a, 1),
          ]),
        );
      default:
        final xScope = s.child('x', carrier);
        final x = xScope.innermost;
        final inner = shiftLooseBVars(carrier, 1);
        final y = xScope.child('y', inner).innermost;
        return IrLam(
          IrBinder(x, carrier),
          IrLam(
            IrBinder(y, inner),
            mkApps(shiftLooseBVars(relation, 2), [IrBVar(0, y), IrBVar(1, x)]),
          ),
        );
    }
  }

  /// Whether [lean] names a class's parent projection (`Preorder.toLE`),
  /// told by its last part, `to` and a class name, as the checker tells
  /// one. For [_bodyStatesInstance] and [_statedInstances].
  static bool _isParentProjection(String lean) =>
      _parentProjectionName.hasMatch(lean.split('.').last);

  /// The last part of a class's parent projection's name. For
  /// [_isParentProjection].
  static final _parentProjectionName = RegExp(r'^to[A-Z]');

  /// Whether Lean would read the order relation applied to [args] (`α`, its
  /// instance, then its operands) at another type than `α` once written
  /// `a ≤ b`: at the first operand's own type, when that is headed by
  /// another constant (since 0.124.0). `WithTop.le_coe`'s `o ≤ ↑a`, for `o :
  /// Option α`, compares at `WithTop α`, which unfolds to `Option α` but
  /// has another order; written out, it is `Option α`'s, and Lean's check
  /// rejected the import. For [_atStatedInstance].
  ///
  /// Only a first operand whose type is read off its head
  /// ([_ownTypeHead]); any other is taken to be at `α`, as before.
  bool _readsAtAnotherType(List<LeanExpr> args, _Scope s) {
    if (args.length != 4) return false;
    final (at, _) = _leanSpine(args[0]);
    final own = _ownTypeHead(args[2], s);
    if (at is! LeanConst || own == null || own == at.name) return false;
    final atReduced = _reducedHead(at.name);
    final ownReduced = _reducedHead(own);
    return atReduced != null && ownReduced != null && atReduced != ownReduced;
  }

  /// Whether Lean's instance search sees through the constant [name]: a
  /// definition reducible, or reducible at instances (since 0.125.0), so an
  /// order at it is the one at its value. For [_reducedHead] and
  /// [ImportedModule.reducible].
  bool _seenThrough(String name) {
    final c = export.constants[name];
    return c != null && (c.reducible || c.instanceReducible);
  }

  /// The constant heading what the type former [name] is reducibly: itself,
  /// or through the definitions instance search sees through
  /// ([_seenThrough]) the head of their value (`Subtype` of `Set.Elem`), so
  /// an order at one is the other's. Null when that is no constant (a
  /// function type), or the value is not exported. For
  /// [_readsAtAnotherType].
  String? _reducedHead(String name) {
    final seen = <String>{};
    var at = name;
    while (true) {
      if (!_seenThrough(at)) return at;
      if (!seen.add(at)) return null;
      var value = export.constants[at]?.value;
      while (value is LeanLam) {
        value = value.body;
      }
      if (value == null) return null;
      final (head, _) = _leanSpine(value);
      if (head is! LeanConst) return null;
      at = head.name;
    }
  }

  /// The Lean name of the constant heading [e]'s own type, as its head
  /// declares it: a variable's binder type, or a constant's exported result
  /// type (`WithTop` of `WithTop.some a`), past the arguments given. Null
  /// when the type is headed by no constant (`α`, a function type, an
  /// operator's `γ`), or [e] is another term. For [_readsAtAnotherType].
  String? _ownTypeHead(LeanExpr e, _Scope s) {
    final (head, args) = _leanSpine(e);
    switch (head) {
      case LeanBVar(:final index):
        var type = s.typeOf(index);
        for (var i = 0; i < args.length; i++) {
          if (type is! IrPi) return null;
          type = type.body;
        }
        final (typeHead, _) = appSpine(type);
        if (typeHead is! IrConst) return null;
        // The constant's name, as [LeanConst] has it (`Nat`, not `ℕ`).
        return Prelude.byRef(typeHead.ref)?.leanConstant ??
            _leanNameOfExtern(typeHead.ref) ??
            _definitionByLean.entries
                .where((d) => d.value == typeHead.ref)
                .firstOrNull
                ?.key;
      case LeanConst(:final name):
        var type = export.constants[name]?.type;
        for (var i = 0; i < args.length; i++) {
          if (type is! LeanPi) return null;
          type = type.body;
        }
        if (type == null) return null;
        final (typeHead, _) = _leanSpine(type);
        return typeHead is LeanConst ? typeHead.name : null;
      default:
        return null;
    }
  }

  /// Whether the extern [ref] is a class whose instances are proofs (its
  /// type ends in `Prop`: `Nonempty`), which provide no operator. For
  /// [_refuseOperatorInstance].
  bool _isPropClass(ConstRef ref) {
    final e = _externs.where((x) => x.ref == ref).firstOrNull;
    return e != null && e.type == IrSort.prop;
  }

  /// Whether [domain] is a class applied (`Preorder(α)`, or an extern
  /// class's): what ProofLang's elaborator makes an instance entry of. For
  /// [_theorem]'s context.
  bool _isClassDomain(IrTerm domain) {
    final (head, _) = appSpine(_classBody(domain));
    if (head is! IrConst) return false;
    return Prelude.byRef(head.ref)?.kind == StdKind.typeClass ||
        _classExterns.contains(head.ref);
  }

  /// [domain] past its leading Πs (since 0.71.0): a family of instances
  /// (`[∀ x h, Decidable (P x h)]`) is of a class too, as for Lean's
  /// `isClass?` and ProofLang's elaborator, which reads it back as an
  /// instance; a family of propositions' instances is a `∀` in IR (`[∀ i,
  /// Nonempty (α i)]`), and a premise of one an implication (`[∀ x, P x →
  /// Nonempty (β x)]`). For [_isClassDomain], [_markClassExtern] and
  /// [_parameter].
  static IrTerm _classBody(IrTerm domain) {
    var t = domain;
    while (true) {
      if (t is IrPi) {
        t = t.body;
      } else if (t case IrQuant(kind: IrQuantKind.forall, bound: null)) {
        t = t.body;
      } else if (t case IrBinary(op: IrBinaryOp.implies, :final right)) {
        t = right;
      } else {
        return t;
      }
    }
  }

  /// Lean's words for a universe, which name a variable only in quotes: the
  /// field `Type` of `PSet.mk`. For [_theorem], whose cited proof is Lean's own
  /// text (since 0.154.0).
  static const _leanSortWords = {'Type', 'Sort', 'Prop'};

  /// Whether a premise of [type] takes an instance after implicit arguments
  /// (since 0.152.0): `hPQ : ∀ {R S} [CommRing R] [CommRing S] …`. ProofLang's
  /// own takes the instance as any other argument, so the citation gives it as
  /// `@hPQ`: at a bare `hPQ` Lean introduces both hidden arguments, and `hPQ`
  /// with its implicit ones filled in still takes the instances. For
  /// [_theorem].
  static bool _hidesInstanceAfterImplicits(LeanExpr type) {
    var t = type;
    var afterImplicit = false;
    while (t is LeanPi && !t.info.isExplicit) {
      if (t.info == LeanBinderInfo.instImplicit) return afterImplicit;
      afterImplicit = true;
      t = t.body;
    }
    return false;
  }

  IrTheorem _theorem(LeanDecl d) {
    // Universe parameters are fine: sorts convert with their levels, and
    // Lean infers the instantiation of every universe-polymorphic use.
    final scope = _Scope();
    final context = <IrContextEntry>[];
    final args = <String>[];
    var type = d.type;
    // The theorem's own parameters: the leading binders with source names.
    while (type is LeanPi && _binderName(type.name) == type.name) {
      final pi = type;
      // A premise with implicit binders of its own (`head : ∀ {a c}, r a c
      // → …`) keeps them (since 0.77.0; refused since 0.52.0): a `∀` writes
      // them, `∀ {a, c: α}:`, and the generated Lean, so the citation `@L …
      // head` meets the same type. A Π of data's (`∀ {i}, α i → β i`) has
      // no ProofLang spelling: the printer reports it ([IrPi]'s binder).
      final domain = _term(pi.type, scope);
      // An explicit binder of a class (`(x : Preorder α)`) is an instance
      // too, as ProofLang's elaborator reads `x: Preorder(α)` back (since
      // 0.60.0; a variable before, whose meaning differed); it is still
      // passed by name, as Lean's binder is explicit.
      final kind =
          pi.info == LeanBinderInfo.instImplicit || _isClassDomain(domain)
          ? ContextKind.instance
          : (_isHypothesis(domain, scope)
                ? ContextKind.hypothesis
                : ContextKind.variable);
      // An instance of a class outside the prelude: an `extern class`, as
      // in a quantifier ([_markClassExtern]).
      if (kind == ContextKind.instance) _markClassExtern(domain);
      final name = scope.push(
        pi.name,
        domain,
        instance: kind == ContextKind.instance,
      );
      // Variables and hypotheses (`{h: n > 0}`) alike; an instance entry
      // stays explicit, as ProofLang's IR keeps it.
      final implicit =
          keepImplicitTheoremBinders &&
          kind != ContextKind.instance &&
          !pi.info.isExplicit;
      context.add(
        IrContextEntry(
          IrBinder(
            name,
            domain,
            // Strict implicit kept (since 0.77.0): a ProofLang statement
            // `∀ ⦃a: α⦄:` is Lean's `∀ ⦃a : α⦄`, read back here as a
            // parameter, and its hash has that binder kind.
            info: !implicit
                ? BinderInfo.explicit
                : pi.info == LeanBinderInfo.strictImplicit
                ? BinderInfo.strictImplicit
                : BinderInfo.implicit,
          ),
          kind,
        ),
      );
      // An instance is left to search, but where its class is at one of the
      // module's own definitions it is named (since 0.150.0): `h :
      // IsFiniteKernel (Imported.fst κ)` where the cited theorem has
      // `Kernel.fst κ`, which search does not see are one.
      final atOwnDefinition = referencedConstants(domain)
          .any(_definitionParams.containsKey);
      args.add(
        pi.info == LeanBinderInfo.instImplicit && !atOwnDefinition
            ? '_'
            : '${_hidesInstanceAfterImplicits(pi.type) ? '@' : ''}'
                  '${_leanSortWords.contains(name) ? '«$name»' : name}',
      );
      type = pi.body;
    }
    final statement = _term(type, scope);
    final ref = ConstRef(module, _declName(d.name, keepNamespace: false));
    // A level the use cannot fix ([_undeterminedLevels]: `Equiv.ulift_symm_
    // down.{u, v}`'s `u`, only `ULift.{u}` mentions it) is first tried
    // stated, at `0`, every other level left to Lean (`_`), since 0.97.0:
    // the cite's type then meets the statement by reduction, as at any
    // level, where the bare cite left Lean a universe metavariable
    // ("contains universe level metavariables", an error of the whole
    // declaration, which no tactic catches). The generated statement may
    // keep the level, though (`Equiv.ulift_apply`'s `ULift(α)`, which Lean
    // generalizes as its own): `0` then fails at once, a type mismatch,
    // and `first` falls back to the bare cite, which meets it by
    // unification, as before 0.97.0. Lean's kernel checks whichever
    // succeeds: a wrong level never passes.
    final undetermined = _undeterminedLevels(
      d.type,
      d.levelParams,
      namedImplicits: true,
    ).toSet();
    final arguments = args.map((a) => ' $a').join();
    final cite = 'exact @_root_.${d.name}$arguments';
    // With two such levels, the statement may keep one and lose the other
    // (`AlgHom.ulift_apply`'s: `ULift(S)`'s stays, the ring's goes), so
    // after both at `0`, each alone is tried (since 0.137.0).
    String atLevels(String Function(String parameter) level) =>
        'exact @_root_.${d.name}.{${d.levelParams.map(level).join(', ')}}'
        '$arguments';
    // A statement that states levels (`Cardinal.{max(u, v)}`, since 0.142.0)
    // is cited at them, by name: left to Lean, `max ?u ?v =?= max u v` does
    // not say which is which, and it gives up. A level the statement does not
    // keep is left as below.
    final mentioned = <String>{};
    var statesLevels = false;
    for (final t in [for (final e in context) e.binder.type, statement]) {
      mapLevels(
        t,
        (l) {
          mentioned.addAll(l.parameters);
          return l;
        },
        constant: (c) {
          statesLevels = true;
          for (final l in c.levels) {
            mentioned.addAll(l.parameters);
          }
          return c;
        },
      );
    }
    final proof = [
      if (statesLevels && d.levelParams.isNotEmpty)
        atLevels(
          (u) => mentioned.contains(u)
              ? u
              : undetermined.contains(u)
              ? '0'
              : '_',
        ),
      if (undetermined.isNotEmpty)
        for (final zero in [
          undetermined,
          if (undetermined.length > 1)
            for (final u in undetermined) {u},
        ])
          atLevels((u) => zero.contains(u) ? '0' : '_'),
      cite,
    ];
    return IrTheorem(
      ref,
      context: context,
      statement: statement,
      // Citing the original: Lean checks that the ProofLang statement is
      // (definitionally) the Lean theorem's, with no re-proof.
      // `_root_.`: the generated theorem lives in the module's namespace and
      // may share the original's last name segment, which would otherwise
      // resolve to itself (Lean then reports a non-terminating recursion).
      proof: IrTacticProof(
        [
          if (_pastLeansTimeLimit.contains(d.name))
            'set_option maxHeartbeats 1000000 in',
          proof.length == 1 ? cite : 'first | ${proof.join(' | ')}',
        ].join(' '),
      ),
    );
  }

  /// A Lean definition as a ProofLang definition: its leading λs (matched
  /// with its type's Π) become parameters, the rest the body. Null when the
  /// body is not faithfully expressible — it uses Lean's compilation
  /// machinery (`match_`/`brecOn`/`rec`/`casesOn`/well-founded recursion,
  /// i.e. recursion and pattern matching as Lean compiles them) — so the
  /// caller imports it as an extern instead. Nothing is approximated.
  IrDefinition? _definition(LeanDecl d) {
    final value = d.value;
    if (value == null) return null;
    if (_usesCompilationMachinery(value, d.name)) return null;
    // Conversion may create externs; undo them if it fails.
    final externsBefore = _externs.length;
    try {
      final scope = _Scope();
      final params = <IrContextEntry>[];
      var type = d.type;
      var body = value;
      // Lean does not record which leading λs were parameters (`identity
      // (α) : α → α := fun x => x` is `fun α x => x`); when the arity is
      // known ([definitionArity]), take exactly that many.
      final arity = definitionArity?.call(d.name);
      while (type is LeanPi &&
          body is LeanLam &&
          (arity == null || params.length < arity)) {
        final pi = type;
        final domain = _term(pi.type, scope);
        // Classified before the push: [domain] is under the outer scope.
        final isProp = _isHypothesis(domain, scope);
        final name = scope.push(
          body.name,
          domain,
          instance: pi.info == LeanBinderInfo.instImplicit,
        );
        params.add(_parameter(name, domain, pi.info, isProp, d.name));
        type = pi.body;
        body = body.body;
      }
      final resultType = _term(type, scope);
      _convertingDefinitionBody = true;
      return IrDefinition(
        ConstRef(module, _declName(d.name, keepNamespace: false)),
        params: params,
        type: resultType,
        value: _term(body, scope),
      );
    } on _Unsupported {
      _removeExternsFrom(externsBefore);
      return null;
    } finally {
      _convertingDefinitionBody = false;
    }
  }

  /// Whether a definition's body is being converted ([_definition]), which
  /// the checker unfolds as it does an extern's unfolding
  /// ([_convertingUnfolding]); not the type of a constant it mentions
  /// ([_extern]). For [_sdiffAtInstance] and [_bodyStatesInstance].
  bool _convertingDefinitionBody = false;

  /// Undoes the externs created since [_externs] had [length] entries: a
  /// conversion that failed adds none. For [_definition], (since 0.73.0,
  /// which lets an unfolding add an inductive type) [_unfolding] and
  /// (since 0.78.0) [_instanceFunction].
  void _removeExternsFrom(int length) {
    for (final e in _externs.sublist(length)) {
      _externByLean.remove(e.leanName);
      _hashes.remove(e.ref);
      _classExterns.remove(e.ref);
      _projectionExterns.remove(e.ref);
      _externByRef.remove(e.ref);
    }
    _externs.removeRange(length, _externs.length);
  }

  /// [externs] (in creation order) reordered so each comes after every
  /// extern it mentions, as ProofLang reads declarations in order (since
  /// 0.65.0). Creation order already has an extern after those its
  /// parameters and type mention (they are created while converting
  /// them); an unfolding may mention a later one (`Equiv.Perm`'s `Equiv α
  /// α`), and moves its extern after it. An unfolding through which an
  /// extern would come to depend on itself (`A` unfolds to a term with `B`,
  /// whose type mentions `A`) is dropped: that extern stays opaque. Order
  /// is otherwise kept. For [convert].
  static List<IrExtern> _declarationOrder(List<IrExtern> externs) {
    final byRef = {for (final e in externs) e.ref: e};
    Set<ConstRef> mentions(IrExtern e) =>
        {
          for (final p in e.params) ...referencedConstants(p.binder.type),
          ...referencedConstants(e.type),
          if (e.value != null) ...referencedConstants(e.value!),
          // A projection after its constructor (since 0.85.0), which its
          // clause names. No cycle: a constructor's type mentions its
          // structure, never a projection of it.
          ?e.projection?.constructor,
        }..removeWhere(
          // Itself, in a recursive unfolding (since 0.88.0, a `match`'s
          // arms), which is no cycle to break: the checker unfolds it only
          // where the match reduces.
          (r) => !byRef.containsKey(r) || (r == e.ref && e.value is IrMatch),
        );
    // Whether [from] reaches [target] through the externs' mentions.
    bool reaches(ConstRef from, ConstRef target) {
      final seen = <ConstRef>{};
      final work = [from];
      while (work.isNotEmpty) {
        final r = work.removeLast();
        if (!seen.add(r)) continue;
        for (final m in mentions(byRef[r]!)) {
          if (m == target) return true;
          work.add(m);
        }
      }
      return false;
    }

    // Drop the unfoldings on a cycle, one at a time (each drop may break
    // other cycles too), until none is.
    var changed = true;
    while (changed) {
      changed = false;
      for (final e in byRef.values.toList()) {
        if (e.value != null && reaches(e.ref, e.ref)) {
          byRef[e.ref] = e.opaque;
          changed = true;
        }
      }
    }
    // Now acyclic: each extern after its mentions, depth first.
    final placed = <ConstRef>{};
    final ordered = <IrExtern>[];
    void place(ConstRef r) {
      if (!placed.add(r)) return;
      mentions(byRef[r]!).forEach(place);
      ordered.add(byRef[r]!);
    }

    for (final e in externs) {
      place(e.ref);
    }
    return ordered;
  }

  /// The projection extern [e] states (`projects field N of Ctor`, since
  /// 0.85.0) when its Lean constant is a structure's projection function
  /// (`PLift.down`) and the import has its constructor as an extern
  /// already (`PLiftUp`, where a statement builds the structure: only
  /// there does the reduction matter, so the import never grows for it).
  /// Null otherwise, or when the extern's parameters are not the
  /// structure's, the value, then (since 0.144.0, `F.obj X`) the field's own
  /// arguments (its implicit ones are Lean's, so they are), or the
  /// constructor has no such field. Called by [convert] after
  /// every declaration is converted.
  IrExternProjection? _projection(IrExtern e) {
    final p = _leanProjection(e.leanName);
    if (p == null) return null;
    final ctorRef = _externByLean[p.constructor];
    if (ctorRef == null) return null;
    final ctor = _externByRef[ctorRef];
    if (ctor == null || e.params.length < p.params + 1) return null;
    if (ctor.params.length <= p.params + p.field) return null;
    return IrExternProjection(
      ctorRef,
      p.field,
      arguments: e.params.length - p.params - 1,
    );
  }

  /// Whether an extern's unfolding is being converted ([_unfolding]):
  /// [_extern] then creates no extern, so an unfolding mentions only
  /// constants the import already has (it never grows the import).
  bool _convertingUnfolding = false;

  /// The constructors of the structures [_unfolding] converts written out,
  /// by Lean name, each with its number of arguments: `Equiv` (since
  /// 0.100.0), and category theory's (since 0.144.0; those of equivalences,
  /// adjunctions, limits and arrows of cones and comma objects since
  /// 0.145.0; monoid objects, and the arrows of these and of lax monoidal
  /// functors, since 0.147.0; these functors, and a type bundled with its
  /// structure, since 0.149.0; a module as an object of its category, which
  /// `ModuleCat.of` makes, since 0.152.0; a representation as one, which
  /// `Rep.of` makes, since 0.153.0), and since 0.158.0 a partially defined
  /// linear map and a series in a relation, whose domain and length their
  /// theorems compute; since 0.159.0 a first-order language, as the sum of two,
  /// and a dependent pair, as the objects of a center are. The exporter's
  /// `structureLiterals` (`ProofLangExport.lean`) lists the same.
  static const _structureLiterals = {
    'Equiv.mk': 6,
    'CategoryTheory.Functor.mk': 8,
    'CategoryTheory.NatTrans.mk': 8,
    'CategoryTheory.Iso.mk': 8,
    'CategoryTheory.Limits.Cone.mk': 7,
    'CategoryTheory.Limits.Cocone.mk': 7,
    'CategoryTheory.Comma.mk': 11,
    "CategoryTheory.Equivalence.mk'": 9,
    'CategoryTheory.Adjunction.mk': 10,
    'CategoryTheory.Limits.IsLimit.mk': 9,
    'CategoryTheory.Limits.IsColimit.mk': 9,
    'CategoryTheory.Limits.LimitCone.mk': 7,
    'CategoryTheory.Limits.ColimitCocone.mk': 7,
    'CategoryTheory.Limits.ConeMorphism.mk': 9,
    'CategoryTheory.Limits.CoconeMorphism.mk': 9,
    'CategoryTheory.CommaMorphism.mk': 13,
    'CategoryTheory.Mon.mk': 5,
    'CategoryTheory.AddMon.mk': 5,
    'CategoryTheory.Mon.Hom.mk': 7,
    'CategoryTheory.AddMon.Hom.mk': 7,
    'CategoryTheory.LaxMonoidalFunctor.Hom.mk': 10,
    'CategoryTheory.LaxMonoidalFunctor.mk': 8,
    'CategoryTheory.Bundled.mk': 3,
    'ModuleCat._mkInternal': 5,
    'SemimoduleCat._mkInternal': 5,
    'Rep._mkInternal': 8,
    'LinearPMap.mk': 13,
    'RelSeries.mk': 5,
    'FirstOrder.Language.mk': 2,
    'Sigma.mk': 4,
  };

  /// The first name components of what Mathlib builds from categories:
  /// category theory itself, and since 0.154.0 what is stated in its terms
  /// (since 0.157.0 representations and the homology of groups too). The
  /// exporter's `categoryRoots` lists the same. For [_isOfCategoryTheory].
  static const _categoryRoots = {
    'CategoryTheory',
    'AlgebraicGeometry',
    'TopCat',
    'HomologicalComplex',
    'ChainComplex',
    'CochainComplex',
    'Rep',
    'Representation',
    'groupHomology',
    'groupCohomology',
  };

  /// The first name components of what the values of category theory's
  /// definitions are made of besides category theory (since 0.158.0): spaces and
  /// their open sets, equivalences, arrows, and elements of a subtype. An
  /// unfolding of such a definition may add these. For [_newExtern].
  static const _categoryIngredients = {
    'Equiv',
    'EquivLike',
    'IsOpenMap',
    'Opposite',
    'Quiver',
    'Subtype',
    'TopologicalSpace',
    'Topology',
  };

  /// What a numeral at a type's own `1` or `0`, and its negation, are made of.
  /// Any unfolding may add these (since 0.162.0). For [_newExtern].
  static const _numeralForms = {
    'Neg.neg',
    'OfNat.ofNat',
    'One.toOfNat1',
    'Zero.toOfNat0',
  };

  /// Whether the Lean constant [lean] is one of Mathlib's category theory, or
  /// of what it states in terms of it ([_categoryRoots]). For
  /// [_isStructureLiteral], [_givesCategoryStructure] and [_unfolding].
  static bool _isOfCategoryTheory(String lean) =>
      _categoryRoots.contains(lean.split('.').first);

  /// Whether [c] is of category theory, or since 0.154.0 a functor defined
  /// elsewhere (`TopologicalSpace.Opens.map`, `Monotone.functor`): what is
  /// applied to one is read through its value. The exporter's
  /// `givesCategoryStructure`. For [_givesStructure].
  static bool _givesCategoryStructure(LeanDecl c) {
    if (_isOfCategoryTheory(c.name)) return true;
    var type = c.type;
    while (type is LeanPi) {
      type = type.body;
    }
    final (head, _) = _leanSpine(type);
    return head is LeanConst && head.name == 'CategoryTheory.Functor';
  }

  /// Whether [head] applied to [args] is a structure written out: one of
  /// [_structureLiterals], or since 0.154.0 any structure of category
  /// theory's (`ShortComplex.mk`), at all its arguments. The exporter's
  /// `isStructureLiteral`. For [_givesStructure] and [_unfolding].
  bool _isStructureLiteral(LeanExpr head, List<LeanExpr> args) =>
      head is LeanConst &&
      (_structureLiterals[head.name] == args.length ||
          _isOfCategoryTheory(head.name) &&
              export.constants[head.name]?.structureArguments == args.length);

  /// Definitions of category theory that stay opaque though their values could
  /// be written (since 0.154.0): Lean does not check that they unfold so. It
  /// cannot elaborate the value read from text (it takes the ends of an arrow
  /// between objects written out for others, or finds no instance where Mathlib
  /// gives one by hand), or runs out of time comparing the two
  /// (`LocallyRingedSpace.comp`). Told by Lean's own verdict on the modules
  /// that have them. For [_unfolding].
  static const _uncheckedUnfoldings = {
    'AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.isoRestrict',
    'AlgebraicGeometry.LocallyRingedSpace.comp',
    // At an instance a proof of theirs gives (since 0.158.0): that a map is an
    // isomorphism, which search does not find.
    'AlgebraicGeometry.Scheme.stalkMapIsoOfIsPullback',
    'AlgebraicGeometry.morphismRestrictOpensRange',
    'CategoryTheory.Arrow.squareToSnd',
    // At an instance of a functor their module defines (`LeftExtension
    // .precomp`), which is Mathlib's functor's, not the import's copy's.
    'CategoryTheory.Functor.LeftExtension.isUniversalOfPrecomp₂',
    'CategoryTheory.Functor.LeftExtension.isUniversalPostcomp₁Equiv',
    'CategoryTheory.Functor.LeftExtension.isUniversalPrecomp₂',
    'CategoryTheory.Functor.LeftExtension.isUniversalPrecompEquiv',
    'CategoryTheory.Functor.RightExtension.isUniversalPostcomp₁Equiv',
    'CategoryTheory.Functor.RightExtension.isUniversalPrecompEquiv',
    // The same (since 0.157.0): the colimit of a `restrictionLT`.
    'CategoryTheory.SmallObject.SuccStruct.Iteration.isColimit',
    'CategoryTheory.Limits.isSplitEpiCoequalizes',
    'CategoryTheory.Limits.isSplitMonoEqualizes',
    'CategoryTheory.yonedaAddMonFullyFaithful',
    'CategoryTheory.yonedaMonFullyFaithful',
    // Not of category theory (since 0.156.0): its `DecidableEq`, by
    // `Equiv.decidableEq`, search does not find.
    'FinEnum.ofEquiv',
  };

  /// Definitions of an imported module that stay Lean's constants (since
  /// 0.154.0). `AsModule M`, an abbreviation of a type, has instances a copy of
  /// it would not have; `SSet.Subcomplex.toSSetFunctor` unfolds, which a
  /// theorem needs, only where its arrows are Lean's `homOfLE`; and
  /// `FinEnum.ofEquiv` has no body Lean reads ([_uncheckedUnfoldings]). For
  /// [convert].
  static const _keptAsLeans = {
    'CommRing.Pic.AsModule',
    'FinEnum.ofEquiv',
    'SSet.Subcomplex.homOfLE',
  };

  /// Theorems whose statement, as the import writes it, Lean accepts only with
  /// more than its usual limit of heartbeats, which is raised for these alone
  /// (since 0.157.0; refused in 0.156.0): one statement past it fails the module
  /// it is in. Told by Lean's own verdict on the modules that have them. For
  /// [_theorem].
  static const _pastLeansTimeLimit = {
    'AlgebraicGeometry.AffineSpace.isoOfIsAffine_inv_appTop_coord',
  };

  /// Whether [lean] is a definition whose value is a structure written out
  /// ([_isStructureLiteral]), or an application of one that is
  /// (`uliftCoyoneda`, a `Functor.comp`; since 0.149.0). An unfolding may add
  /// such a definition of category theory to the externs (`coyoneda`, which is
  /// `yoneda.flip`, adds `Functor.flip`): the checker reduces what is applied
  /// to it only through both. For [_newExtern].
  bool _givesStructure(String lean) {
    var name = lean;
    // A definition's head is one Lean had before it, so this ends.
    while (true) {
      final c = export.constants[name];
      if (c == null || !_givesCategoryStructure(c)) return false;
      var body = c.value;
      while (body is LeanLam) {
        body = body.body;
      }
      if (body == null) return false;
      final (head, args) = _leanSpine(body);
      if (head is! LeanConst) return false;
      if (_isStructureLiteral(head, args)) return true;
      name = head.name;
    }
  }

  /// Set while [_unfolding] converts a structure written out
  /// ([_isStructureLiteral]): [_extern] then also adds a constructor
  /// (`Equiv.mk`) or a theorem (`Equiv.sigmaEquivProd._proof_1`, the
  /// auxiliary proofs Lean abstracts from the value), each an opaque extern
  /// whose type mentions only what the import already has. The checker
  /// reduces what is applied to the structure through that unfolding
  /// (`⇑(Equiv.sigmaEquivProd α β) a` to `(a.1, a.2)`, `F.op.obj X` to
  /// `op (F.obj (unop X))`).
  bool _convertingStructureLiteral = false;

  /// The Lean constant whose application is the whole value [_unfolding] is
  /// converting (`limit`, for `kernel`), or null: [_newExtern] may add it.
  String? _valueHead;

  /// Whether the value [_unfolding] is converting is a definition's of category
  /// theory (since 0.155.0): [_newExtern] may then add the proofs and the
  /// definitions of category theory it mentions.
  bool _unfoldingCategoryTheory = false;

  /// Set while [_extern] converts the type of a constant that tells cases
  /// apart (`WalkingPair.casesOn`, a `match`'s `f.match_1`): [_newExtern] then
  /// adds the constructors it mentions, which are what the checker tells the
  /// cases by, though an unfolding is being converted.
  bool _convertingCaseAnalysisType = false;

  /// What extern [e]'s Lean constant unfolds to, under its parameters
  /// (since 0.65.0), for `extern … unfolds to body`: its exported value
  /// (`Function.RightInverse g f := LeftInverse f g`, `OrderDual α := α`)
  /// with one leading λ per parameter, converted as a definition's body is.
  /// Null — the extern stays opaque, as before — when the constant is no
  /// definition with an exported value, is irreducible, uses Lean's
  /// compilation machinery,
  /// has fewer λs than parameters, or mentions a constant the import does
  /// not otherwise have (or a class it does not already read as one).
  /// Called by [convert] after every declaration is converted.
  IrTerm? _unfolding(IrExtern e) {
    final c = export.constants[e.leanName];
    if (c == null || c.kind != 'definition' || c.irreducible) return null;
    _unfoldingCategoryTheory = _givesCategoryStructure(c);
    if (_uncheckedUnfoldings.contains(c.name)) return null;
    // What tells cases apart the checker reduces by its type alone
    // (`Unifier._caseReduct`, since 0.150.0).
    if (_isCasesOn(c.name) || _isMatcher(c.name)) return null;
    // A structurally recursive definition (since 0.88.0): its equations as
    // a `match`, whatever its compiled value.
    // One by cases alone, whose equations tell constructors apart, has its
    // value's `casesOn` instead (since 0.150.0, `parallelPairObj`).
    if (c.equations case final equations?) {
      if (_equationsUnfolding(e, equations) case final unfolding?) {
        return unfolding;
      }
    }
    final value = c.value;
    if (value == null) return null;
    final scope = _Scope();
    var body = value;
    for (final p in e.params) {
      if (body is! LeanLam) {
        // A value that is a type or of category theory may leave its last
        // parameters to what it is (since 0.154.0): `Scheme.Cover K` is
        // `ZeroHypercover K`, both of which take the scheme covered.
        if (!_givesType(c.type) && !_isOfCategoryTheory(e.leanName)) {
          return null;
        }
        scope.push(
          p.binder.name,
          p.binder.type,
          instance: p.kind == ContextKind.instance,
        );
        body = LeanApp(leanLift(body, 1), LeanBVar(0));
        continue;
      }
      // Under the extern's own parameter names (since 0.108.0), which the
      // printer writes, as [_equationsUnfolding]'s are: a λ inside is then
      // named apart from them (`λ a' ∈ ℤ` beside a parameter `a`), where
      // the Lean λs' names (`inst`) let it take one (PL2014, shadowing).
      scope.push(
        p.binder.name,
        p.binder.type,
        instance: p.kind == ContextKind.instance,
      );
      body = body.body;
    }
    // A structure made from another's fields (since 0.155.0), `{ s with … }`,
    // is a `let` of `s`, which the conversion writes in place: `Spec R` is
    // `Scheme.mk` of a locally ringed space that is itself made so. Lean names
    // it by its structure (`__LocallyRingedSpace`), `__src` or `__spread.0`.
    while (body is LeanLet && body.name.startsWith('__')) {
      body = leanInstantiate(body.body, [body.value]);
    }
    // A structure written out (since 0.100.0, [_convertingStructureLiteral]):
    // `Equiv.mk` applied to its types, functions and proofs.
    body = _abbreviationWrittenOut(_bundledWrittenOut(body));
    final (head, args) = _leanSpine(body);
    final structureLiteral = _isStructureLiteral(head, args);
    // Lean does not unfold an irreducible definition (`rfl` fails on it).
    // A structure's proofs are the auxiliary theorems Lean abstracts
    // (`Equiv.sigmaEquivProd._proof_1`), cited as they are. Elsewhere
    // (since 0.146.0) one is no obstacle either: inside an instance left to
    // search it is not written (`LinearMap.BilinMap`'s `M →ₗ[R] M →ₗ[R] N`,
    // whose inner arrow's module takes one), and where it would be, it is not
    // otherwise imported, which refuses the unfolding ([_newExtern]). One
    // that is the whole instance is stated ([_externInstanceMissed]), so
    // refused too.
    // A definition by cases of category theory unfolds (since 0.150.0): the
    // functor `pair X Y` sends `.left` to `X` by `WalkingPair.casesOn`, and
    // what is stated of it takes an arrow from `X` for one from its value.
    if (_usesCompilationMachinery(
      value,
      e.leanName,
      proofAuxiliaries: false,
      // Nor does one by a pattern hide a type (since 0.153.0): `LTSeries α` is
      // `RelSeries {(a, b) : α × α | a < b}`, whose set matches on the pair.
      // Nor in a structure written out (since 0.158.0), as a series in it.
      caseAnalysis:
          !structureLiteral &&
          !_isOfCategoryTheory(e.leanName) &&
          !_givesType(c.type),
    )) {
      return null;
    }
    _convertingStructureLiteral = structureLiteral;
    _valueHead = head is LeanConst ? head.name : null;
    // A module's own operations (since 0.152.0), `ModuleCat.of`'s parameters,
    // stay written: they alone tell `M` over `R`, by restriction of scalars,
    // from the `M` over `S` it is made of (`Unifier._rebuiltStructure`).
    // A representation's module too (since 0.153.0).
    final isModuleObject =
        structureLiteral &&
        const {
          'ModuleCat._mkInternal',
          'SemimoduleCat._mkInternal',
          'Rep._mkInternal',
        }.contains((head as LeanConst).name);
    try {
      return _convertedUnfolding(
        () => _statingEveryInstance(isModuleObject, () => _term(body, scope)),
      );
    } finally {
      _convertingStructureLiteral = false;
      _valueHead = null;
    }
  }

  /// Whether a constant of the Lean type [type] gives a type (`Type u`, past
  /// its parameters), not a proposition nor an element: the exporter's
  /// `concludesInType`. For [_unfolding].
  static bool _givesType(LeanExpr type) {
    var t = type;
    while (t is LeanPi) {
      t = t.body;
    }
    return t is LeanSort && t.level is! LeanLevelZero;
  }

  /// Whether a constant of the Lean type [type] gives a proposition, past its
  /// parameters: a predicate. For [_newExtern].
  static bool _givesProposition(LeanExpr type) {
    var t = type;
    while (t is LeanPi) {
      t = t.body;
    }
    return t is LeanSort && t.level is LeanLevelZero;
  }

  /// [body] as the structure it is, where an abbreviation builds that and the
  /// import does not have the abbreviation otherwise (since 0.157.0): `Rep.of
  /// ρ`, the value of `Rep.ofDistribMulAction`, would be inlined to its
  /// constructor all the same ([_reducibleInlined]), which only a structure
  /// written out may add. Any other [body] as it is. For [_unfolding].
  LeanExpr _abbreviationWrittenOut(LeanExpr body) {
    final (head, args) = _leanSpine(body);
    if (head is! LeanConst || _externByLean.containsKey(head.name)) return body;
    final c = export.constants[head.name];
    final value = c?.value;
    if (c == null ||
        value == null ||
        !c.reducible ||
        !_isOfCategoryTheory(head.name) ||
        c.levelParams.length != head.levels.length) {
      return body;
    }
    final written = leanBeta(
      leanSubstLevels(value, Map.fromIterables(c.levelParams, head.levels)),
      args,
    );
    final (constructor, fields) = _leanSpine(written);
    return _isStructureLiteral(constructor, fields) ? written : body;
  }

  /// [body] with `Bundled.of C`, a type bundled with its structure, as the
  /// `Bundled.mk C _` Mathlib defines it as (since 0.150.0): `Cat.of C`'s
  /// value. `Bundled.of` is no extern: it takes an instance of a class that
  /// is itself a parameter (`[str : c α]`). Any other [body] as it is. For
  /// [_unfolding].
  LeanExpr _bundledWrittenOut(LeanExpr body) {
    final (head, args) = _leanSpine(body);
    if (head is! LeanConst || head.name != 'CategoryTheory.Bundled.of') {
      return body;
    }
    final c = export.constants[head.name];
    final value = c?.value;
    if (c == null ||
        value == null ||
        c.levelParams.length != head.levels.length) {
      return body;
    }
    return leanBeta(
      leanSubstLevels(value, Map.fromIterables(c.levelParams, head.levels)),
      args,
    );
  }

  /// A structurally recursive extern's unfolding (since 0.88.0): a `match`
  /// on the parameters at [equations]' discriminants, one arm per Lean
  /// equation lemma (`Nat.iterate`'s `0 ↦ x`, `k + 1 ↦ NatIterate(op, k,
  /// op(x))`), converted under the extern's parameters as [_unfolding]'s
  /// body is. Each arm's pattern variables are typed by its body's λ
  /// binders (its patterns' are the same). Null when an equation is not
  /// over all the parameters, or does not convert. Lean checks the arms
  /// (`lean_codegen.dart`'s `split <;> rfl`). For [_unfolding].
  IrTerm? _equationsUnfolding(IrExtern e, LeanEquations equations) {
    final n = e.params.length;
    if (equations.discriminants.any((i) => i >= n)) return null;
    // [x] past the parameters' and [vars] more λs, or null.
    LeanExpr? peel(LeanExpr x, int vars) {
      for (var i = 0; i < n + vars; i++) {
        if (x is! LeanLam) return null;
        x = x.body;
      }
      return x;
    }

    return _convertedUnfolding(() {
      final arms = <IrMatchArm>[];
      for (final arm in equations.arms) {
        final scope = _Scope();
        var body = arm.body;
        // The parameters under the extern's own names (not the Lean λs'),
        // which the printer writes: an arm variable is then named apart
        // from them, and never captures one (`a` against a parameter `a`).
        for (final p in e.params) {
          if (body is! LeanLam) throw const _Unsupported('equation arity');
          scope.push(
            p.binder.name,
            p.binder.type,
            instance: p.kind == ContextKind.instance,
          );
          body = body.body;
        }
        final vars = <IrBinder>[];
        for (var i = 0; i < arm.vars; i++) {
          if (body is! LeanLam) throw const _Unsupported('equation arity');
          final type = _term(body.type, scope);
          vars.add(IrBinder(scope.push(body.name, type), type));
          body = body.body;
        }
        if (arm.patterns.length != equations.discriminants.length) {
          throw const _Unsupported('equation patterns');
        }
        final patterns = [
          for (final p in arm.patterns)
            _term(
              peel(p, arm.vars) ?? (throw const _Unsupported('pattern')),
              scope,
            ),
        ];
        // Only patterns the checker reduces (`matchReduct`: a variable, a
        // numeral, `p + c` at ℕ). A constructor pattern's arms (`List`'s
        // `cons`) would never unfold, yet add a `split <;> rfl` check.
        bool isNat(IrTerm t) => t is IrConst && t.ref == Prelude.nat.ref;
        bool reducible(IrTerm p) => switch (p) {
          IrBVar(:final index) => index < arm.vars,
          IrNatLit(:final type) => isNat(type),
          IrBinary(
            op: IrBinaryOp.add,
            :final left,
            right: IrNatLit(:final type),
          ) =>
            isNat(type) && reducible(left),
          _ => false,
        };
        if (!patterns.every(reducible)) {
          throw const _Unsupported('equation pattern');
        }
        // The arm's variables must be its patterns' own, first met in
        // their binder order: the elaborator binds a pattern's names as it
        // meets them. An equation with more binders (a hypothesis, as an
        // overlapping pattern's has) has no such arm.
        final met = <int>[];
        for (final p in patterns) {
          visitTerm(p, (t, d) {
            if (t is IrBVar && t.index >= d && t.index - d < arm.vars) {
              final v = arm.vars - 1 - (t.index - d);
              if (!met.contains(v)) met.add(v);
            }
          });
        }
        for (var i = 0; i < arm.vars; i++) {
          if (met.length != arm.vars || met[i] != i) {
            throw const _Unsupported('equation variables');
          }
        }
        arms.add(IrMatchArm(vars, patterns, _term(body, scope)));
      }
      return IrMatch(
        [
          for (final i in equations.discriminants)
            IrBVar(n - 1 - i, e.params[i].binder.name),
        ],
        arms,
        e.type,
      );
    });
  }

  /// [convert] (an extern's unfolding, [_unfolding]'s or
  /// [_equationsUnfolding]'s) run with [_convertingUnfolding] set, or null
  /// when it is not given: it does not convert, or marks a class among the
  /// externs already there (nor, before 0.146.0, when it mentions an imported
  /// definition). What it added to the externs is then removed.
  IrTerm? _convertedUnfolding(IrTerm Function() convert) {
    final classesBefore = {..._classExterns};
    // An unfolding may add inductive types as externs ([_extern], since
    // 0.73.0); one not given adds none.
    final externsBefore = _externs.length;
    IrTerm? refused() {
      _removeExternsFrom(externsBefore);
      _classExterns.retainAll(classesBefore);
      return null;
    }

    _convertingUnfolding = true;
    try {
      final converted = convert();
      // Converting it marked a class among the externs already there: the
      // declarations' binders would read otherwise than they were
      // converted. Not given. (An extern it added may be one from the
      // start, [_extern]: no declaration read it otherwise.)
      final added = {for (final e in _externs.skip(externsBefore)) e.ref};
      if (_classExterns
          .difference(classesBefore)
          .any((r) => !added.contains(r))) {
        return refused();
      }
      // It may mention an imported definition (since 0.146.0): the printer
      // declares the extern after it ([ImportPrinter.declarationOrder]), and
      // no definition before it mentions the extern
      // ([_definitionsInOrder]).
      return converted;
    } on _Unsupported {
      return refused();
    } finally {
      _convertingUnfolding = false;
    }
  }

  /// `fun (self : S) => head args self`: the projection [head] given its
  /// structure's parameters [args] alone, η-expanded over the structure
  /// value, its binder typed from [head]'s exported type at [args] (`α × β`
  /// for `@Prod.fst α β`). Null when that type is not exported or has no
  /// binder left. For [_app] (since 0.74.0).
  LeanExpr? _projectionEtaExpanded(LeanConst head, List<LeanExpr> args) {
    var type = export.constants[head.name]?.type;
    for (final a in args) {
      if (type is! LeanPi) return null;
      type = leanInstantiate(type.body, [a]);
    }
    if (type is! LeanPi) return null;
    LeanExpr applied = head;
    for (final a in args) {
      applied = LeanApp(applied, leanLift(a, 1));
    }
    return LeanLam(
      type.name,
      LeanBinderInfo.defaultInfo,
      type.type,
      LeanApp(applied, const LeanBVar(0)),
    );
  }

  /// `fun x₁ … xₖ => head args x₁ … xₖ`: [head], a constant [_app]
  /// converts specially (an operator, `Set`, `Exists`, `Not`, …: every
  /// `need` of it), applied to [args] short of its arity by [missing]
  /// arguments, η-expanded, each binder typed from [head]'s exported type
  /// at the use's universe levels and the arguments before it
  /// (`Membership.mem α γ i s`, a predicate, is `fun (a : α) =>
  /// Membership.mem α γ i s a`, which converts to `λ a ↦ a ∈ s`).
  ///
  /// Only over explicit binders: a missing implicit or instance argument
  /// would become a λ binder that the conversion then drops (an operator
  /// leaves its type and instance to search), so the λ would ignore it
  /// where Lean's function uses it. Null then, or when the type is not
  /// exported, its level parameters do not match the use's, or it has too
  /// few binders. For [_app]'s `need` (since 0.93.0), as
  /// [_projectionEtaExpanded] is for projections.
  LeanExpr? _operatorEtaExpanded(
    LeanConst head,
    List<LeanExpr> args,
    int missing,
  ) {
    final c = export.constants[head.name];
    if (c == null || c.levelParams.length != head.levels.length) return null;
    LeanExpr? type = leanSubstLevels(c.type, {
      for (var i = 0; i < c.levelParams.length; i++)
        c.levelParams[i]: head.levels[i],
    });
    for (final a in args) {
      if (type is! LeanPi) return null;
      type = leanInstantiate(type.body, [a]);
    }
    // The binders, each under those before it, as in the Π.
    final binders = <LeanPi>[];
    for (var i = 0; i < missing; i++) {
      if (type is! LeanPi || type.info != LeanBinderInfo.defaultInfo) {
        return null;
      }
      binders.add(type);
      type = type.body;
    }
    LeanExpr body = head;
    for (final a in args) {
      body = LeanApp(body, leanLift(a, missing));
    }
    for (var i = 0; i < missing; i++) {
      body = LeanApp(body, LeanBVar(missing - 1 - i));
    }
    for (final b in binders.reversed) {
      body = LeanLam(b.name, LeanBinderInfo.defaultInfo, b.type, body);
    }
    return body;
  }

  /// While an extern's unfolding is converted ([_unfolding]), [head]
  /// applied to [args] with [head] inlined, or null: when [head] is a
  /// reducible definition (`@[reducible]`, an `abbrev`) the import does not
  /// otherwise have, its value at the use's universe levels, β-reduced
  /// (since 0.73.0). `DecidableLE α`'s value is `DecidableRel (· ≤ ·)`,
  /// whose own is `(a b : α) → Decidable (a ≤ b)`: so `DecidableLE`
  /// unfolds to a function type, which a hypothesis of it applied needs
  /// (`h(a, b)`), without the import gaining a `DecidableRel` extern.
  /// Lean's `whnfR` unfolds exactly these. For [_app].
  LeanExpr? _reducibleInlined(LeanConst head, List<LeanExpr> args) {
    if (!_convertingUnfolding || _externByLean.containsKey(head.name)) {
      return null;
    }
    if (knownConstants.containsKey(head.name) ||
        _stdByLean.containsKey(head.name) ||
        _definitionByLean.containsKey(head.name)) {
      return null;
    }
    final c = export.constants[head.name];
    final value = c?.value;
    if (c == null || value == null) return null;
    // `T.casesOn` stays itself (since 0.150.0): the checker reduces it, not
    // the `T.rec` it abbreviates. A `match`'s own constant is inlined to the
    // `casesOn`s it is where these are all of it: `match x with | ⟨.left⟩ =>
    // …` looks at a constructor inside another, which only they tell apart.
    if (_isCasesOn(c.name)) return null;
    if (_isMatcher(c.name)) {
      if (_leanConstantNames(value).any(_carriesEquation)) return null;
    } else if (!c.reducible) {
      return null;
    }
    if (c.levelParams.length != head.levels.length) return null;
    // A projection function in a structure written out (since 0.100.0,
    // [_convertingStructureLiteral]), and since 0.158.0 in any unfolding: an
    // extern of its own, which projects its field ([_projection]), as
    // anywhere else. Inlined, its value is a kernel projection (`Prod.fst`'s
    // `self.1`), which does not convert: `PreOneHypercover.I₁'`, a type of
    // pairs, had no unfolding for it.
    if (c.projection != null) return null;
    final inlined = leanBeta(
      leanSubstLevels(value, {
        for (var i = 0; i < c.levelParams.length; i++)
          c.levelParams[i]: head.levels[i],
      }),
      args,
    );
    // What an abbreviation the value is stands for is then the value's head
    // ([_valueHead]): `kernel f` is `equalizer f 0`, a `limit`.
    if (head.name == _valueHead) {
      final (inner, _) = _leanSpine(inlined);
      if (inner is LeanConst) _valueHead = inner.name;
    }
    return _isMatcher(c.name) ? leanBetaWithin(inlined) : inlined;
  }

  /// Whether [lean] is an inductive type's `casesOn`, which the checker
  /// reduces at a constructor (`Unifier._caseReduct`). For
  /// [_reducibleInlined] and [_newExtern].
  static bool _isCasesOn(String lean) => lean.endsWith('.casesOn');

  /// Whether [lean] is the constant Lean makes of a `match` (`f.match_1`),
  /// which the checker reduces too. For [_reducibleInlined] and [_newExtern].
  static bool _isMatcher(String lean) => _matcherName.hasMatch(lean);

  static final _matcherName = RegExp(r'\.match_\d+$');

  /// Whether the Lean constant [lean] carries equations through a `match` on
  /// an indexed family (`(f : x ⟶ y)` of `WalkingMultispan.Hom`): such a
  /// `match` reads better, and reduces, as its own constant. For
  /// [_reducibleInlined].
  static bool _carriesEquation(String lean) =>
      lean.startsWith('Eq.') || lean.startsWith('HEq') || lean == 'Eq';

  /// The Lean names of the classes the constants [e] mentions return, past
  /// their parameters (`OrderBot` for `BoundedOrder.toOrderBot`, `Bot` for
  /// `OrderBot.toBot`): the classes an instance term passes through, its
  /// projection chain (since 0.120.0). A constant whose result is no
  /// constant applied adds nothing. For [_externInstanceMissed]'s mixin
  /// competitors.
  Set<String> _resultClassNames(LeanExpr e) => {
    for (final name in _leanConstantNames(e))
      if (export.constants[name]?.type case final type?)
        if (_leanSpine(_leanPiBody(type)).$1 case LeanConst(:final name)) name,
  };

  /// [type] past its leading Πs. For [_resultClassNames].
  static LeanExpr _leanPiBody(LeanExpr type) {
    var t = type;
    while (t is LeanPi) {
      t = t.body;
    }
    return t;
  }

  /// The names of the constants [e] mentions. For [convert]'s choice of an
  /// `abbrev`'s form, [_usesCompilationMachinery] and
  /// [_refuseClassicalInstance]. Without those of a numeral's instance
  /// (`@OfNat.ofNat ENNReal 2 inst`) unless [numeralInstances].
  static Set<String> _leanConstantNames(
    LeanExpr e, {
    bool numeralInstances = true,
  }) {
    final names = <String>{};
    void walk(LeanExpr x) {
      switch (x) {
        case LeanConst(:final name):
          names.add(name);
        case LeanApp():
          final (h, args) = x.spine;
          walk(h);
          final numeral =
              !numeralInstances &&
              h is LeanConst &&
              h.name == 'OfNat.ofNat' &&
              args.length > 2 &&
              args[1] is LeanNatLit;
          for (final (i, a) in args.indexed) {
            if (!numeral || i != 2) walk(a);
          }
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          walk(type);
          walk(body);
        case LeanLet(:final type, :final value, :final body):
          walk(type);
          walk(value);
          walk(body);
        case LeanProj(:final target):
          walk(target);
        default:
          break;
      }
    }

    walk(e);
    return names;
  }

  /// Whether [e] mentions [self] or the auxiliary constants Lean compiles
  /// recursion and pattern matching into, or (unless not [proofAuxiliaries],
  /// since 0.100.0 for [_unfolding]'s structure written out, since 0.146.0
  /// for all of its bodies) the
  /// auxiliary theorems it abstracts proofs into (`._proof_1`). Not one a
  /// numeral's instance mentions (since 0.145.0: that `2` is at least two,
  /// in `EuclideanSpace 𝕜 n := PiLp 2 …`): ProofLang writes the numeral alone.
  /// Nor, unless [caseAnalysis], what tells cases apart without recursion
  /// ([_isCasesOn], [_isMatcher]; since 0.150.0 for [_unfolding]'s bodies in
  /// category theory).
  static bool _usesCompilationMachinery(
    LeanExpr e,
    String self, {
    bool proofAuxiliaries = true,
    bool caseAnalysis = true,
  }) {
    final names = _leanConstantNames(e, numeralInstances: false);
    return names.any(
      (n) =>
          n == self ||
          (n.contains('.match_') && (caseAnalysis || !_isMatcher(n))) ||
          n.endsWith('.brecOn') ||
          n.endsWith('.rec') ||
          n.endsWith('.recOn') ||
          (caseAnalysis && _isCasesOn(n)) ||
          n.endsWith('.below') ||
          n.startsWith('WellFounded.') ||
          n.contains('._private.') ||
          n.contains('._unsafe_rec') ||
          // Well-founded and mutual recursion helpers, proof auxiliaries.
          n.contains('._unary') ||
          n.contains('._mutual') ||
          (proofAuxiliaries && n.contains('._proof_')),
    );
  }

  /// A telescope entry for a Lean binder: implicit binders stay implicit
  /// (`{α: Type}`), instance binders become instance entries — supported
  /// for the prelude's classes, which ProofLang recognises as classes.
  /// [isProp] is whether [domain] is a proposition, decided under the scope
  /// *before* this binder is pushed (its de Bruijn indices are relative to
  /// that scope).
  IrContextEntry _parameter(
    String name,
    IrTerm domain,
    LeanBinderInfo info,
    bool isProp,
    String owner,
  ) {
    if (info == LeanBinderInfo.instImplicit) {
      // A family of instances too (`[∀ a, Decidable (p a)]`, since 0.71.0).
      final (head, _) = appSpine(_classBody(domain));
      final isPreludeClass =
          head is IrConst && Prelude.byRef(head.ref)?.kind == StdKind.typeClass;
      // A class outside the prelude is imported as an `extern class`.
      final isExternClass =
          head is IrConst && _externs.any((e) => e.ref == head.ref);
      if (!isPreludeClass && !isExternClass) {
        throw _Unsupported(
          '$owner has an instance parameter whose class cannot be named',
        );
      }
      if (isExternClass) _classExterns.add(head.ref);
      return IrContextEntry(IrBinder(name, domain), ContextKind.instance);
    }
    if (!info.isExplicit) {
      return IrContextEntry(
        IrBinder(name, domain, info: BinderInfo.implicit),
        // An implicit proof is a hypothesis too (since 0.137.0), as the
        // elaborator reads it: `{re₁: RingHomInvPair(σ, σ')}` of
        // `LinearEquiv.symm`. A declaration's hash tells the kinds apart, so
        // an extern with one was refused.
        isProp ? ContextKind.hypothesis : ContextKind.variable,
      );
    }
    return IrContextEntry(
      IrBinder(name, domain),
      isProp ? ContextKind.hypothesis : ContextKind.variable,
    );
  }

  /// Whether [body], under an `∃`'s variable, begins with a condition on that
  /// variable alone, `x ∈ S ∧ …` or `x ≤ e ∧ …`, which the printer writes in the
  /// binder (`∃ x ∈ S: …`, [ImportPrinter]). For [_app]'s `Exists` (since
  /// 0.162.0).
  static bool _isConditioned(IrTerm body) {
    if (body
        case IrBinary(
          op: IrBinaryOp.and,
          left: IrBinary(:final op, :final left, :final right),
        )
        when op.opClass == IrOpClass.relation) {
      bool isVariable(IrTerm t) => t is IrBVar && t.index == 0;
      return isVariable(left) && !hasLooseBVar(right, 0) ||
          isVariable(right) && !hasLooseBVar(left, 0);
    }
    return false;
  }

  /// Records the class of the instance binder type [domain] (`Lattice(α)`)
  /// as an `extern class` when it is one of this import's externs: the
  /// printed binder is then an instance, as Lean's is. For [_term]'s
  /// instance quantifiers and [_theorem]'s instance entries ([_parameter]
  /// does the same for definitions' parameters).
  void _markClassExtern(IrTerm domain) {
    final (head, _) = appSpine(_classBody(domain));
    if (head is IrConst && _externs.any((e) => e.ref == head.ref)) {
      _classExterns.add(head.ref);
    }
  }

  /// The extern for Lean constant [lean], creating it on first use. [decl]
  /// supplies its type when it is an exported declaration rather than a
  /// constant one mentions.
  ConstRef _extern(String lean, {LeanDecl? decl}) {
    final existing = _externByLean[lean];
    if (existing != null) return existing;
    // Its type is no part of the definition whose body mentions it first
    // (since 0.129.0): read as one, its `≤` would state its instance there
    // and not elsewhere, one constant with two signatures.
    final inDefinitionBody = _convertingDefinitionBody;
    final inCaseAnalysisType = _convertingCaseAnalysisType;
    _convertingDefinitionBody = false;
    try {
      return _statingEveryInstance(false, () {
        // Only of its own type: a constructor's may mention others.
        _convertingCaseAnalysisType = _isCasesOn(lean) || _isMatcher(lean);
        return _newExtern(lean, decl, inCaseAnalysisType: inCaseAnalysisType);
      });
    } finally {
      _convertingDefinitionBody = inDefinitionBody;
      _convertingCaseAnalysisType = inCaseAnalysisType;
    }
  }

  /// Creates the extern for [lean], of [decl]'s type when given: [_extern]'s
  /// first use of it. [inCaseAnalysisType]: whether the type of a constant
  /// that tells cases apart mentions it ([_convertingCaseAnalysisType]).
  ConstRef _newExtern(
    String lean,
    LeanDecl? decl, {
    required bool inCaseAnalysisType,
  }) {
    final c = decl ?? export.constants[lean];
    // An unfolding adds no definition the import does not otherwise have
    // ([_unfolding]): a reducible one it meets is inlined there
    // ([_reducibleInlined]), any other refuses it. Since 0.73.0 it may add
    // an inductive type (`Decidable`, in `DecidableRel r`'s `(a b) →
    // Decidable (r a b)`): an opaque extern, with no unfolding of its own
    // to convert in turn. Not a constructor or anything else: `Unique.mk`'s
    // signature, for one, did not read back, a warning for an extern no
    // declaration needed.
    // Since 0.100.0 a structure written out may add its constructor and
    // auxiliary proofs ([_convertingStructureLiteral]), and the definitions
    // their types mention (`Function.LeftInverse`); [convert] then computes
    // their own unfoldings in turn, as for the externs there before. A
    // refused unfolding removes them again ([_convertedUnfolding]).
    // Since 0.149.0 any may add a definition of category theory that gives a
    // structure ([_givesStructure]), and since 0.154.0 a category
    // (`commaCategory`, of whose objects `Over.forget` is a functor).
    final addable = switch (c?.kind) {
      'inductive' => true,
      'definition' when _givesStructure(lean) => true,
      // And a structure's projection (since 0.158.0), which is not inlined
      // ([_reducibleInlined]).
      'definition' when c!.projection != null => true,
      'definition' when c!.instanceReducible && _isOfCategoryTheory(lean) =>
        true,
      // And the proofs Lean abstracts from its definitions' values, written
      // out or not (since 0.154.0): `KernelFork.ofι i w` is `Fork.ofι i
      // (KernelFork.ofι._proof_1 i w)`.
      'theorem' when lean.contains('._proof_') && _isOfCategoryTheory(lean) =>
        true,
      // And what a definition of category theory is, as a whole (since
      // 0.154.0): `kernel f` is `limit (parallelPair f 0)`.
      'definition' when lean == _valueHead && _isOfCategoryTheory(lean) => true,
      // And in a definition of category theory's value (since 0.155.0), a proof
      // written there, and a definition it is made of: `cokernel.desc f k h` is
      // the `desc` of `cokernelIsCokernel f` at a cofork whose equation is an
      // `Eq.trans`, and `RightHomologyData.ofEpiOfIsIsoOfMono φ h` the opposite
      // of the left data of `h.op`.
      'theorem' when _unfoldingCategoryTheory => true,
      'definition' when _unfoldingCategoryTheory && _isOfCategoryTheory(lean) =>
        true,
      // And of spaces, equivalences and the like (since 0.158.0), which such a
      // value is as often made of: `Opens.toScheme U` restricts a scheme along
      // `Opens.inclusion' U`.
      'definition' || 'constructor'
          when _unfoldingCategoryTheory &&
              _categoryIngredients.contains(lean.split('.').first) =>
        true,
      // A predicate too, which a proof there is of: `IsOpenMap f`.
      'definition'
          when _unfoldingCategoryTheory && _givesProposition(c!.type) =>
        true,
      // And a point of a diagram's shape, which is no structure's constructor:
      // `WalkingParallelPair.one`; or an object made of a type, `TopCat.of U`,
      // and an open set of a set, `Opens.mk (range f) _`.
      'constructor'
          when _unfoldingCategoryTheory &&
              (_isOfCategoryTheory(lean) && c!.type is LeanConst ||
                  lean == 'TopCat.of' ||
                  lean == 'TopologicalSpace.Opens.mk') =>
        true,
      // And what makes a numeral of a type's own `1` and `0` (since 0.162.0):
      // `Quaternion R`, over any `[Zero R] [One R] [Neg R]`, is
      // `QuaternionAlgebra R (-1) 0 (-1)`.
      'definition' when _numeralForms.contains(lean) => true,
      // What tells cases apart, and the constructors its type is about (since
      // 0.150.0).
      'definition' when _isCasesOn(lean) || _isMatcher(lean) => true,
      'constructor' when inCaseAnalysisType => true,
      'constructor' || 'theorem' || 'definition' => _convertingStructureLiteral,
      _ => false,
    };
    if (_convertingUnfolding && !addable) {
      throw _Unsupported('$lean is not otherwise imported');
    }
    if (c == null) throw _Unsupported('no type exported for $lean');
    // `extern … = Lean.Name` spells the Lean name in ProofLang, since 0.64.0
    // quoted when a part is no ProofLang identifier (`= "Bool.true"`). A
    // part Lean source cannot write (a private or hygienic name's numeric
    // or `_hyg` parts) has no spelling at all.
    if (!lean.split('.').every(isLeanNamePart)) {
      throw _Unsupported('$lean has no ProofLang spelling');
    }
    // An eliminator (`Eq.rec`, `Option.rec`: an implicit `motive`) imports
    // since 0.82.0: its uses state the motive by name (`EqRec{motive :=
    // m}`), which neither checker infers, and the generated Lean gives it
    // with every argument (`@Eq.rec α a m …`); `motiveParameter`. It was
    // refused before (since 0.52.0 its type printed, but no use
    // elaborated).
    final levelParams = knownLevelParams != null
        ? knownLevelParams![lean] ?? const <String>[]
        : _usedUnfixedResolved.contains(lean)
        ? c.levelParams
        : _statedLevelParams(c);
    for (final u in levelParams) {
      if (!isProofLangIdentifier(u)) throw _Unsupported('the universe name $u');
    }
    final scope = _Scope();
    final params = <IrContextEntry>[];
    var type = c.type;
    while (type is LeanPi) {
      final pi = type;
      // A premise with implicit binders of its own (`le : ∀ ⦃x y⦄, …`)
      // keeps them (since 0.77.0; refused since 0.57.0), as a theorem's
      // does ([_theorem]).
      // An output parameter (`DFunLike`'s `α : outParam (Sort u)`) keeps
      // its mark (since 0.95.0), `outParam(Sort(u))`: the elaborator gives
      // a stated instance once the class's inputs are known, as Lean does.
      // Erased everywhere else ([_app]), and by the hash. Only `outParam`:
      // Lean's search waits for a `semiOutParam` argument as for an input
      // (it only orders instances), so its mark is erased as before. Not
      // on an instance binder (`[outParam <| AddGroup G]`, `AddTorsor`'s):
      // its class is what it is read by.
      final (outHead, outArgs) = _leanSpine(pi.type);
      final isOutput =
          outHead is LeanConst &&
          outHead.name == 'outParam' &&
          outArgs.length == 1 &&
          pi.info != LeanBinderInfo.instImplicit;
      // Read (a proposition? a class?) and scoped unmarked: later binders'
      // kinds are read off the scope's types; only the parameter itself
      // carries the mark.
      final domain = _term(pi.type, scope);
      final isProp = _isHypothesis(domain, scope);
      final name = scope.push(
        _binderName(pi.name) == 'x' ? 'a' : pi.name,
        domain,
        instance: pi.info == LeanBinderInfo.instImplicit,
      );
      final parameter = _parameter(name, domain, pi.info, isProp, lean);
      params.add(
        isOutput
            ? IrContextEntry(
                parameter.binder.withType(
                  IrApp(Prelude.outParam.term, parameter.binder.type),
                ),
                parameter.kind,
                span: parameter.span,
              )
            : parameter,
      );
      type = pi.body;
    }
    final result = _term(type, scope);
    // An implicit `motive` the uses can state only when it is a family
    // heading the result ([motiveParameter]: the printer's `{motive := m}`,
    // the generator's `@` form). Another (`Nat.below`'s, whose result is a
    // sort, or a `{motive : Prop}`) no checker infers and none states: what
    // uses it is not imported, as every eliminator was before 0.82.0.
    if (params.any(
      (p) => p.binder.name == 'motive' && p.binder.info != BinderInfo.explicit,
    )) {
      var pi = result;
      for (final p in params.reversed) {
        pi = IrPi(p.binder, pi);
      }
      if (motiveParameter(pi) == null) {
        throw _Unsupported(
          '$lean is an eliminator whose motive cannot be stated',
        );
      }
    }
    final ref = ConstRef(module, _declName(lean, keepNamespace: true));
    final ext = IrExtern(
      ref,
      params: params,
      type: result,
      leanName: lean,
      leanModule: c.module,
      levelParams: levelParams,
    );
    _externs.add(ext);
    _externByRef[ref] = ext;
    _externByLean[lean] = ref;
    if (_leanProjection(lean) != null) _projectionExterns.add(ref);
    // A constant a prelude entry stands for, at its type (`Set.image`
    // applied short: `SetImage(f)`), has the entry's identity, as the
    // elaborator gives the printed extern (since 0.90.0; before, the two
    // hashes differed and the self-check refused what used it).
    _hashes[ref] =
        Prelude.identityOfExtern(lean, closePi(params, result)) ??
        _hasher.hashDecl(ext);
    // A class some declaration takes as an instance is one from the start,
    // so every declaration reads its binders alike (since 0.60.0).
    if (_instanceClassesResolved.contains(lean)) _classExterns.add(ref);
    return ref;
  }

  /// The universe parameters the extern of [c] declares (since 0.142.0), each
  /// of its uses then stating a level for every one: all of [c]'s, in Lean's
  /// order, when a use would leave one for Lean to find where it may not;
  /// none otherwise, Lean inferring them from the sorts ProofLang prints or
  /// from where the constant is used, as before.
  ///
  /// One is needed for
  /// - a level [c]'s type does not mention (`Small.{w, v} (α : Type v) :
  ///   Prop`, "equivalent to a type in `Type w`"): `Small(α)` does not say
  ///   which is meant;
  /// - one no parameter's type fixes ([_fixedLevels]): `Cardinal.{u} : Type
  ///   (u + 1)`, `Cardinal.lift.{v, u} (c : Cardinal.{u}) :
  ///   Cardinal.{max u v}`. Between two such constants Lean is left with
  ///   `max ?u ?v =?= max u v`, "stuck at solving universe constraint";
  /// - a theorem's level that Lean loses when it reduces the statement
  ///   ([_undeterminedLevels]), or that ties a constant's to a sort
  ///   ([_tiedLevel]). What used such a theorem was refused before.
  ///
  /// For [_newExtern], the uses ([_term]) and [convert]'s definitions.
  List<String> _statedLevelParams(LeanDecl c) =>
      _statedLevelParamsCache[c.name] ??= () {
        final needed = c.kind == 'theorem'
            ? _undeterminedLevels(c.type, c.levelParams).isNotEmpty ||
                  _tiedLevel(c.type) != null ||
                  !_mentionsEveryLevel(c)
            : !_fixedLevels(c.type).containsAll(c.levelParams) ||
                  _onlySearchFixesLevel(c);
        return needed ? c.levelParams : const <String>[];
      }();

  /// Whether a universe parameter of [c] is fixed by no parameter but an
  /// instance's of a class that states its levels itself (since 0.147.0):
  /// `WellPowered.{w, v, u} (C : Type u) [Category.{v} C] [LocallySmall.{w} C]
  /// : Prop`. Lean's search looks for `LocallySmall.{?w} C` and settles no
  /// `?w`, and the result, a sort, does not show it ("stuck at solving
  /// universe constraint").
  ///
  /// Since 0.149.0 also where the result is no sort, whether or not it shows
  /// the level: `FunctorToTypes.shrink.{w} F [Small.{w} F] : C ⥤ Type w`. Lean
  /// searches before it compares the result's type, so with two such instances
  /// at hand it takes the last (`shrink.{w} F ⋙ uliftFunctor ≅ shrink.{max w
  /// w''} F`). There only for a class of propositions, of which one type may
  /// have an instance at each level: the levels of a structure on it, its
  /// `Category.{v}`, come with it.
  ///
  /// Since 0.152.0 also a type's own level, where some declaration has two
  /// instances of such a class that differ in it ([_rivalLevelClassesResolved]):
  /// `Abelian.Ext.{w} X Y n : Type w`, of `[HasExt.{w} C]`, in `Ext.chgUniv
  /// [HasExt.{w} C] [HasExt.{w'} C] : Ext.{w} X Y n ≃ Ext.{w'} X Y n`.
  ///
  /// Since 0.159.0 also the level of a result that may be a proposition or a
  /// type (`HasEquiv.Equiv : α → α → Sort v`, `≈`): which it is its place does
  /// not tell, and `f ≈ g → …` is read as a type where it is not known. For
  /// [_statedLevelParams].
  bool _onlySearchFixesLevel(LeanDecl c) {
    final result = _leanPiBody(c.type);
    final fixed = <String>{};
    final hasRivals = _instanceClassNames(c.type)
        .any(_rivalLevelClassesResolved.contains);
    // A type's own level (`Shrink.{w} α : Type w`) its place gives first.
    if (result is LeanSort && !hasRivals && result.level is! LeanLevelParam) {
      _collectLevelParams(result, fixed, constants: true);
    }
    for (var t = c.type; t is LeanPi; t = t.body) {
      final (head, arguments) = _leanSpine(t.type);
      final declared = head is LeanConst ? export.constants[head.name] : null;
      final searched =
          t.info == LeanBinderInfo.instImplicit &&
          declared != null &&
          declared.name != c.name &&
          (result is LeanSort || _isPropClassNamed(declared.name)) &&
          _statedLevelParams(declared).isNotEmpty;
      for (final e in searched ? arguments : [t.type]) {
        _collectLevelParams(e, fixed, constants: true, solvable: true);
      }
    }
    return !fixed.containsAll(c.levelParams);
  }

  /// The names of the classes the instance parameters of [type] are of, but
  /// families'. For [_onlySearchFixesLevel].
  static Set<String> _instanceClassNames(LeanExpr type) => {
    for (var t = type; t is LeanPi; t = t.body)
      if (t.info == LeanBinderInfo.instImplicit)
        if (_leanSpine(t.type).$1 case LeanConst(:final name)) name,
  };

  /// The classes of propositions of which some declaration of the export takes
  /// two instances at the same variables and at different levels (since
  /// 0.152.0): `[HasExt.{w} C] [HasExt.{w'} C]`. Resolved once, on first use.
  /// For [_onlySearchFixesLevel].
  late final Set<String> _rivalLevelClassesResolved = () {
    final rivals = <String>{};
    for (final d in [...export.declarations, ...export.constants.values]) {
      // Each class with its arguments, variables given by the position of
      // their binder, and the levels of its first instance.
      final seen = <(String, String), Set<String>>{};
      var position = 0;
      for (var t = d.type; t is LeanPi; t = t.body, position++) {
        if (t.info != LeanBinderInfo.instImplicit) continue;
        final (head, args) = _leanSpine(t.type);
        if (head is! LeanConst || !_isPropClassNamed(head.name)) continue;
        if (!args.every((a) => a is LeanBVar)) continue;
        final at = [for (final a in args) position - (a as LeanBVar).index];
        final levels = <String>{};
        _collectLevelParams(head, levels, constants: true);
        final first = seen[(head.name, '$at')] ??= levels;
        if (first.length != levels.length || !first.containsAll(levels)) {
          rivals.add(head.name);
        }
      }
    }
    return rivals;
  }();

  /// [_statedLevelParams] by Lean name: asked at every use of a constant, and
  /// each answer walks its whole type.
  final Map<String, List<String>> _statedLevelParamsCache = {};

  /// Whether a use of [c] given [arguments] arguments leaves out one that
  /// would fix a level of its result (since 0.142.0): `Function.Surjective
  /// Ordinal.pred`, whose `Ordinal.{u}` only an argument of `pred` fixes. For
  /// [_usedUnfixedResolved] and the uses ([_term]), which then state it. Only
  /// where [c]'s type is of a constant that states its levels: another's use
  /// (`Surjective id`) is as it was.
  bool _leavesLevelUnfixed(LeanDecl c, int arguments) {
    if (c.levelParams.isEmpty || c.type is! LeanPi) return false;
    if (_fixedLevels(
      c.type,
      parameters: arguments,
    ).containsAll(c.levelParams)) {
      return false;
    }
    return _leanConstantNames(c.type).any((name) {
      final mentioned = export.constants[name];
      return mentioned != null && _statedLevelParams(mentioned).isNotEmpty;
    });
  }

  /// The Lean constants with a use that leaves a level unfixed
  /// ([_leavesLevelUnfixed]) anywhere in the export's declarations: their
  /// externs declare their levels, for those uses to state. Resolved once,
  /// before any declaration is converted, so an extern does not depend on
  /// which use made it. For [_newExtern].
  late final Set<String> _usedUnfixedResolved = () {
    final names = <String>{};
    // [arguments] is how many [e] is applied to.
    void walk(LeanExpr e, [int arguments = 0]) {
      switch (e) {
        case LeanConst(:final name):
          final c = export.constants[name];
          if (c != null &&
              !names.contains(name) &&
              _leavesLevelUnfixed(c, arguments)) {
            names.add(name);
          }
        case LeanApp(:final fn, :final arg):
          walk(fn, arguments + 1);
          walk(arg);
        case LeanPi(:final type, :final body) ||
            LeanLam(:final type, :final body):
          walk(type);
          walk(body);
        case LeanLet(:final type, :final value, :final body):
          walk(type);
          walk(value);
          walk(body);
        case LeanProj(:final target):
          walk(target);
        default:
      }
    }

    for (final d in export.declarations) {
      walk(d.type);
      if (d.value case final v?) walk(v);
    }
    return names;
  }();

  /// Whether [c]'s type mentions each of its universe parameters. For
  /// [_statedLevelParams].
  static bool _mentionsEveryLevel(LeanDecl c) {
    final mentioned = <String>{};
    _collectLevelParams(c.type, mentioned, constants: true);
    return mentioned.containsAll(c.levelParams);
  }

  /// The universe parameters the parameters of a constant of type [type] fix
  /// at a use: those that are, up to a successor, the level of a sort or of a
  /// constant in a parameter's type (`Type u`, `Cardinal.{u}`). Not one only
  /// inside a `max`, which another level may hide. With [parameters], those
  /// of that many first ones. For [_statedLevelParams] and
  /// [_leavesLevelUnfixed].
  static Set<String> _fixedLevels(LeanExpr type, {int? parameters}) {
    final fixed = <String>{};
    var i = 0;
    for (var t = type; t is LeanPi; t = t.body) {
      if (parameters != null && i++ >= parameters) break;
      _collectLevelParams(t.type, fixed, constants: true, solvable: true);
    }
    return fixed;
  }

  /// A constant the theorem's statement [type] uses at a universe that the
  /// constant's own parameters do not fix, and that a sort of [type] also
  /// mentions, or null (since 0.134.0): `ULift.{u_2, u_1} X` beside `Y :
  /// Type u_2` (`ContinuousMap.uliftEquiv._proof_2`). Printed `ULift(X)`,
  /// Lean gives that universe a name of its own, and the constant does not
  /// have the more general type claimed for it. One no sort mentions stays
  /// general in Lean's statement too. For [_extern].
  ({String constant, String level})? _tiedLevel(LeanExpr type) {
    final named = <String>{};
    _collectLevelParams(type, named, constants: false);
    ({String constant, String level})? tied;
    void walk(LeanExpr x) {
      if (tied != null) return;
      switch (x) {
        case LeanConst(:final name, :final levels):
          final c = export.constants[name];
          if (c == null || c.levelParams.length != levels.length) return;
          final fixed = <String>{};
          for (var t = c.type; t is LeanPi; t = t.body) {
            _collectLevelParams(t.type, fixed, constants: true);
          }
          // Only a constant whose result shows the universe: another's
          // (`PUnit.unit.{u}`) its type fixes at the use.
          final shown = <String>{};
          _collectLevelParams(_leanPiBody(c.type), shown, constants: false);
          for (var i = 0; i < levels.length; i++) {
            final parameter = c.levelParams[i];
            final level = levels[i];
            if (!fixed.contains(parameter) &&
                shown.contains(parameter) &&
                level is LeanLevelParam &&
                named.contains(level.name)) {
              tied = (constant: name, level: level.name);
              return;
            }
          }
        case LeanApp(:final fn, :final arg):
          walk(fn);
          walk(arg);
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          walk(type);
          walk(body);
        case LeanLet(:final type, :final value, :final body):
          walk(type);
          walk(value);
          walk(body);
        case LeanProj(:final target):
          walk(target);
        default:
      }
    }

    walk(type);
    return tied;
  }

  /// The level parameters of [levelParams] (a Lean theorem's, of type
  /// [type], in order) that its use cannot fix: neither a sort in [type]
  /// mentions it nor an explicit parameter's type does, through its
  /// constants' levels too (`(a b : PUnit.{u})`: the arguments at each use
  /// have them). Only constants' level arguments in the statement
  /// mention such a level (`ULift.down_up.{r, s} : ULift.down.{r}
  /// (ULift.up.{r} a) = a`), and Lean reduces the statement without it, so
  /// an elaborated use leaves a universe metavariable. For [_extern]'s
  /// refusal and [_theorem]'s cite.
  ///
  /// With [namedImplicits], an implicit parameter's type fixes its levels
  /// too: [_theorem]'s cite (`@foo a b`) passes every one but instances by
  /// name, so `foo.{u} {a b : PUnit.{u}}`'s `u` is `a`'s, and stating it at
  /// `0` would contradict it. A ProofLang use passes none.
  static List<String> _undeterminedLevels(
    LeanExpr type,
    List<String> levelParams, {
    bool namedImplicits = false,
  }) {
    final determined = <String>{};
    _collectLevelParams(type, determined, constants: false);
    for (var t = type; t is LeanPi; t = t.body) {
      if (t.info.isExplicit ||
          (namedImplicits && t.info != LeanBinderInfo.instImplicit)) {
        _collectLevelParams(t.type, determined, constants: true);
      }
    }
    return [
      for (final u in levelParams)
        if (!determined.contains(u)) u,
    ];
  }

  /// Adds the universe level parameters [e]'s sorts mention to [out], and
  /// with [constants] its constants' level arguments too. With [solvable],
  /// not those inside a `max` or an `imax`, which it does not determine. For
  /// [_statedLevelParams], what Lean can infer at a use.
  static void _collectLevelParams(
    LeanExpr e,
    Set<String> out, {
    required bool constants,
    bool solvable = false,
  }) {
    void level(LeanLevel l) {
      switch (l) {
        case LeanLevelMax() || LeanLevelIMax() when solvable:
          break;
        case LeanLevelParam(:final name):
          out.add(name);
        case LeanLevelSucc(:final of):
          level(of);
        case LeanLevelMax(:final a, :final b) ||
            LeanLevelIMax(:final a, :final b):
          level(a);
          level(b);
        default:
          break;
      }
    }

    void walk(LeanExpr x) {
      switch (x) {
        case LeanSort(level: final l):
          level(l);
        case LeanConst(:final levels) when constants:
          levels.forEach(level);
        case LeanApp(:final fn, :final arg):
          walk(fn);
          walk(arg);
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          walk(type);
          walk(body);
        case LeanLet(:final type, :final value, :final body):
          walk(type);
          walk(value);
          walk(body);
        case LeanProj(:final target):
          walk(target);
        default:
          break;
      }
    }

    walk(e);
  }

  /// The Lean constants heading the type of an instance binder anywhere in
  /// the export (its declarations' types and values, and its constants'
  /// types): the classes this import uses as such. Resolved once, before
  /// any declaration is converted, so whether an extern is an `extern
  /// class` does not depend on which declaration made it first. For
  /// [_extern].
  late final Set<String> _instanceClassesResolved = () {
    final names = <String>{};
    void walk(LeanExpr x) {
      switch (x) {
        case LeanPi(:final info, :final type, :final body) ||
            LeanLam(:final info, :final type, :final body):
          if (info == LeanBinderInfo.instImplicit) {
            final (head, _) = _leanSpine(type);
            if (head is LeanConst) names.add(head.name);
          }
          walk(type);
          walk(body);
        case LeanApp(:final fn, :final arg):
          walk(fn);
          walk(arg);
        case LeanLet(:final type, :final value, :final body):
          walk(type);
          walk(value);
          walk(body);
        default:
          break;
      }
    }

    for (final d in export.declarations) {
      walk(d.type);
      if (d.value case final v?) walk(v);
    }
    for (final c in export.constants.values) {
      walk(c.type);
    }
    return names;
  }();

  /// The type of extern [ref] as a closed Π-type.
  ///
  /// Also for an imported definition (its parameters and type); null for
  /// a constant this import does not know.
  IrTerm? _externType(ConstRef ref) {
    final e = _externs.where((x) => x.ref == ref).firstOrNull;
    final params = e?.params ?? _definitionParams[ref];
    final type = e?.type ?? _definitionTypes[ref];
    if (params == null || type == null) return null;
    var t = type;
    for (final p in params.reversed) {
      t = IrPi(p.binder, t);
    }
    return t;
  }

  /// Imported definitions' result types, for [_externType].
  final Map<ConstRef, IrTerm> _definitionTypes = {};

  // ===================================================================
  // Terms
  // ===================================================================

  /// The closed Lean term [e] (the exporter's JSON) as IR, for tests of the
  /// conversion of a single term.
  @visibleForTesting
  IrTerm termOf(Object? e) => _term(LeanExpr.fromJson(e), _Scope());

  IrTerm _term(LeanExpr e, _Scope s) {
    switch (e) {
      case LeanBVar(:final index):
        return IrBVar(index, s.nameOf(index));
      case LeanSort(:final level):
        return IrSort(_level(level));
      case LeanNatLit(:final value):
        return IrNatLit(value, Prelude.nat.term);
      case LeanStrLit(:final value):
        return IrStrLit(value);
      case LeanConst():
        return _app(e, const [], s);
      case LeanApp():
        final (head, args) = e.spine;
        return _app(head, args, s);
      case LeanLam(:final name, :final info, :final type, :final body):
        final t = _term(type, s);
        final inner = s.child(
          name,
          t,
          instance: info == LeanBinderInfo.instImplicit,
        );
        // Its braces kept (since 0.144.0): `Functor.op`'s `map := fun {X Y} f
        // => …`, against `{X Y : C} → (X ⟶ Y) → …`, read back without them
        // took `X` for the arrow. The semantic hash includes them, as it did
        // those of a λ the elaborator introduces (`_implicitLambda`), which
        // offline verification then found nowhere in Lean's term.
        final kind = switch (info) {
          LeanBinderInfo.implicit => BinderInfo.implicit,
          LeanBinderInfo.strictImplicit => BinderInfo.strictImplicit,
          _ => BinderInfo.explicit,
        };
        return IrLam(
          IrBinder(inner.innermost, t, info: kind),
          _term(body, inner),
        );
      case LeanPi(:final name, :final info, :final type, :final body):
        final t = _term(type, s);
        final inner = s.child(
          name,
          t,
          instance: info == LeanBinderInfo.instImplicit,
        );
        final b = _term(body, inner);
        // A non-dependent proposition is an implication (no binder in IR:
        // shift the body's indices down past the removed binder), when its
        // body is a proposition too: `EqvGen r x y → Prop` (a motive's
        // type, since 0.52.0) is a function type into `Prop`, which as an
        // implication would print, and re-elaborate, as a proposition.
        // Not an instance binder (since 0.71.0): `[Nonempty α] → P` as `Nonempty
        // α → P` would give what `P` uses no instance in Lean (`invFun_comp`'s
        // `invFun`); it stays `∀ inst: Nonempty(α): P`, an instance binder.
        // Nor an implicit one (since 0.77.0): `∀ {h : P}, Q` keeps its
        // binder information, which an implication has not.
        // Each a proposition as the elaborator tells them (since 0.162.0): `(∀ i,
        // P (f i)) → P g`, of `P : MorphismProperty C`, which only what that
        // unfolds to shows.
        if (info.isExplicit &&
            !hasLooseBVar(b, 0) &&
            _isHypothesis(t, s) &&
            _isHypothesis(shiftLooseBVars(b, -1), s)) {
          return IrBinary(IrBinaryOp.implies, t, shiftLooseBVars(b, -1));
        }
        if (_isPropValued(b, inner)) {
          // An instance binder over a class outside the prelude (`∀ [inst :
          // SemilatticeSup α]`): its extern is an `extern class`, so the
          // ProofLang binder is an instance again, which the operators under
          // it (`max` for `⊔`) find by Lean's search (since 0.60.0).
          if (info == LeanBinderInfo.instImplicit) _markClassExtern(t);
          // `∀ {a b}, …`, `∀ ⦃x y⦄, …` keep their binder information
          // (since 0.77.0; such a premise was refused before): ProofLang
          // writes them `∀ {a, b: α}:`, `∀ ⦃x, y: α⦄:`.
          return IrQuant(
            IrQuantKind.forall,
            IrBinder(
              inner.innermost,
              t,
              info: switch (info) {
                LeanBinderInfo.instImplicit => BinderInfo.instance,
                LeanBinderInfo.implicit => BinderInfo.implicit,
                LeanBinderInfo.strictImplicit => BinderInfo.strictImplicit,
                LeanBinderInfo.defaultInfo => BinderInfo.explicit,
              },
            ),
            null,
            b,
          );
        }
        // A Π of data keeps its binder's information too: an implicit one
        // (since 0.77.0; ProofLang writes `{x: α} → β` since 0.79.0) and,
        // since 0.109.0, an instance one (`[i: C] → β`), its class an
        // `extern class` as a `∀`'s is, so the printed binder is an
        // instance again. Before, an instance Π of data read as explicit,
        // and printed as `(i: C) → β`, which Lean's term is not.
        if (info == LeanBinderInfo.instImplicit) _markClassExtern(t);
        return IrPi(
          IrBinder(
            inner.innermost,
            t,
            info: switch (info) {
              LeanBinderInfo.implicit => BinderInfo.implicit,
              LeanBinderInfo.strictImplicit => BinderInfo.strictImplicit,
              LeanBinderInfo.instImplicit => BinderInfo.instance,
              LeanBinderInfo.defaultInfo => BinderInfo.explicit,
            },
          ),
          b,
        );
      case LeanLet(:final name, :final type, :final value, :final body):
        // Zeta: the body with the value substituted — exactly how ProofLang
        // elaborates `let`, so the hashes agree.
        final t = _term(type, s);
        // An instance's value is substituted before the body is converted
        // (since 0.137.0): `have x := i.toAlgebra; r • s = …` uses one built
        // from an argument, which search does not find. As a variable of a
        // class, `x` was taken for a local instance, and left to search.
        if (_isClassDomain(t)) {
          // One of a proposition's class is a proof, which no ProofLang term
          // states, and search does not find what the statement had to give
          // (`letI := SMulCommClass.symm R Sˣ M`, `LinearEquiv.smul_refl`).
          if (_isProp(t, s) && leanHasLooseBVar(body, 0)) {
            throw const _Unsupported(
              'an instance the statement itself gives, a proof',
            );
          }
          return _term(leanInstantiate(body, [value]), s);
        }
        // So is the structure a literal starts from (since 0.150.0): `{
        // Mon.trivial C with grp := … }` is `let __src := Mon.trivial C; …`,
        // whose instance is one search finds or not by what `__src` is
        // ([_isBehindDefinition]).
        if (name.startsWith('__src')) {
          return _term(leanInstantiate(body, [value]), s);
        }
        return instantiate(_term(body, s.child(name, t)), _term(value, s));
      case LeanProj(:final structure, :final index, :final target):
        // A kernel projection on a known structure (without parents).
        if (knownStructureFields[structure] case (final ref, final fields)
            when index < fields.length) {
          return IrProj(ref, fields[index], _term(target, s));
        }
        throw const _Unsupported('structure projections');
      case LeanOpaque(:final kind):
        throw _Unsupported('$kind in an exported term');
    }
  }

  /// A Lean level as an IR level (folded like the elaborator's, so the
  /// printed `Type(u)` re-elaborates to the same level). ProofLang has no
  /// spelling for `imax`: it is kept when concrete (zero when `b` is,
  /// whatever `a`), and since 0.61.0 when it reduces (`imax a b` is `max a
  /// b` when `b` is never zero, a successor; `b` when `a` is zero or `a` is
  /// `b`).
  static IrLevel _level(LeanLevel l) => switch (l) {
    LeanLevelZero() => IrLevel.zero,
    LeanLevelSucc(:final of) => _level(of).succ(),
    LeanLevelMax(:final a, :final b) => IrLevel.max(_level(a), _level(b)),
    LeanLevelIMax(concrete: final int c) => LevelNat(c),
    LeanLevelIMax(:final a, :final b) when _neverZero(b) => IrLevel.max(
      _level(a),
      _level(b),
    ),
    LeanLevelIMax(:final a, :final b)
        when a.concrete == 0 || leanSameLevel(a, b) =>
      _level(b),
    LeanLevelIMax() => throw const _Unsupported('imax universe levels'),
    LeanLevelParam(:final name) =>
      isProofLangIdentifier(name)
          ? LevelParam(name)
          : throw _Unsupported('the universe name $name'),
  };

  /// Whether the Lean level [l] is at least 1 at every instantiation: a
  /// successor, or a `max` with such a side. For [_level]'s `imax`.
  static bool _neverZero(LeanLevel l) => switch (l) {
    LeanLevelSucc() => true,
    LeanLevelMax(:final a, :final b) => _neverZero(a) || _neverZero(b),
    LeanLevelIMax(:final b) => _neverZero(b),
    _ => (l.concrete ?? 0) > 0,
  };

  /// How many arguments an arithmetic operator of Lean's, or a numeral, takes
  /// before those its value, a function, may be applied to. For [_app].
  static const _arithmeticArity = {
    'HAdd.hAdd': 6,
    'HSub.hSub': 6,
    'HMul.hMul': 6,
    'HDiv.hDiv': 6,
    'HPow.hPow': 6,
    'Neg.neg': 3,
    'OfNat.ofNat': 3,
  };

  /// A constant applied to [args]: the logic, relation, arithmetic and set
  /// constants become IR operators (with their type and instance arguments
  /// dropped); std types map to std constants; anything else is an extern.
  IrTerm _app(LeanExpr head, List<LeanExpr> args, _Scope s) {
    if (head is! LeanConst) {
      var t = _term(head, s);
      final searched = head is LeanBVar
          ? _searchedInstances(head.index, args, s)
          : const <int>{};
      for (final (i, a) in args.indexed) {
        t = IrApp.indexed(
          t,
          searched.contains(i) ? const IrHole() : _term(a, s),
        );
      }
      return t;
    }
    // An arithmetic operator on functions, or a numeral, applied past its
    // operands (since 0.152.0; refused before): `(f + g) x` is `(f + g)(x)`,
    // the sum and then the rest, as a composition's is ([bin]).
    if (_arithmeticArity[head.name] case final arity?
        when args.length > arity) {
      var t = _app(head, args.sublist(0, arity), s);
      for (final a in args.skip(arity)) {
        t = IrApp.indexed(t, _term(a, s));
      }
      return t;
    }
    IrTerm arg(int i) => _term(args[i], s);
    IrTerm need(int arity, IrTerm Function() build) {
      // Applied short (since 0.93.0: `Membership.mem s` passed as the
      // predicate `fun a => a ∈ s`): η-expanded over the missing explicit
      // arguments, as Lean's term means, and converted so.
      if (args.length < arity) {
        if (_operatorEtaExpanded(head, args, arity - args.length)
            case final e?) {
          return _term(e, s);
        }
      }
      if (args.length != arity) {
        throw _Unsupported(
          '${head.name} applied to ${args.length} arguments (expected $arity)',
        );
      }
      return build();
    }

    IrTerm bin(IrBinaryOp op, int arity) {
      // The operator's type and instance arguments are dropped: ProofLang's
      // operator finds its instance by search. One built from the
      // declaration's arguments (since 0.57.0: `LT α` from `f` and its
      // injectivity) is not what search finds: not imported.
      // The instance is the argument before the operands, after the types
      // (`@LE.le α inst`, `@HAdd.hAdd α β γ inst`); `Eq` and the
      // connectives have none. A type argument may well mention a value
      // (`@Eq (β a)`).
      final instance = arity - 3;
      // Only relations, arithmetic and sets take an instance (composition
      // and products take types alone).
      final hasInstance =
          op.opClass == IrOpClass.relation ||
          op.opClass == IrOpClass.arithmetic ||
          op.opClass == IrOpClass.set;
      if (hasInstance && instance >= 1 && instance < args.length) {
        final providers = switch (op) {
          IrBinaryOp.le || IrBinaryOp.ge => _leProviders,
          IrBinaryOp.lt || IrBinaryOp.gt => _ltProviders,
          IrBinaryOp.add || IrBinaryOp.sub => _additiveClasses,
          IrBinaryOp.mul ||
          IrBinaryOp.div ||
          IrBinaryOp.pow ||
          IrBinaryOp.dvd => _multiplicativeClasses,
          IrBinaryOp.setMinus => _sdiffProviders,
          _ => null,
        };
        if (op.opClass == IrOpClass.arithmetic || op == IrBinaryOp.dvd) {
          final stated = _operatorAtInstance(
            head.name,
            args,
            instance,
            s,
            providers: providers,
          );
          if (stated != null) return stated;
        }
        _refuseOperatorInstance(
          head.name,
          args[instance],
          arg(0),
          s,
          providers: providers,
          // An order relation's instance search at the carrier builds
          // again (since 0.116.0), as [_atStatedInstance] reads it.
          fromCarrier:
              op.isOrder && _orderInstanceRebuilt(args[instance], args[0], s),
        );
      }
      // Partially applied (since 0.52.0: `@Eq α` in `Subrelation r (@Eq
      // α)`, `And p`): η-expanded, `fun x y ↦ x = y`, the missing sides λ
      // binders of the carrier's type (`α`, the first argument), or `Prop`
      // for a connective. Its type and instance arguments must be there.
      final missing = arity - args.length;
      // The sides' types: `Prop` for a connective; a relation's carrier
      // (its first argument); an arithmetic operator's own operand types
      // (`HPow.hPow α β γ`: `α` and `β`, which differ: `x ^ (n: ℕ)`); a set
      // operation's carrier. Not a composition's or a product's, whose sides
      // are no carrier's.
      final logic = op.opClass == IrOpClass.logic;
      final heterogeneous = op.opClass == IrOpClass.arithmetic;
      final expandable =
          logic ||
          op.opClass == IrOpClass.relation ||
          op.opClass == IrOpClass.set ||
          (heterogeneous && arity == 6);
      if ((missing == 1 || missing == 2) &&
          expandable &&
          (logic || args.length >= arity - 2)) {
        final left = logic ? IrSort.prop : arg(0);
        final right = logic ? IrSort.prop : (heterogeneous ? arg(1) : arg(0));
        // The binders named apart from the variables in scope (since
        // 0.57.0: `λ x ↦ …` under a theorem's own `x` shadowed it).
        final xScope = s.child('x', left);
        final x = xScope.innermost;
        if (missing == 2) {
          final y = xScope.child('y', right).innermost;
          return IrLam(
            IrBinder(x, left),
            IrLam(
              IrBinder(y, shiftLooseBVars(right, 1)),
              IrBinary(
                op,
                IrBVar(1, x),
                IrBVar(0, y),
                at: op.isOrder ? shiftLooseBVars(left, 2) : null,
              ),
            ),
          );
        }
        final y = s.child('y', right).innermost;
        return IrLam(
          IrBinder(y, right),
          IrBinary(
            op,
            shiftLooseBVars(arg(arity - 2), 1),
            IrBVar(0, y),
            at: op.isOrder ? shiftLooseBVars(left, 1) : null,
          ),
        );
      }
      // A composition applied past its operands (since 0.76.0: `(f ∘ g)
      // x`, `Equiv.arrowCongr_apply`): the composition, then applied to
      // the rest, as `(f ∘ g)(x)` reads back. A pointwise `\` too (since
      // 0.83.0: `Pi.sdiff_apply`'s `(x \ y) i`), which ProofLang reads at
      // a function type with Lean's `Pi.instSDiff`. Another operator at a
      // function type has no ProofLang reading, so it stays refused below,
      // with its reason.
      // Only at a function carrier: a set's `\` applied to an element
      // (`(s \ t) a`, `Set α` being `α → Prop`) has no ProofLang reading.
      if ((op == IrBinaryOp.compose ||
              (op == IrBinaryOp.setMinus && arg(0) is IrPi)) &&
          args.length > arity) {
        IrTerm t = IrBinary(op, arg(arity - 2), arg(arity - 1));
        for (var i = arity; i < args.length; i++) {
          t = IrApp.indexed(t, arg(i));
        }
        return t;
      }
      return need(
        arity,
        () => IrBinary(
          op,
          arg(arity - 2),
          arg(arity - 1),
          // An order relation's type, Lean's first argument (`@LE.le α _ a
          // b`), kept since 0.115.0 ([IrBinary.at]).
          at: op.isOrder ? arg(0) : null,
        ),
      );
    }

    // A binder former over a predicate (`Exists`, `ExistsUnique`, `Set.ofPred`
    // as `{x | P}`): [make] builds it from its bound variable and body.
    // Applied to its type `t` and a λ, the λ's own binder and body. Since
    // 0.71.0, η-expanded otherwise: a predicate that is no λ (`Exists p`,
    // `setOf p`) is `∃ x, p x`, and the former applied to its type alone
    // (`Injective (@setOf α)`) is `λ p ↦ {x | p x}`. Equal to Lean's by η,
    // which the checker and the semantic hash have since 0.69.0.
    // [bindsInstances]: whether a variable of a class is an instance under it,
    // as the elaborator reads `∃ x: C`, not `{x: C | P}`.
    IrTerm predicateBinder(
      IrTerm Function(IrBinder, IrTerm) make, {
      bool bindsInstances = false,
    }) {
      if (args.length == 1) {
        final t = arg(0);
        final predicate = s.child('p', IrPi(IrBinder('x', t), IrSort.prop));
        final p = predicate.innermost;
        final x = predicate.child('x', shiftLooseBVars(t, 1)).innermost;
        return IrLam(
          IrBinder(p, IrPi(IrBinder(x, t), IrSort.prop)),
          make(
            IrBinder(x, shiftLooseBVars(t, 1)),
            IrApp(IrBVar(1, p), IrBVar(0, x)),
          ),
        );
      }
      return need(2, () {
        final t = arg(0);
        final p = args[1];
        if (p is LeanLam) {
          IrTerm bound({required bool asInstance}) {
            final inner = s.child(p.name, t, instance: asInstance);
            return make(
              IrBinder(
                inner.innermost,
                t,
                info: asInstance ? BinderInfo.instance : BinderInfo.explicit,
              ),
              _term(p.body, inner),
            );
          }

          // One of a class is an instance for what is under it (since 0.162.0),
          // as the elaborator reads it and Lean's search finds it: `∃ (_ :
          // DivisionRing D), Nonempty (R ≃+* Matrix n n D)`. Not one written
          // with its condition, `∃ r ∈ S: …` of `S : Set (Setoid α)`, which is
          // read as a variable.
          if (!bindsInstances || !_isClassDomain(t)) {
            return bound(asInstance: false);
          }
          final (joined, _) = _leanSpine(p.body);
          if (joined is LeanConst && joined.name == 'And') {
            final plain = bound(asInstance: false);
            if (plain is IrQuant && _isConditioned(plain.body)) return plain;
          }
          _markClassExtern(t);
          return bound(asInstance: true);
        }
        final x = s.child('x', t).innermost;
        final predicate = shiftLooseBVars(_term(p, s), 1);
        // A predicate that converts to a λ (`Eq a`, η-expanded by [bin]) is
        // applied by substitution: `a = x`, not `(λ y ↦ a = y)(x)`.
        return make(
          IrBinder(x, t),
          predicate is IrLam
              ? instantiate(predicate.body, IrBVar(0, x))
              : IrApp(predicate, IrBVar(0, x)),
        );
      });
    }

    // Mathlib elaborates `A ⊆ B`, `A ∪ B`, `A ∩ B` on sets, and on finite
    // sets, as the lattice operations `A ≤ B`, `max A B`, `min A B` — at
    // exactly the collection's instances (`Set.instLE α`, …), which are those
    // relations. Read back as the set operators, so a statement written with
    // them (and imported or certified theorems about sets) keeps its meaning.
    final setOp =
        _setLatticeOp(head.name, args) ?? _finsetLatticeOp(head.name, args, s);
    if (setOp != null && readSetOperators) {
      return IrBinary(setOp, arg(args.length - 2), arg(args.length - 1));
    }
    // Read as an order's below, stated or refused where a binder may provide
    // it; the checks there do not see an instance family (`∀ β, LE β`).
    if (setOp != null && _unusedInstanceFamily(args[1], s)) {
      throw _Unsupported('${head.name} beside an instance family');
    }
    switch (head.name) {
      case 'And':
        return bin(IrBinaryOp.and, 2);
      case 'Or':
        return bin(IrBinaryOp.or, 2);
      case 'Iff':
        return bin(IrBinaryOp.iff, 2);
      // Unapplied (since 0.76.0: `xor True = Not`, `¬Injective` as
      // `Not ∘ Injective`): η-expanded, `λ p: Prop ↦ ¬p`, as a partial
      // connective is ([bin]).
      case 'Not' when args.isEmpty:
        final p = s.child('p', IrSort.prop).innermost;
        return IrLam(
          IrBinder(p, IrSort.prop),
          IrUnary(IrUnaryOp.not, IrBVar(0, p)),
        );
      case 'Not':
        return need(1, () => IrUnary(IrUnaryOp.not, arg(0)));
      case 'True':
        return need(0, () => const IrBoolProp(true));
      case 'False':
        return need(0, () => const IrBoolProp(false));
      case 'Eq':
        return bin(IrBinaryOp.eq, 3);
      case 'Ne':
        return bin(IrBinaryOp.ne, 3);
      // At an instance search may miss, `le{i}(a, b)` (since 0.75.0).
      case 'LE.le':
        return _atStatedInstance(head.name, args, s) ?? bin(IrBinaryOp.le, 4);
      case 'LT.lt':
        return _atStatedInstance(head.name, args, s) ?? bin(IrBinaryOp.lt, 4);
      // In a definition's body, `a ≥ b` is `le{i}(b, a)`, what Lean's `GE.ge`
      // unfolds to (since 0.129.0): `≥` has no form at an instance.
      case 'GE.ge' || 'GT.gt'
          when args.length >= 2 &&
              args.length <= 4 &&
              _bodyStatesInstance(args[1]):
        final relation = _atStatedInstance(
          head.name == 'GE.ge' ? 'LE.le' : 'LT.lt',
          args.sublist(0, 2),
          s,
        )!;
        return _reversed(relation, arg(0), [
          for (var i = 2; i < args.length; i++) arg(i),
        ], s);
      // No form at an explicit instance, so refused where Lean would read
      // the written relation at another type (since 0.124.0).
      case 'GE.ge' || 'GT.gt' when _readsAtAnotherType(args, s):
        throw _Unsupported(
          '${head.name} at another type than its first operand\'s own: which '
          'one is not stated in ProofLang',
        );
      case 'GE.ge':
        return bin(IrBinaryOp.ge, 4);
      case 'GT.gt':
        return bin(IrBinaryOp.gt, 4);
      case 'Dvd.dvd':
        return bin(IrBinaryOp.dvd, 4);
      case 'HAdd.hAdd':
        return bin(IrBinaryOp.add, 6);
      case 'HSub.hSub':
        return bin(IrBinaryOp.sub, 6);
      // ProofLang's `*` is of one type. A product of three (matrices `M: m ×
      // n` and `N: n × o`) stays Lean's constant, an extern applied, as
      // `HSMul.hSMul` does (since 0.136.0; read back as `*`, it was refused).
      case 'HMul.hMul'
          when args.length < 3 || (arg(0) == arg(1) && arg(1) == arg(2)):
        return bin(IrBinaryOp.mul, 6);
      case 'HDiv.hDiv':
        return bin(IrBinaryOp.div, 6);
      case 'HMod.hMod':
        return bin(IrBinaryOp.mod, 6);
      case 'HPow.hPow':
        return bin(IrBinaryOp.pow, 6);
      // These drop their instance arguments too: refused at an instance
      // search may not find ([_refuseOperatorInstance], since 0.57.0).
      case 'Neg.neg':
        return need(
          3,
          () =>
              _operatorAtInstance(
                head.name,
                args,
                1,
                s,
                providers: _additiveClasses,
              ) ??
              IrUnary(IrUnaryOp.neg, arg(2)),
        );
      // `@abs α lattice addGroup x`: `|x|`. Fully applied only: a bare or
      // partial `abs` (`Monotone abs`) is a constant like any other.
      case 'abs' when args.length == 4:
        // Each instance with what may provide it (since 0.136.0): a field's
        // `[Field α] [LinearOrder α]` are no rivals, the order giving the
        // lattice and the field the group.
        return _operatorAtInstances(head.name, args, const {
              1: _latticeClasses,
              2: _additiveClasses,
            }, s) ??
            IrUnary(IrUnaryOp.abs, arg(3));
      // `@Nat.cast R inst n` and `@Int.cast R inst z`, as Lean elaborates
      // `↑n`: the numeric coercion to `R`, and since 0.136.0 one to a
      // function or a matrix applied, `(n: ι → R)(i)`.
      case 'Nat.cast' || 'Int.cast' when args.length >= 3:
        final stated = _operatorAtInstance(
          head.name,
          args,
          1,
          s,
          providers: {..._additiveClasses, ..._multiplicativeClasses},
        );
        if (stated != null) return stated;
        return mkApps(IrCoe(arg(2), arg(0)), [
          for (var i = 3; i < args.length; i++) arg(i),
        ]);
      // At a type the checker reads no `⊆`, `∪` or `∩` at (`Part α`'s `a ∩ b`),
      // Lean's constants, externs, as `\` below (since 0.151.0; read as the
      // operators they were refused).
      case 'HasSubset.Subset' when !_isOtherThanCollection(args):
        return bin(IrBinaryOp.subset, 4);
      case 'Union.union' when !_isOtherThanCollection(args):
        return bin(IrBinaryOp.union, 4);
      case 'Inter.inter' when !_isOtherThanCollection(args):
        return bin(IrBinaryOp.inter, 4);
      // ProofLang's `\` is a set's (a `Finset`'s too), pointwise at a
      // function type (since
      // 0.83.0), and at a type whose `SDiff` is a local instance binder
      // (`[inst : SDiff β]`) or a member of a local family (`x i` of `[x :
      // ∀ i, SDiff (π i)]`, `Pi.sdiff_apply`'s), which the checker finds.
      // At another carrier
      // and instance (since 0.119.0: a co-Heyting algebra's `a \ b`,
      // `isLeast_sdiff`'s, from `GeneralizedCoheytingAlgebra α`) it stays
      // the extern `SDiff.sdiff`, as any operator without a ProofLang
      // spelling; read as `\` it was refused by the checker, which then
      // expects a set. A local instance is stated with that extern where it
      // has to be (since 0.126.0, [_sdiffAtInstance]).
      case 'SDiff.sdiff'
          when args.length < 2 ||
              _isSetOrFunctionType(args[0]) ||
              _leanSpine(args[1]).$1 is LeanBVar:
        return _sdiffAtInstance(args, s) ?? bin(IrBinaryOp.setMinus, 4);
      case 'Function.comp':
        return bin(IrBinaryOp.compose, 5);
      case 'Membership.mem':
        // Lean 4: `@Membership.mem α γ inst s a` — the collection first.
        // The carrier is the collection's type `γ`.
        return need(5, () {
          final missed = _membershipMissed(args[2], args[1], arg(1), s);
          if (missed != null) {
            throw _Unsupported('$missed: which one is not stated in ProofLang');
          }
          return IrBinary(IrBinaryOp.mem, arg(4), arg(3));
        });
      // A numeral that is a variable (`OfNat.ofNat n`, `Nat.cast_ofNat`'s) is
      // the extern `OfNatOfNat(n)`, as any constant without a ProofLang
      // spelling (since 0.140.0; refused before).
      case 'OfNat.ofNat' when args.length < 2 || args[1] is LeanNatLit:
        return need(3, () {
          final n = args[1] as LeanNatLit;
          final stated = _operatorAtInstance(
            head.name,
            args,
            2,
            s,
            providers: {..._additiveClasses, ..._multiplicativeClasses},
            // A numeral's instance built only from what its type mentions
            // (since 0.105.0): `(0 : Fin (n + 1))` at `Fin.instOfNat (n + 1)
            // …`, which search at `Fin (n + 1)` builds again.
            // So is a zero arrow's (since 0.154.0): `(0 : X ⟶ Y)`, of the one
            // `[HasZeroMorphisms C]` in scope, names no more than `X` and `Y`.
            fromCarrier:
                _mentionsOnlyCarrier(args[2], args[0]) ||
                _isSearchedZeroArrow(args[2], s),
          );
          return stated ?? IrNatLit(n.value, arg(0));
        });
      case 'Exists' || 'ExistsUnique':
        return predicateBinder(
          (binder, body) => IrQuant(
            head.name == 'Exists'
                ? IrQuantKind.exists
                : IrQuantKind.existsUnique,
            binder,
            null,
            body,
          ),
          bindsInstances: true,
        );
      case 'Set':
        return need(1, () => IrApp(Prelude.set.term, arg(0)));
      // `outParam T` (and `semiOutParam T`) is `T`, reducibly: a mark for
      // Lean's instance search on a class's argument (`DFunLike F α β`'s
      // `α`), with no meaning of its own (since 0.61.0). As an extern it
      // was a function, so `α: outParam(Sort u)` was no type.
      case 'outParam' || 'semiOutParam':
        return need(1, () => arg(0));
      // `autoParam T tac` and `optParam T d` are `T`, reducibly (since
      // 0.64.0): a structure field's tactic or default value (`Equiv.mk`'s
      // `left_inv : autoParam (LeftInverse invFun toFun) _`), with no
      // meaning of their own. As externs they were other types.
      case 'autoParam' || 'optParam':
        return need(2, () => arg(0));
      // `Prod α β` is ProofLang's `α × β` (since 0.61.0), the type its
      // `p.1`/`p.2` (Lean's `Prod.fst`/`Prod.snd`) are on; an extern
      // `Prod` was another type. Not fully applied (`Prod α`, a type
      // former), it stays the extern, as before.
      case 'Prod' when args.length == 2:
        return IrBinary(IrBinaryOp.prod, arg(0), arg(1));
      // `{x : α | P}` is stored as `Set.ofPred α (λ x, P)` (`setOf` in
      // other Mathlib versions): the set builder.
      case 'Set.ofPred' || 'setOf':
        return predicateBinder((binder, body) => IrSetOf(binder, null, body));
    }
    // A known structure's projection given its parameters alone (`@Prod.fst
    // α β`, as `Injective Prod.fst`'s): η-expanded to `λ p ↦ p.1` (since
    // 0.74.0), which converts as the applied case below. As an extern it
    // was a second spelling of the field access, and did not read back.
    // The pair's `Prod.fst`/`Prod.snd` too (the prelude's `p.1`/`p.2`,
    // matched with their implicit arguments only applied).
    final projectionParams = switch (head.name) {
      'Prod.fst' || 'Prod.snd' => 2,
      _ => knownProjections[head.name]?.$3,
    };
    if (projectionParams != null && args.length == projectionParams) {
      if (_projectionEtaExpanded(head, args) case final lambda?) {
        return _term(lambda, s);
      }
    }
    // A known structure's projection function, applied to its structure:
    // the field access, then any further arguments (a function-valued
    // field, `m.op(a, b)`, is Lean's `S.op m a b`).
    if (knownProjections[head.name]
        case (final structure, final field, final numParams)
        when args.length > numParams) {
      // Through parent subobjects (`Ext.toBase e`): the field of the child.
      var owner = structure;
      var target = args[numParams];
      while (true) {
        if (target is! LeanApp) break;
        final (parentHead, parentArgs) = target.spine;
        if (parentHead is! LeanConst) break;
        final parent = knownParentProjections[parentHead.name];
        if (parent == null || parentArgs.length != parent.$2 + 1) break;
        owner = parent.$1;
        target = parentArgs[parent.$2];
      }
      IrTerm access = IrProj(owner, field, _term(target, s));
      for (final a in args.skip(numParams + 1)) {
        access = IrApp.indexed(access, _term(a, s));
      }
      return access;
    }
    if (_instanceProjectionUnfolded(head, args, s) case final unfolded?) {
      return _term(unfolded, s);
    }
    // `@inferInstance α i` is `i` (since 0.159.0), to which Lean reduces it
    // wherever it looks at an instance. Itself it has an instance parameter of
    // any type, `[i : α]`, which no class names (`Nonempty.map f
    // inferInstance`, of a simplex restricted to a subspace).
    if (head.name == 'inferInstance' && args.length >= 2) {
      return _term(leanBeta(args[1], args.sublist(2)), s);
    }
    if (_reducibleInlined(head, args) case final inlined?) {
      return _term(inlined, s);
    }
    final known = knownConstants[head.name];
    final std = _stdByLean[head.name];
    final definition = _definitionByLean[head.name];
    if (known == null && std == null && definition == null) {
      // `max{i}(a, b)` at an instance search may miss (since 0.75.0).
      if (_atStatedInstance(head.name, args, s) case final stated?) {
        return stated;
      }
      final aligned = _stdWithImplicits(head, args, s);
      if (aligned != null) return aligned;
    }
    final ref = known ?? std?.ref ?? definition ?? _extern(head.name);
    // At its levels, where its extern declares them for every use or this
    // one needs them (since 0.142.0).
    final declared = export.constants[head.name];
    final states =
        (_externByRef[ref]?.levelParams.isNotEmpty ?? false) &&
        (knownLevelParams != null ||
            declared == null ||
            _statedLevelParams(declared).isNotEmpty ||
            _leavesLevelUnfixed(declared, args.length));
    IrTerm fn = IrConst(
      ref,
      levels: [
        if (states)
          for (final l in head.levels) _level(l),
      ],
    );
    // A known extern of a polymorphic constant (`extern Sup = sSup`, since
    // 0.36.0, is `@SupSet.sSup ℝ Real.instSupSet S`): its implicit leading
    // arguments are not ProofLang's, and must be exactly the expected ones.
    final implicit = known == null
        ? const <String>[]
        : knownImplicitArguments[head.name] ?? const <String>[];
    if (args.length < implicit.length) {
      throw _Unsupported('${head.name} without its implicit arguments');
    }
    for (var i = 0; i < implicit.length; i++) {
      final a = args[i];
      if (a is! LeanConst || a.name != implicit[i]) {
        throw _Unsupported(
          '${head.name} at other implicit arguments than '
          '${implicit.join(', ')}',
        );
      }
    }
    final explicit = args.sublist(implicit.length);
    // An instance argument is a hole, as the elaborator leaves it for Lean
    // to infer: the Lean term's concrete instance (`instPreorderNat`) is
    // not part of the statement's meaning.
    final instances = _instancePositions(ref);
    // An imported definition's instance too (since 0.65.0): its generated
    // Lean leaves it to instance search as an extern's (`propEquivPUnit`'s
    // `@equivPUnit p (uniqueProp h)`). One search may miss is stated
    // (since 0.75.0; refused before): `invFun{⟨a⟩}`.
    final stated = known == null && std == null
        ? _statedInstances(head.name, ref, explicit, s)
        : const <int>{};
    // A class-typed implicit nothing explicit fixes is left to Lean as an
    // instance is (since 0.104.0, [_implicitInstances]).
    final implicitInstances = known == null && std == null
        ? _implicitInstances(head.name, ref, explicit, stated, s)
        : const <int, bool>{};
    for (var i = 0; i < explicit.length; i++) {
      final isInstance =
          (i < instances.length && instances[i]) ||
          implicitInstances.containsKey(i);
      final hole = isInstance && !stated.contains(i);
      // Not one a stated instance's type gives: nothing is searched for.
      if (hole && !(implicitInstances[i] ?? false)) {
        _refuseClassicalInstance(head.name, explicit[i]);
      }
      fn = IrApp.indexed(
        fn,
        hole
            ? const IrHole()
            : _statingEveryInstance(
                _statesEveryInstance && isInstance,
                () => _term(explicit[i], s),
              ),
      );
    }
    if (known == null &&
        std == null &&
        instances.length > explicit.length &&
        instances[explicit.length]) {
      return _instanceFunction(head, args, fn, s) ?? fn;
    }
    return fn;
  }

  /// [head] applied to [args] (as IR, [fn]) up to an instance parameter,
  /// which a term of Lean's takes only when the constant is used as a
  /// function of its instance (`Function.Injective (@Preorder.toLE α)`): η-
  /// expanded over it, `λ i: Preorder(α) ↦ PreorderToLE{i}`, the instance
  /// stated (since 0.78.0; before, a hole left `PreorderToLE` a value of
  /// `LE(α)`, and the statement did not re-elaborate). Equal to Lean's by
  /// η, which the hash and the checker have. Null when the parameter's
  /// type is not known or does not convert (the application then keeps
  /// its hole, as before 0.78.0). For [_app]'s externs and definitions.
  IrTerm? _instanceFunction(
    LeanConst head,
    List<LeanExpr> args,
    IrTerm fn,
    _Scope s,
  ) {
    final c = export.constants[head.name];
    // At the use's universe levels (`@C.{u_1} α`): the constant's own
    // (`u`) are no level of the declaration's.
    if (c == null || c.levelParams.length != head.levels.length) return null;
    // The instance parameter's type, at [args]: the Lean constant's Π
    // binder after them.
    LeanExpr? t = leanSubstLevels(c.type, {
      for (var i = 0; i < c.levelParams.length; i++)
        c.levelParams[i]: head.levels[i],
    });
    for (var i = 0; i < args.length; i++) {
      if (t is! LeanPi) return null;
      t = t.body;
    }
    if (t is! LeanPi) return null;
    // Under the binders of [args]: those, in order (`x₁ := args[0]`).
    final binderType = leanInstantiate(t.type, args);
    final externsBefore = _externs.length;
    final IrTerm domain;
    try {
      domain = _term(binderType, s);
    } on _Unsupported {
      // What the failed conversion added goes with it.
      _removeExternsFrom(externsBefore);
      return null;
    }
    final inner = s.child('i', domain, instance: true);
    final i = inner.innermost;
    return IrLam(
      IrBinder(i, domain, info: BinderInfo.instance),
      IrApp(shiftLooseBVars(fn, 1), IrBVar(0, i)),
    );
  }

  /// The class projection [head] (`DFunLike.coe`) applied to [args], with
  /// its instance unfolded (since 0.72.0), or null: when the instance is a
  /// (instance-)reducible instance built from a local instance binder
  /// (`EquivLike.toFunLike x`, of `[x : EquivLike F α β]`) whose field is
  /// again a projection of that binder on the same carriers
  /// ([_sameCarriers]), the application is that projection
  /// (`EquivLike.coe x f`), as Lean's `whnfI` makes it. Each definition
  /// unfolded is instantiated at the use's universe levels.
  ///
  /// ProofLang leaves an instance to Lean's search and its checker searches
  /// none, so `DFunLikeCoe(f)` and `EquivLikeCoe(f)` were different terms
  /// to it: `EquivLike.toEquiv`, which builds an `Equiv` from `⇑f` with
  /// `EquivLike.left_inv`'s proof about `EquivLike.coe f`, did not check.
  /// The unfolded term is Lean's own reduct, so Lean's `exact` accepts the
  /// statement as the original's.
  ///
  /// Only to a projection of a local binder: at a concrete instance (`⇑e`
  /// of an `Equiv`, through `Equiv.instEquivLike`) it would reduce to the
  /// structure's field (`e.toFun`), and Mathlib states its theorems with
  /// the coercion. Only at an instance search finds, not one built from
  /// the arguments ([_builtFromArguments]): `Equiv.ord_def`'s `compare a
  /// b`, at the `Ord α` that `e` builds, would unfold to its right side
  /// (`compare (e a) (e b)`), true by definition but with Mathlib's
  /// statement gone; the instance is stated instead (`compare{…}(a, b)`,
  /// since 0.75.0; refused before: [_statedInstances]). For
  /// [_app], before a head becomes an extern; the operators (`a + b`, at
  /// `instHAdd x`) never get here.
  LeanExpr? _instanceProjectionUnfolded(
    LeanConst head,
    List<LeanExpr> args,
    _Scope s,
  ) {
    if (knownConstants.containsKey(head.name) ||
        _stdByLean.containsKey(head.name) ||
        _definitionByLean.containsKey(head.name)) {
      return null;
    }
    final projection = _projectionFunction(head.name);
    if (projection == null || args.length <= projection.self) return null;
    if (_builtFromArguments(args[projection.self], s)) return null;
    // The instance, unfolded to its structure's constructor (through
    // reducible instance definitions, a bounded number of times).
    var instance = args[projection.self];
    for (var step = 0; ; step++) {
      if (step == 8) return null;
      final (instHead, instArgs) = _leanSpine(instance);
      if (instHead is! LeanConst) return null;
      if (instHead.name == '${projection.structure}.mk') {
        final params = _piArity(export.constants[projection.structure]?.type);
        final at = params + projection.index;
        if (params < 0 || at >= instArgs.length) return null;
        final field = leanBeta(instArgs[at], args.sublist(projection.self + 1));
        // Only a projection of a local instance binder, on the same
        // carriers ([_sameCarriers]).
        final (fieldHead, fieldArgs) = _leanSpine(field);
        if (fieldHead is! LeanConst) return null;
        final inner = _projectionFunction(fieldHead.name);
        if (inner == null ||
            fieldArgs.length <= inner.self ||
            fieldArgs[inner.self] is! LeanBVar ||
            !_sameCarriers(
              args.sublist(0, projection.self),
              fieldArgs.sublist(0, inner.self),
            )) {
          return null;
        }
        return field;
      }
      final definition = export.constants[instHead.name];
      final value = definition?.value;
      // Lean's instance transparency: reducible and instance-reducible
      // definitions.
      if (definition == null ||
          !(definition.reducible || definition.instanceReducible) ||
          value == null) {
        return null;
      }
      // The value at the use's universe levels (`EquivLike.toFunLike.{v₁ v₂
      // v₃}`'s field is `EquivLike.coe.{v₁ v₂ v₃}`, not at the definition's
      // own parameters, which would leak into the statement).
      final params = definition.levelParams;
      if (params.length != instHead.levels.length) return null;
      instance = leanBeta(
        leanSubstLevels(value, {
          for (var i = 0; i < params.length; i++) params[i]: instHead.levels[i],
        }),
        instArgs,
      );
      // A partially applied instance is no structure value.
      if (instance is LeanLam) return null;
    }
  }

  /// Whether the unfolded projection's class arguments [inner] are on the
  /// same carriers as the original's [outer]: each of [outer] is one of
  /// [inner], or a constant function of one (`DFunLike F α (fun _ => β)`
  /// for `EquivLike F α β`). Not across a type synonym in any position:
  /// `toDual_sup`'s `min` at `OrderDual α` is `max` at `α` by its instance,
  /// which ProofLang would read as `max` of `OrderDual α` values, another
  /// statement; likewise `SMul M αᵒᵈ` from `SMul M α`. Both lists are
  /// under the same binders (the application's). For
  /// [_instanceProjectionUnfolded].
  static bool _sameCarriers(List<LeanExpr> outer, List<LeanExpr> inner) {
    if (outer.isEmpty || inner.isEmpty) return false;
    for (var a in outer) {
      // `fun _ => t`, with `t` not mentioning the bound variable: `t`, one
      // binder out.
      while (a is LeanLam && !leanHasLooseBVar(a.body, 0)) {
        a = leanInstantiate(a.body, const [LeanBVar(0)]);
      }
      final carrier = a;
      if (!inner.any((b) => leanSameTerm(carrier, b))) return false;
    }
    return true;
  }

  /// The Lean projection function [name]'s shape, from its exported value
  /// `fun params… self => self.index` (a `LeanProj` of the last binder):
  /// the structure, the field index, and the position of `self` among its
  /// arguments. Null for any other constant, or one exported without its
  /// value. For [_instanceProjectionUnfolded].
  ({String structure, int index, int self})? _projectionFunction(String name) {
    var value = export.constants[name]?.value;
    var binders = 0;
    while (value is LeanLam) {
      binders++;
      value = value.body;
    }
    if (binders == 0 ||
        value is! LeanProj ||
        value.target is! LeanBVar ||
        (value.target as LeanBVar).index != 0) {
      return null;
    }
    return (structure: value.structure, index: value.index, self: binders - 1);
  }

  /// The number of leading Πs of [type] (a structure's parameters, from its
  /// type `(E : Sort u) → … → Sort v`), or -1 when it is unknown. For
  /// [_instanceProjectionUnfolded].
  static int _piArity(LeanExpr? type) {
    if (type == null) return -1;
    var n = 0;
    for (var t = type; t is LeanPi; t = t.body) {
      n++;
    }
    return n;
  }

  /// Refuses [lean]'s instance argument [instance] when it is a classical
  /// one (`Classical.propDecidable p`, `Classical.dec…`): ProofLang leaves
  /// an instance to Lean's search, which does not find those (they are
  /// instances only under `open Classical`), so the generated Lean would
  /// fail, and the module with it (since 0.65.0, when `Function.extend`'s
  /// `dite` first imported). A decidability instance is otherwise anyone's
  /// ([_subsingletonClasses]). For [_app] and [_stdWithImplicits].
  ///
  /// Anywhere in the instance: as `fun n => Classical.propDecidable (p n)`
  /// (a `DecidablePred`), or inside another instance (`instDecidableAnd
  /// (Classical.propDecidable a) …`), search does not find it either.
  void _refuseClassicalInstance(String lean, LeanExpr instance) {
    final classical = _leanConstantNames(instance)
        .where((n) => n.startsWith('Classical.'))
        .firstOrNull;
    if (classical != null) {
      throw _Unsupported('$lean at a classical instance ($classical)');
    }
  }

  /// Whether [instance] is one class's by way of another
  /// (`Semiring.toNonAssocSemiring`) at `DomMulAct M` (since 0.137.0).
  /// Mathlib gives that synonym each class directly, by `‹_›` at `Mᵐᵒᵖ`:
  /// search finds that one, and Lean does not see that the two are equal at
  /// the transparency it compares instances with
  /// (`LinearEquiv.domMulActCongrRight`'s `RingHom.id Sᵈᵐᵃ`, for which
  /// Mathlib sets `backward.isDefEq.respectTransparency false`). Stated, it
  /// is still beside the other one, which Lean rejects. For
  /// [_externInstanceMissed], which refuses it.
  bool _isShadowedAtSynonym(LeanExpr instance) {
    final (head, args) = _leanSpine(instance);
    if (head is! LeanConst || args.isEmpty) return false;
    final (carrier, _) = _leanSpine(args.first);
    return carrier is LeanConst &&
        carrier.name == 'DomMulAct' &&
        _isParentProjection(head.name);
  }

  /// The positions of the parameters the Lean class [name] marks `outParam`
  /// (`HSMul α β γ`'s `γ`), which instance search finds rather than looks
  /// by (since 0.138.0). Empty for a class whose type was not exported. For
  /// [_externInstanceMissed]'s comparison with the binders in scope.
  Set<int> _outputPositions(String name) {
    final positions = <int>{};
    var type = export.constants[name]?.type;
    for (var i = 0; type is LeanPi; i++, type = type.body) {
      final (head, _) = _leanSpine(type.type);
      if (head is LeanConst && head.name == 'outParam') positions.add(i);
    }
    return positions;
  }

  /// Mathlib's one decidability instance of a priority (10) below that of
  /// `open Classical`'s (100). For [_externInstanceMissed].
  static const _belowClassical = 'decidableEq_of_subsingleton';

  /// Lean's instance that a predicate composed with a function, `p ∘ f`, is
  /// decidable. For [_externInstanceMissed].
  static const _composedPredicate = 'instDecidablePredComp';

  /// Mathlib's instance that a valuation ring is local. At a type that is a
  /// definition of one (`ArchimedeanClass.FiniteElement K`), whose operations
  /// are derived from its value's, search does not see that they are one ring
  /// (since 0.154.0), nor does it find what the instance is built on, however
  /// much of it is stated: Mathlib states what it is of with
  /// `backward.isDefEq.respectTransparency.types` off, and it is refused. For
  /// [_externInstanceMissed].
  static const _valuationRingIsLocal = 'ValuationRing.isLocalRing';

  /// Why the extern [lean]'s instance argument [i], at its application to
  /// [args], may not be the one instance search finds, or null when it is
  /// (since 0.63.0, as for operators since 0.57.0,
  /// [_refuseOperatorInstance]; a refusal until 0.75.0, since then the
  /// instance is stated, [_statedInstances]):
  /// - built from the arguments;
  /// - or not the only instance binder in scope that may provide its class
  ///   at its class's arguments (`Preorder.toLE_injective_iff`'s
  ///   `@Preorder.toLE α a₁ = @Preorder.toLE α a₂`, which as ProofLang
  ///   would be `toLE = toLE`; `[i₁ i₂ : FunLike F α β]` for a coercion).
  ///   Another binder may provide it when it has the same class arguments
  ///   (or, since 0.120.0, begins with them, when of the class of a binder
  ///   the instance uses: a mixin, `B : OrderBot α` beside the `A` of
  ///   `OrderBot.toBot A`) and is the same class, a prelude class of the
  ///   same family (the
  ///   order, additive or multiplicative classes), or any class outside the
  ///   prelude whose instances are data (its hierarchy is not known here).
  ///
  /// A decidability instance is never refused. An instance of a class that
  /// is a proposition (`Nonempty α`, `Fact p`) means the same whichever, so
  /// only the first check applies to it (since 0.71.0). The class's arguments are read where they are the extern's
  /// earlier parameters (`[self : DFunLike F α β]`); where one is another
  /// term, only the first check applies.
  ///
  /// A classical instance (`Classical.propDecidable p`) is one search does
  /// not find either ([_refuseClassicalInstance]). For [_statedInstances].
  ///
  /// A class argument at a class-typed implicit parameter of the extern
  /// ([ref]) that nothing the reprint states fixes ([_fixedOf]) is not
  /// compared (since 0.123.0): `OrderTop.toTop {α} {inst : LE α} [self :
  /// OrderTop α]` prints no `inst`, so `A : OrderTop α` at one `LE α` and
  /// `B : OrderTop α` at another both fit its `self`
  /// (`OrderTop.ext_top`, whose `⊤`s read alike).
  ///
  /// Nor does search find one built on an instance that a later binder hides
  /// ([_shadowedInnerInstance], since 0.141.0).
  String? _externInstanceMissed(
    String lean,
    ConstRef ref,
    List<LeanExpr> args,
    int i,
    _Scope s,
  ) {
    final classical = _leanConstantNames(args[i])
        .where((n) => n.startsWith('Classical.'))
        .firstOrNull;
    if (classical != null) return '$lean at a classical instance ($classical)';
    // Nor, where the generated Lean opens `Classical`, one of a priority
    // below its (since 0.145.0): search then takes `propDecidable`
    // (`FiniteDimensional.orthonormalBasisSingleton_repr_apply`).
    if (_leanConstantNames(args[i]).contains(_belowClassical)) {
      return '$lean at $_belowClassical, which search takes last';
    }
    // Nor one for a predicate composed with a function (since 0.148.0), which
    // it finds only where the two are written so: `letI` gives it by hand for
    // `x ∈ f ⁻¹' s` (`Set.piecewise_comp`).
    var instance = args[i];
    while (instance is LeanLam) {
      instance = instance.body;
    }
    if (_leanSpine(instance).$1 case LeanConst(name: _composedPredicate)) {
      return '$lean at $_composedPredicate, which search does not find';
    }
    if (_leanSpine(instance) case (
      LeanConst(name: _valuationRingIsLocal),
      [final ring, ...],
    )) {
      final (carrier, _) = _leanSpine(ring);
      if (carrier is LeanConst &&
          export.constants[carrier.name]?.kind == 'definition') {
        throw _Unsupported(
          '$lean at $_valuationRingIsLocal, of a definition, which search does '
          'not find',
        );
      }
    }
    final c = export.constants[lean];
    // The extern's Lean binders, up to the instance's.
    final leanBinders = <LeanPi>[];
    var t = c?.type;
    while (t is LeanPi && leanBinders.length <= i) {
      leanBinders.add(t);
      t = t.body;
    }
    if (leanBinders.length <= i) return null;
    final binderType = leanBinders[i].type;
    // A parameter may be a family of instances (since 0.134.0: `[t : ∀ i,
    // TopologicalSpace (Y i)]`, given `fun i => generateFrom (g i)`).
    final (classHead, classArgs) = _leanSpine(_leanPiBody(binderType));
    if (classHead is! LeanConst ||
        _subsingletonClasses.contains(classHead.name)) {
      return null;
    }
    // Nor may it find what a proof Lean abstracted proves, whatever it is of
    // (since 0.146.0): a lemma that is no instance, as `haveI` gives
    // (`SMulMemClass.toModule'`, by `SMulMemClass.ofIsScalarTower`). One
    // inside an instance is part of what search finds.
    if (_leanSpine(args[i]).$1 case LeanConst(:final name)
        when name.contains('._proof_')) {
      return '$lean at an abstracted proof ($name)';
    }
    // Nor does it find one that is not registered, whatever its class.
    if (_unregisteredInstance(args[i]) case final name?) {
      return '$lean at $name, which is not registered as an instance';
    }
    if (_unsearchableFamily(args[i], s) case final name?) {
      return '$lean at a member of $name, which search cannot choose';
    }
    if (_isShadowedAtSynonym(args[i])) {
      throw _Unsupported('$lean at an instance search finds another before');
    }
    // The checks below compare the class at one type.
    if (binderType is LeanPi) return null;
    // Search builds no instance from the arguments, whatever its class: a
    // proposition's too (since 0.71.0, when `Nonempty` binders first read
    // back as instances: `apply_invFun_apply`'s `@invFun _ _ ⟨a⟩ f`).
    if (_builtFromArguments(args[i], s)) {
      return '$lean at an instance built from the arguments';
    }
    if (_isAtOtherArguments(ref, args, i, s)) {
      return '$lean at a local instance of a type written otherwise';
    }
    if (_isMemberAtAnotherType(args[i], s)) {
      return '$lean at a member of a family taken at another type';
    }
    if (_isBehindDefinition(leanBinders[i].type, args, i)) {
      return '$lean at an instance only unfolding a definition gives';
    }
    // Nor does it see that a definition of this module is Mathlib's (since
    // 0.154.0): the hypothesis is `HasPullback (Imported.fst' h f)`, and
    // `relativelyRepresentable.lift₃`, an extern, takes one at Mathlib's
    // `fst'`. As [_theorem] names it in the citation.
    if (args[i] is LeanBVar &&
        _leanConstantNames(binderType).any(_definitionByLean.containsKey)) {
      return '$lean at an instance of a definition of this module';
    }
    if (_isPropClassNamed(classHead.name)) return null;
    // The class's arguments, each the extern's parameter `index` places
    // before the instance, at this application; null where the reprint
    // does not tell it (any competitor's argument fits there).
    final fixed = _fixedOf(ref);
    final carriers = <IrTerm?>[];
    // Whether an argument mentions a constant the import does not have, which
    // an unfolding does not add: no binder in scope is at it. (Since 0.146.0;
    // `StrongDual R M := M →L[R] R`, whose `Module R R` is at
    // `Semiring.toAddCommMonoid`, had no unfolding.)
    var atUnimported = false;
    for (final a in classArgs) {
      if (a is! LeanBVar) return null;
      final j = i - 1 - a.index;
      if (j < 0) return null;
      final (parameterHead, _) = _leanSpine(leanBinders[j].type);
      final untold =
          fixed != null &&
          j < fixed.length &&
          !fixed[j] &&
          (leanBinders[j].info == LeanBinderInfo.implicit ||
              leanBinders[j].info == LeanBinderInfo.strictImplicit) &&
          parameterHead is LeanConst &&
          _exportedClasses.contains(parameterHead.name);
      try {
        carriers.add(untold ? null : _term(args[j], s));
      } on _Unsupported {
        if (!_convertingUnfolding) rethrow;
        atUnimported = true;
        carriers.add(null);
      }
    }
    // The binders the instance argument itself uses (it is one of them).
    final used = <int>{};
    void collect(LeanExpr x, int depth) {
      switch (x) {
        case LeanBVar(:final index) when index >= depth:
          used.add(index - depth);
        case LeanApp(:final fn, :final arg):
          collect(fn, depth);
          collect(arg, depth);
        case LeanLam(:final type, :final body) ||
            LeanPi(:final type, :final body):
          collect(type, depth);
          collect(body, depth + 1);
        default:
      }
    }

    collect(args[i], 0);
    // The classes the instance passes through, by Lean name, for a mixin
    // competitor below: those of the instance binders it uses (`OrderBot`
    // of `A` in `OrderBot.toBot A`), and the class each constant in it
    // returns (`OrderBot` of `BoundedOrder.toOrderBot C` in
    // `OrderBot.toBot (BoundedOrder.toOrderBot C)`, a projection chain).
    final usedClasses = <String>{
      for (final k in used)
        if (k < s.length && _isInstanceLike(k, s))
          if (appSpine(s.typeOf(k)).$1 case IrConst(:final ref))
            ?(Prelude.byRef(ref)?.leanName ?? _leanNameOfExtern(ref)),
      ..._resultClassNames(args[i]),
    };
    final family =
        [
          _orderClasses,
          _latticeClasses,
          _additiveClasses,
          _multiplicativeClasses,
        ].where((f) => f.contains(classHead.name)).firstOrNull ??
        _operatorClassProviders[classHead.name];
    final outputs = _outputPositions(classHead.name);
    // The class's arguments up to its last input: search looks by these.
    var inputs = carriers.length;
    while (inputs > 0 && outputs.contains(inputs - 1)) {
      inputs--;
    }
    for (var k = 0; k < s.length; k++) {
      if (used.contains(k) || !_isInstanceLike(k, s)) continue;
      final (head, binderArgs) = appSpine(s.typeOf(k));
      if (head is! IrConst) continue;
      final prelude = Prelude.byRef(head.ref);
      // A binder of a class the instance passes through is compared by the
      // inputs alone (since 0.138.0), as search compares it: `h₂ : Algebra S
      // A` beside `r • x` at `h₁`, an `HSMul S A A` whose last argument
      // `Algebra` does not have. `IsScalarTower.Algebra.ext`'s two sides
      // were read alike.
      final passedThrough = usedClasses.contains(
        prelude?.leanName ?? _leanNameOfExtern(head.ref),
      );
      if (binderArgs.length < (passedThrough ? inputs : carriers.length)) {
        continue;
      }
      var same = !atUnimported;
      for (var a = 0; a < carriers.length && same; a++) {
        same =
            carriers[a] == null ||
            // An instance the binder's type leaves to search says nothing of
            // it (since 0.153.0): `h h' : DayConvolution F G`, at the same
            // functors, each may give `leftKanExtension F G`.
            passedThrough && (outputs.contains(a) || binderArgs[a] is IrHole) ||
            binderArgs[a] == carriers[a];
      }
      if (!same) continue;
      // A mixin over the same arguments (since 0.120.0: `(A B : OrderBot
      // α)`, `OrderBot α [LE α]`, its `LE α` an argument more) provides
      // its class's parents too (`OrderBot.toBot`): `OrderBot.ext_bot`'s
      // `@Bot.bot α (OrderBot.toBot A) = @Bot.bot α (OrderBot.toBot B)`
      // was read `⊥ = ⊥`, both left to search. Only of the class of a
      // binder the instance itself is projected from (`B` beside `A`): any
      // longer binder (`DecidableLE α`, beside a `SemilatticeInf α`'s `⊓`)
      // would count classes whose hierarchy is not known here.
      if (binderArgs.length > carriers.length && !passedThrough) continue;
      final name = prelude?.leanName ?? _leanNameOfExtern(head.ref);
      // A class of one operation gives no other (since 0.148.0), and an
      // additive semigroup no multiplicative one: neither binder of
      // `[AddRightCancelSemigroup α] [One α]` is a rival for what the other
      // gives (`ChainComplex`, whose unfolding was refused for it).
      if (name != classHead.name &&
          (_operatorClassProviders.containsKey(name) &&
                  _operatorClassProviders.containsKey(classHead.name) ||
              _additiveSemigroups.contains(name) &&
                  _operatorClassProviders[classHead.name] ==
                      _multiplicativeClasses)) {
        continue;
      }
      final mayProvide =
          name == classHead.name ||
          (prelude != null
              ? family?.contains(prelude.leanName) ?? false
              : !_isPropClass(head.ref));
      if (mayProvide) {
        return '$lean where two instances may provide it (${s.nameOf(k)} '
            'and the one used)';
      }
    }
    final hiding = _shadowedInnerInstance(used, carriers.nonNulls.toSet(), s);
    if (hiding != null) {
      return '$lean where two instances may provide it (${s.nameOf(hiding)} '
          'and the one used)';
    }
    return null;
  }

  /// The binder of [s] that search takes instead of one of [used], the
  /// binders an extern's instance is built on, at a type inside those of
  /// [carriers] (since 0.141.0), or null: a later one of the same class or
  /// prelude family ([_sameClassFamily]) at the same type, as search tries
  /// the latest first. `uniformContinuous_inf_dom_left₂` has `[ua1 ua2 :
  /// UniformSpace α]`, and the uniformity of `α × β` built on `ua1` was left
  /// to search, which built it on `ua2`.
  ///
  /// Narrower than an operator's check ([_competingInnerInstance]), which
  /// counts an earlier binder and any class not known here: those are found
  /// as they are, and stating them would only lengthen the text. For
  /// [_externInstanceMissed], whose own loop compares at the carriers.
  int? _shadowedInnerInstance(Set<int> used, Set<IrTerm> carriers, _Scope s) {
    for (final k in used) {
      if (k >= s.length || !_isInstanceLike(k, s)) continue;
      final site = _instanceSite(k, s);
      if (site == null || site.anyType || carriers.contains(site.type)) {
        continue;
      }
      // Binders count from the innermost: the lower ones are later.
      for (var j = 0; j < k; j++) {
        if (!_isInstanceLike(j, s)) continue;
        final later = _instanceSite(j, s);
        if (later != null &&
            !later.anyType &&
            later.arity == site.arity &&
            _sameInstanceType(site, later) &&
            _sameClassFamily(later.cls, site.cls) &&
            // The type is a class's first argument alone: `Algebra R B` is
            // no rival of `Algebra R A` (`Ideal.kerLiftAlg`).
            (site.arity == 1 || s.typeOf(j) == s.typeOf(k))) {
          return j;
        }
      }
    }
    return null;
  }

  /// Whether [args]'s instance argument [i], at parameter [i] of [ref] (an
  /// extern or an imported definition), is a local whose class is at an
  /// argument that is the same constant at other arguments than the
  /// parameter's, since 0.144.0: `colimit.post_post`'s `h : HasColimit ((F ⋙
  /// G) ⋙ H)`, which Mathlib gives (`haveI := h`) where a `HasColimit (F ⋙
  /// (G ⋙ H))` is wanted. The two are equal by unfolding `⋙`, which search
  /// does not unfold. Only such arguments: others may be equal in a way
  /// search sees (an abbreviation, a projection of an instance). For
  /// [_externInstanceMissed].
  bool _isAtOtherArguments(ConstRef ref, List<LeanExpr> args, int i, _Scope s) {
    final instance = args[i];
    final params = _paramsOf(ref);
    if (instance is! LeanBVar || i >= params.length) return false;
    final (ownClass, own) = appSpine(
      _withoutInstances(s.typeOf(instance.index)),
    );
    // Only a class at such an argument can differ in it, or (since 0.155.0) one
    // of category theory, at an arrow a functor gives ([_isAtFieldOfOwn]).
    if (!own.any((a) => a is IrApp) &&
        !(ownClass is IrConst &&
            _isOfCategoryTheory(_leanNameOfExtern(ownClass.ref) ?? ''))) {
      return false;
    }
    final infos = _binderInfos(ref);
    final (wantedClass, wanted) = appSpine(
      _withoutInstances(
        instantiateTelescope(params[i].binder.type, [
          for (var j = 0; j < i; j++)
            infos[j] == BinderInfo.instance
                ? const IrHole()
                : _term(args[j], s),
        ]),
      ),
    );
    if (ownClass != wantedClass || own.length != wanted.length) return false;
    return _sameHeadsDiffer(own, wanted) || _isAtFieldOfOwn(own, wanted);
  }

  /// Whether some argument of [wanted] is a functor's value where [own] has a
  /// variable at that position, the functor being a definition Lean does not
  /// unfold in a search (since 0.155.0): `h : HasCoequalizer f g`, given for
  /// `HasCoequalizer ((ofIsReflexivePair f g).map left) ((…).map right)`
  /// (`colimitOfIsReflexivePairIsoCoequalizer`, where Mathlib gives `h` by
  /// hand). For [_isAtOtherArguments].
  bool _isAtFieldOfOwn(List<IrTerm> own, List<IrTerm> wanted) {
    for (final (at, a) in own.indexed) {
      if (a is! IrBVar) continue;
      final (field, args) = appSpine(wanted[at]);
      if (field is! IrConst) continue;
      final name = _leanNameOfExtern(field.ref);
      if (name != 'CategoryTheory.Functor.map' &&
          name != 'CategoryTheory.Functor.obj') {
        continue;
      }
      final values = args.where((x) {
        final (functor, _) = appSpine(x);
        if (functor is! IrConst) return false;
        final constant = export.constants[_leanNameOfExtern(functor.ref)];
        return constant != null &&
            constant.kind == 'definition' &&
            !constant.reducible &&
            _givesFunctor(functor.ref);
      });
      if (values.isNotEmpty) return true;
    }
    return false;
  }

  /// Whether the constant [ref] gives a functor. For [_isAtFieldOfOwn].
  bool _givesFunctor(ConstRef ref) {
    final type = _externs.where((e) => e.ref == ref).firstOrNull?.type;
    if (type == null) return false;
    final (head, _) = appSpine(type);
    return head is IrConst &&
        _leanNameOfExtern(head.ref) == 'CategoryTheory.Functor';
  }

  /// Whether [args]'s instance argument [i], at parameter [i] of [ref], is a
  /// local at a variable type where the parameter is at a definition that
  /// unfolds to it (since 0.153.0): `NontriviallyNormedField 𝕜` for
  /// `NontriviallyNormedField (TangentSpace 𝓘(𝕜, 𝕜) (f x))`, in
  /// `mpullback_mfderivWithin_apply_smul`, which Mathlib states with
  /// `backward.isDefEq.respectTransparency` off. Search finds neither it nor
  /// what is built on it, however much of the instance is stated: the theorem
  /// is refused. For [_statedInstances].
  bool _isAtUnfoldedVariable(
    ConstRef ref,
    List<LeanExpr> args,
    int i,
    _Scope s,
  ) {
    final instance = args[i];
    final params = _paramsOf(ref);
    if (instance is! LeanBVar || i >= params.length) return false;
    final (_, own) = appSpine(s.typeOf(instance.index));
    final wantedType = params[i].binder.type;
    final (_, wanted) = appSpine(wantedType);
    if (own.length != 1 || own.single is! IrBVar) return false;
    // The class at a parameter of the constant's own, given by [args].
    if (wanted.length != 1) return false;
    final carrier = wanted.single;
    if (carrier is! IrBVar || carrier.index >= i) return false;
    final (head, _) = _leanSpine(args[i - 1 - carrier.index]);
    if (head is! LeanConst) return false;
    final constant = export.constants[head.name];
    return constant != null &&
        constant.kind == 'definition' &&
        !constant.reducible;
  }

  /// Whether some argument of [own] is the same constant as [wanted]'s at that
  /// position, at other arguments. For [_isAtOtherArguments].
  static bool _sameHeadsDiffer(List<IrTerm> own, List<IrTerm> wanted) {
    for (final (at, a) in own.indexed) {
      if (a is! IrApp || a == wanted[at]) continue;
      final (head, _) = appSpine(a);
      if (head is IrConst &&
          !head.ref.isStd &&
          head == appSpine(wanted[at]).$1) {
        return true;
      }
    }
    return false;
  }

  /// Whether [instance] is a member `h i` of a local family `h : ∀ i : I₀ E, …`
  /// at a local `i` of another type, equal to the family's only by unfolding
  /// (since 0.150.0): `i : I₀ (pullback₁ f E)`, in a proof about
  /// `PreZeroHypercover.pullbackIso`. Search unfolds no definition to compare
  /// the two. For [_externInstanceMissed].
  bool _isMemberAtAnotherType(LeanExpr instance, _Scope s) {
    final (head, args) = _leanSpine(instance);
    if (head is! LeanBVar || !_isInstanceLike(head.index, s)) return false;
    var family = s.typeOf(head.index);
    for (final a in args) {
      final (binder, body) = switch (family) {
        IrPi(:final binder, :final body) ||
        IrQuant(
          :final binder,
          :final body,
          kind: IrQuantKind.forall,
          bound: null,
        ) => (binder, body),
        _ => (null, null),
      };
      if (binder == null || body == null) return false;
      if (a is LeanBVar &&
          _withoutInstances(s.typeOf(a.index)) !=
              _withoutInstances(binder.type)) {
        return true;
      }
      family = instantiate(body, _term(a, s));
    }
    return false;
  }

  /// Whether the instance argument [i] of [args] is of a class at a field of a
  /// definition (`(Mon.trivial C).X`), [declared] being its parameter's type
  /// under the parameters before, while the instance's own type has there what
  /// the definition unfolds to (since 0.150.0): `GrpObj.instTensorUnit : GrpObj
  /// (𝟙_ C)`, which `Grp.trivial` gives by name. Search unfolds only what is
  /// marked reducible. For [_externInstanceMissed].
  bool _isBehindDefinition(LeanExpr declared, List<LeanExpr> args, int i) {
    final (instance, instanceArgs) = _leanSpine(args[i]);
    if (instance is! LeanConst) return false;
    var own = export.constants[instance.name]?.type;
    for (final a in instanceArgs) {
      if (own is! LeanPi) return false;
      own = leanInstantiate(own.body, [a]);
    }
    if (own == null || own is LeanPi) return false;
    final (ownClass, ownArgs) = _leanSpine(own);
    final (wantedClass, wantedArgs) = _leanSpine(declared);
    if (ownClass is! LeanConst ||
        wantedClass is! LeanConst ||
        ownClass.name != wantedClass.name ||
        ownArgs.length != wantedArgs.length) {
      return false;
    }
    for (final (at, wanted) in wantedArgs.indexed) {
      // The parameter it is, at this application.
      if (wanted is! LeanBVar || wanted.index >= i) continue;
      final (field, fieldArgs) = _leanSpine(args[i - 1 - wanted.index]);
      if (field is! LeanConst || fieldArgs.isEmpty) continue;
      if (export.constants[field.name]?.projection == null) continue;
      final (definition, _) = _leanSpine(fieldArgs.last);
      if (definition is! LeanConst) continue;
      final constant = export.constants[definition.name];
      if (constant == null ||
          constant.kind != 'definition' ||
          constant.reducible ||
          constant.instanceReducible) {
        continue;
      }
      final (ownHead, _) = _leanSpine(ownArgs[at]);
      if (ownHead is LeanConst && ownHead.name != field.name) return true;
    }
    return false;
  }

  /// [t] with every instance argument of its constants a hole, and
  /// η-reduced: what search compares two types by. The same instance may be
  /// reached another way (a topology through a norm or a metric), and
  /// `Subtype p` is `Subtype (fun a => p a)`. For [_isAtOtherArguments].
  IrTerm _withoutInstances(IrTerm t) => transformTerm(t, (x, _) {
    if (x is IrApp) {
      final (head, args) = appSpine(x);
      final infos = head is IrConst ? _binderInfos(head.ref) : const [];
      return mkApps(head is IrConst ? head : _withoutInstances(head), [
        for (final (i, a) in args.indexed)
          i < infos.length && infos[i] == BinderInfo.instance
              ? const IrHole()
              : _withoutInstances(a),
      ]);
    }
    if (x is! IrLam) return null;
    final body = _withoutInstances(x.body);
    return body is IrApp &&
            body.arg is IrBVar &&
            (body.arg as IrBVar).index == 0 &&
            !hasLooseBVar(body.fn, 0)
        ? shiftLooseBVars(body.fn, -1)
        : IrLam(x.binder.withType(_withoutInstances(x.binder.type)), body);
  });

  /// Which instance arguments of [lean]'s application to [args] (at [ref]:
  /// an extern or an imported definition) are stated, `f{i}`, rather than
  /// left to search as holes (since 0.75.0, `doc/language_spec.md` §5.3):
  /// each one search may miss ([_externInstanceMissed]), and every
  /// instance argument before it in its run (the parameters between two
  /// explicit ones), since braces fill a run's instance parameters in
  /// order (one search finds, stated, is the Lean term itself, so means
  /// the same). Also a parent projection's local instance in a definition's
  /// body (since 0.129.0, [_bodyStatesInstance]): `le{PreorderToLE{x}}`, as
  /// the checker unfolds no definition whose value holds a hole. A run
  /// after an explicit parameter too (since 0.80.0; refused before):
  /// `DecidableLE(α){i}`, braces after the call. Another run's instances
  /// stay holes. For [_app].
  Set<int> _statedInstances(
    String lean,
    ConstRef ref,
    List<LeanExpr> args,
    _Scope s,
  ) {
    final infos = _binderInfos(ref);
    final stated = <int>{};
    for (var i = 0; i < args.length && i < infos.length; i++) {
      if (infos[i] != BinderInfo.instance) continue;
      // Inside an operator's instance beside a rival, every one (since
      // 0.139.0), but a decidability instance, which means the same
      // whichever it is.
      final byOperator =
          _statesEveryInstance && !_isSubsingletonParameter(lean, i);
      if (_isAtUnfoldedVariable(ref, args, i, s)) {
        throw _Unsupported(
          '$lean at an instance of the type a definition unfolds to',
        );
      }
      if (!byOperator &&
          _externInstanceMissed(lean, ref, args, i, s) == null &&
          !(_isParentProjection(lean) && _bodyStatesInstance(args[i]))) {
        continue;
      }
      // This one, and the instances before it in its run.
      for (var j = i; j >= 0 && infos[j] != BinderInfo.explicit; j--) {
        if (infos[j] == BinderInfo.instance) stated.add(j);
      }
    }
    return stated;
  }

  /// Whether parameter [i] of the Lean constant [lean] is an instance of one
  /// of [_subsingletonClasses], or a family of them. For
  /// [_statedInstances].
  bool _isSubsingletonParameter(String lean, int i) {
    var type = export.constants[lean]?.type;
    for (var j = 0; j < i && type is LeanPi; j++) {
      type = type.body;
    }
    if (type is! LeanPi) return false;
    final (head, _) = _leanSpine(_leanPiBody(type.type));
    return head is LeanConst && _subsingletonClasses.contains(head.name);
  }

  /// The implicit arguments of [lean]'s application to [args] (at [ref]:
  /// an extern or an imported definition) that are left to Lean as an
  /// instance argument is, holes (since 0.104.0): each at a parameter
  /// whose type is a class's ([_exportedClasses]: `{a: Min(α)}`, `{a'':
  /// FunLike(F, α, β)}`, how Lean's projections of a class take its
  /// instance parameters, `InfHomClass.map_inf`'s) that nothing the
  /// reprint states fixes ([_fixedParameters]: no explicit parameter's
  /// type, the result type, nor a fixed implicit's type mentions it;
  /// `Quotient.congr`'s `{ra: Setoid(α)}` is in its result
  /// `Equiv(Quotient(α, ra), …)`), so its elaborator leaves it to Lean,
  /// where Lean's term has the instance search finds
  /// (`SemilatticeInf.toMin α _`). Only where Lean can solve it too: its
  /// own type of the constant mentions it in a later instance parameter's
  /// type or the result (`map_inf`'s `[self : InfHomClass F α β]` and
  /// `⊓`, which the IR leaves to search), as Lean solves an implicit `_`
  /// by unification only. A local too (`inst` of `[inst : Min α]`): the
  /// elaborator leaves the implicit to Lean all the same, whose search
  /// finds the local. Not where search may miss the one Lean's term has
  /// ([_externInstanceMissed]): that stays stated, as before; unless (since
  /// 0.123.0) a later instance argument that mentions it is itself in
  /// [stated] ([_statedInstances]), whose type gives it to Lean by
  /// unification, no search made (`OrderTopToTop{A}`'s `LE α`, `A`'s own).
  /// Where that type, as the IR has it, mentions the implicit (a class that
  /// takes it as an explicit parameter), the elaborator solves it from the
  /// stated instance, so it is no hole. Each position maps to whether a
  /// stated instance gives it (no search, so a classical one is not
  /// refused). For [_app].
  Map<int, bool> _implicitInstances(
    String lean,
    ConstRef ref,
    List<LeanExpr> args,
    Set<int> stated,
    _Scope s,
  ) {
    final definitionParams = _definitionParams[ref];
    final extern = _externs.where((e) => e.ref == ref).firstOrNull;
    final params = definitionParams ?? extern?.params;
    // The result type, under every parameter; a definition's too since
    // 0.137.0 (`LinearEquiv.toEquiv`'s `{modM₂}`, stated before, which its
    // reprint leaves out).
    final result = definitionParams == null
        ? extern?.type
        : _definitionTypes[ref];
    final leanType = export.constants[lean]?.type;
    if (params == null || result == null || leanType == null) {
      return const {};
    }
    // Lean's binders, as many as the IR's parameters.
    final leanBinders = <LeanPi>[];
    LeanExpr leanResult = leanType;
    while (leanResult is LeanPi && leanBinders.length < params.length) {
      leanBinders.add(leanResult);
      leanResult = leanResult.body;
    }
    if (leanBinders.length != params.length) return const {};
    final fixed = _fixedParameters(params, result);
    // Whether the constant's result is a proposition: its calls are proofs.
    // Read only where the rule below asks.
    late final isProof = () {
      final resultScope = _Scope();
      for (final p in params) {
        resultScope.push(
          p.binder.name,
          p.binder.type,
          instance: p.kind == ContextKind.instance,
        );
      }
      return _isProp(result, resultScope);
    }();
    final found = <int, bool>{};
    for (var i = 0; i < args.length && i < params.length; i++) {
      final p = params[i];
      if (fixed[i] ||
          p.kind == ContextKind.instance ||
          (p.binder.info != BinderInfo.implicit &&
              p.binder.info != BinderInfo.strictImplicit)) {
        continue;
      }
      // An output that is an instance, `{_ : outParam (∀ X Y, FunLike …)}`, is
      // left to search too, a family of them as it is.
      final declared = leanBinders[i].type;
      final unmarked = _withoutLeanOutParam(declared);
      final (classHead, _) = _leanSpine(
        identical(unmarked, declared) ? declared : _leanPiBody(unmarked),
      );
      if (classHead is! LeanConst ||
          !_exportedClasses.contains(classHead.name)) {
        continue;
      }
      // Lean recovers it: an explicit argument's type gives it, though the
      // IR's leaves it out (since 0.137.0: `LinearMap.comp`'s `{module_M₂}`,
      // in `g : M₂ →ₛₗ[σ₂₃] M₃` and not in the result; its bound variable
      // there is `j - 1 - i`), or the result does; not where the result
      // alone does and the argument is a local (since 0.137.0):
      // `AddEquiv.toIntLinearEquiv {modM : Module ℤ M} … (e : M ≃+ M₂) : M
      // ≃ₗ[ℤ] M₂` in an equation leaves `modM` to no one, and it is stated,
      // `{modM := modM}`. Where the call is a proof, its implicits are not
      // named, and the proposition it proves gives it to Lean.
      final byArgument = [
        for (var j = i + 1; j < params.length && j < args.length; j++)
          if (leanBinders[j].info.isExplicit &&
              leanHasLooseBVar(leanBinders[j].type, j - 1 - i) &&
              // A proof only where it is itself an argument of the type
              // (`{re₁}` of `e : M ≃ₛₗ[σ] M₂`): two proofs are equal to
              // Lean without a look inside, so one built with it
              // (`LinearEquiv.ofLinearMap`'s `h₁ : f.comp g = id`, whose
              // `comp` takes `RingHomInvPair.triples₂ re₁₂`) gives nothing.
              (!_isPropClassNamed(classHead.name) ||
                  _leanSpine(leanBinders[j].type).$2
                      .any((a) => a is LeanBVar && a.index == j - 1 - i)))
            j,
      ].isNotEmpty;
      var recovered =
          byArgument ||
          leanHasLooseBVar(leanResult, params.length - 1 - i) &&
              (args[i] is! LeanBVar || isProof);
      // By an explicit argument's type (since 0.137.0: `Submodule.module p`
      // of `p.subtype.comp f`, which search may also miss), or by a stated
      // instance's: exactly, not by search ([given]); in the IR too, when
      // the type there has it ([solved]).
      var given = byArgument;
      var solved = false;
      for (var j = i + 1; j < params.length; j++) {
        if (leanBinders[j].info != LeanBinderInfo.instImplicit ||
            !leanHasLooseBVar(leanBinders[j].type, j - 1 - i)) {
          continue;
        }
        recovered = true;
        if (!stated.contains(j)) continue;
        given = true;
        if (hasLooseBVar(params[j].binder.type, j - 1 - i)) solved = true;
      }
      if (!recovered || solved) continue;
      if (!given && _externInstanceMissed(lean, ref, args, i, s) != null) {
        continue;
      }
      found[i] = given;
    }
    return found;
  }

  /// [_fixedParameters] of the extern [ref]; null for a definition, whose
  /// result type is not known here. For [_externInstanceMissed].
  List<bool>? _fixedOf(ConstRef ref) {
    final extern = _externs.where((e) => e.ref == ref).firstOrNull;
    return extern == null ? null : _fixedParameters(extern.params, extern.type);
  }

  /// Which of [params] (with the [result] type under them all) the
  /// reprint's elaborator solves from what it states: an explicit
  /// parameter (given), and an implicit one the result type, an explicit
  /// parameter's type or a fixed implicit's type mentions, as
  /// `hasUndeterminedImplicit` reads them (`{x : T α c}` fixed by `(y : U
  /// x)` fixes `c` in turn). An instance parameter fixes nothing (it is
  /// left to search). For [_implicitInstances].
  static List<bool> _fixedParameters(
    List<IrContextEntry> params,
    IrTerm result,
  ) {
    final n = params.length;
    final fixed = List.filled(n, false);
    // Later parameters first: each one's fixedness is then known when an
    // earlier one asks.
    for (var i = n - 1; i >= 0; i--) {
      final p = params[i];
      if (p.kind != ContextKind.instance &&
          p.binder.info == BinderInfo.explicit) {
        fixed[i] = true;
        continue;
      }
      if (p.kind == ContextKind.instance) continue;
      var mentioned = hasLooseBVar(result, n - 1 - i);
      for (var j = i + 1; j < n && !mentioned; j++) {
        mentioned =
            fixed[j] &&
            params[j].kind != ContextKind.instance &&
            hasLooseBVar(params[j].binder.type, j - 1 - i);
      }
      fixed[i] = mentioned;
    }
    return fixed;
  }

  /// The Lean names of the classes in the export: each constant heading
  /// an instance binder's type in some exported constant's type
  /// (`[self : InfHomClass F α β]`, `[Min α]`), resolved once on first
  /// use. Unlike [_classExterns], which grows as declarations are
  /// converted, it does not depend on which use is converted first, so a
  /// term imports alike wherever it appears. For [_implicitInstances].
  late final Set<String> _exportedClasses = () {
    final classes = <String>{};
    for (final c in export.constants.values) {
      var t = c.type;
      while (t is LeanPi) {
        if (t.info == LeanBinderInfo.instImplicit) {
          final b = _leanPiBody(_withoutLeanOutParam(t.type));
          if (_leanSpine(b).$1 case LeanConst(:final name)) classes.add(name);
        }
        t = t.body;
      }
    }
    return classes;
  }();

  /// [type] without an `outParam` around it: Lean's mark on a class's output,
  /// no class itself (since 0.148.0). Mathlib's `[_ : outParam (∀ X Y, FunLike
  /// …)]` made it one, and `forget C`'s `{FC : outParam …}`, no instance, was
  /// then left to search and read back as another term. For
  /// [_exportedClasses] and [_implicitInstances].
  static LeanExpr _withoutLeanOutParam(LeanExpr type) {
    final (head, args) = _leanSpine(type);
    return head is LeanConst && head.name == 'outParam' && args.length == 1
        ? args.single
        : type;
  }

  /// How each leading parameter of [ref] (an extern or an imported
  /// definition) is given: explicit, implicit or instance. For
  /// [_statedInstances].
  List<BinderInfo> _binderInfos(ConstRef ref) {
    if (ref.isStd) {
      final infos = <BinderInfo>[];
      for (var t = Prelude.byRef(ref)?.type; t is IrPi; t = t.body) {
        infos.add(t.binder.info);
      }
      return infos;
    }
    return [
      for (final p in _paramsOf(ref))
        p.kind == ContextKind.instance ? BinderInfo.instance : p.binder.info,
    ];
  }

  /// The parameters of [ref], an extern or a definition of this import, or
  /// none for any other. For [_binderInfos] and [_isAtOtherArguments].
  List<IrContextEntry> _paramsOf(ConstRef ref) =>
      _definitionParams[ref] ??
      _externs.where((e) => e.ref == ref).firstOrNull?.params ??
      const [];

  /// The Lean name of the extern [ref] of this import, if it is one. For
  /// [_externInstanceMissed].
  String? _leanNameOfExtern(ConstRef ref) =>
      _externs.where((e) => e.ref == ref).firstOrNull?.leanName;

  /// Whether the Lean constant [name] is a class whose instances are
  /// proofs (its type ends in `Prop`: `Nonempty`, `Fact`). For
  /// [_externInstanceMissed].
  bool _isPropClassNamed(String name) {
    var t = export.constants[name]?.type;
    while (t is LeanPi) {
      t = t.body;
    }
    return t is LeanSort && t.level.concrete == 0;
  }

  /// Lean name → std entry, for the entries *with* implicit parameters
  /// (`Finset.prod {β α} [CommMonoid β] s f` is `∏`), which need their
  /// arguments aligned ([_stdWithImplicits]).
  ///
  /// Not the operators' explicit-instance forms ([Prelude.instanceForms],
  /// `Max.max` too): an operator is its prelude entry at the instance
  /// search finds, and its form at an explicit one only where search would
  /// not find it ([_atStatedInstance]).
  static final Map<String, StdEntry> _stdWithImplicitsByLean = {
    for (final e in Prelude.entries)
      if (e.type is IrPi &&
          (e.type as IrPi).binder.info != BinderInfo.explicit &&
          !Prelude.instanceForms.containsValue(e))
        _leanCoreName(e.leanName): e,
  };

  /// The prelude's `max` and `min` (Mathlib's `⊔` and `⊓` too), by Lean
  /// name: their instance may come from any order or lattice class in
  /// scope, of which the prelude has `LinearOrder`. For [_stdWithImplicits].
  static const _latticeFunctions = {'Max.max', 'Min.min'};

  /// The entries whose name a source may write without all of their explicit
  /// arguments (`g = finsetFilter(p)`, `op = finsetSum`): the finite filter
  /// and the big operators. For [_stdWithImplicits].
  static final _writtenWithoutArguments = {
    Prelude.filter.ref,
    Prelude.bigProd.ref,
    Prelude.bigSum.ref,
  };

  /// Classes with at most one instance up to equality (decidability): an
  /// instance of one built from the arguments means the same as the one
  /// search finds. For [_stdWithImplicits].
  static const _subsingletonClasses = {
    'Decidable',
    'DecidablePred',
    'DecidableRel',
    'DecidableEq',
  };

  /// Whether the prelude's [entry] returns a matrix, a function of its
  /// indices (`transpose`). For [_stdWithImplicits].
  static bool _givesMatrix(StdEntry entry) {
    var type = entry.type;
    while (type is IrPi) {
      type = type.body;
    }
    return appSpine(type).$1 == Prelude.matrix.term;
  }

  /// A fully applied std constant with implicit parameters, as its std
  /// entry: the Lean binders are aligned with the entry's — Lean's
  /// instance arguments the entry leaves to Lean are dropped, any the entry
  /// keeps become holes (as the elaborator leaves them), or are stated where
  /// search may miss them ([_statedInstances]). Null unless the arities then
  /// match exactly, but for the entries of [_writtenWithoutArguments]
  /// (anything else stays an extern).
  IrTerm? _stdWithImplicits(LeanConst head, List<LeanExpr> args, _Scope s) {
    final std = _stdWithImplicitsByLean[head.name];
    final lean = export.constants[head.name];
    if (std == null || lean == null) return null;
    final irInfos = <BinderInfo>[];
    for (var t = std.type; t is IrPi; t = t.body) {
      irInfos.add(t.binder.info);
    }
    final leanInfos = <LeanBinderInfo>[];
    final leanBinderTypes = <LeanExpr>[];
    for (var t = lean.type; t is LeanPi; t = t.body) {
      leanInfos.add(t.info);
      leanBinderTypes.add(t.type);
    }
    // `Finset.filter p` without its set, `@Finset.filter α p d`, is
    // `finsetFilter(p)` (since 0.130.0), and `Finset.sum` without its
    // function or its set too `finsetSum(s)` or `finsetSum` (since 0.132.0),
    // which the source may write: as an extern, offline verification took it
    // for another statement. Only explicit arguments may be missing, so
    // every instance is there to be checked.
    final missing = leanInfos.length - args.length;
    // A matrix applied to its indices (since 0.136.0): `Mᵀ j i` is
    // `transpose(M)(j, i)`, the entry's own application applied on.
    if (missing < 0 && _givesMatrix(std)) {
      final own = _stdWithImplicits(head, args.sublist(0, leanInfos.length), s);
      return own == null
          ? null
          : mkApps(own, [
              for (final a in args.skip(leanInfos.length)) _term(a, s),
            ]);
    }
    if (missing != 0) {
      final partial =
          missing > 0 &&
          _writtenWithoutArguments.contains(std.ref) &&
          leanInfos
              .skip(args.length)
              .every((i) => i == LeanBinderInfo.defaultInfo);
      if (!partial) return null;
    }
    final irInstances = irInfos.where((i) => i == BinderInfo.instance).length;
    final leanInstances = leanInfos
        .where((i) => i == LeanBinderInfo.instImplicit)
        .length;
    // Either one-for-one, or the entry omits all of Lean's instances.
    final dropInstances = irInstances == 0 && leanInstances > 0;
    final kept = [
      for (var i = 0; i < args.length; i++)
        if (!(dropInstances && leanInfos[i] == LeanBinderInfo.instImplicit)) i,
    ];
    if (kept.length != irInfos.length - missing) return null;
    // A dropped instance is found again by search, as an operator's is
    // (since 0.60.0): refused when built from the arguments (`min` at
    // `Subtype.semilatticeInf … Pinf`), and for `max`/`min` when another
    // binder in scope may provide it ([_refuseOperatorInstance]). The
    // carrier is the first argument (`Max.max {α} [Max α]`).
    if (dropInstances && args.isNotEmpty) {
      final carrier = _term(args.first, s);
      for (var i = 0; i < args.length; i++) {
        if (leanInfos[i] != LeanBinderInfo.instImplicit) continue;
        // A decidability instance (`Finset.filter`'s `DecidablePred p`,
        // `fun x => Nat.decLt x m`, which mentions the arguments) is a
        // subsingleton: whichever search finds, the meaning is the same.
        final (classHead, _) = _leanSpine(leanBinderTypes[i]);
        if (classHead is LeanConst &&
            _subsingletonClasses.contains(classHead.name)) {
          // The same meaning, but not the same term: Lean's check compares
          // terms, and a theorem about the choice itself
          // (`Finset.filter_congr_decidable`) would say `a = a`.
          if (stateLocalInstances) {
            if (_decidabilityMissed(args[i], s) case final missed?) {
              throw _Unsupported('${head.name} at $missed');
            }
          }
          continue;
        }
        if (_latticeFunctions.contains(head.name)) {
          _refuseOperatorInstance(
            head.name,
            args[i],
            carrier,
            s,
            providers: const {'LinearOrder'},
          );
        } else if (_externInstanceMissed(head.name, std.ref, args, i, s)
            case final missed?) {
          // As an extern's (since 0.132.0; only one built from the arguments
          // was before): beside a second `AddCommMonoid(M)`, `∑ x ∈ s: f(x)`
          // does not tell which one it sums with, and a theorem that the two
          // sums agree read as `finsetSum(s, f) = finsetSum(s, f)`. The entry
          // has no parameter to state it at, Lean's constant has: an extern,
          // which states it (since 0.139.0: `InvInv{SetInv}(s)`; refused
          // before, and still with [stateLocalInstances] off).
          if (!stateLocalInstances) throw _Unsupported(missed);
          return null;
        }
      }
    }
    // An instance the entry keeps is stated where search may miss it, as an
    // extern's is (since 0.130.0): `nhds{t₁}(a)` beside a second
    // `TopologicalSpace(α)`. Left to search, `@nhds α t₁ a = @nhds α t₂ a`
    // became `nhds(a) = nhds(a)`. Not for offline verification
    // ([stateLocalInstances]), whose source may leave it to search.
    final stated = dropInstances || !stateLocalInstances
        ? const <int>{}
        : _statedInstances(head.name, std.ref, args, s);
    if (stated.isNotEmpty && !Prelude.takesInstance(std.ref)) {
      throw _Unsupported(
        '${head.name} at an instance search may miss, which it takes no '
        'braces for',
      );
    }
    IrTerm fn = IrConst(std.ref);
    for (var j = 0; j < kept.length; j++) {
      final hole =
          irInfos[j] == BinderInfo.instance && !stated.contains(kept[j]);
      if (hole) _refuseClassicalInstance(head.name, args[kept[j]]);
      fn = IrApp.indexed(fn, hole ? const IrHole() : _term(args[kept[j]], s));
    }
    return fn;
  }

  /// Why Lean's search does not find the decidability instance [instance]
  /// (under [s]), or null when it may (since 0.133.0): it uses a binder of
  /// the theorem, itself (`h`), applied (`fun x => h x a`) or inside
  /// another instance (`instDecidableAnd (h x) …`), where
  /// - a later binder decides the same (`Finset.filter_congr_decidable`'s
  ///   `(h : DecidablePred p) [DecidablePred p]`): search takes the latest;
  /// - or the binder's proposition does not mention one of its arguments
  ///   (`Finset.filter_true`'s `{h : DecidablePred fun _ => True}`): search
  ///   cannot tell which argument to give it.
  ///
  /// Any other instance is taken for the one search finds, as before. For
  /// [_stdWithImplicits], whose entries have no parameter to state it at.
  String? _decidabilityMissed(LeanExpr instance, _Scope s) {
    String? missed;
    // [locals] are the types of the λs of [instance] passed, outermost first.
    void visit(LeanExpr e, List<LeanExpr> locals) {
      if (missed != null) return;
      switch (e) {
        case LeanLam(:final type, :final body):
          visit(body, [...locals, type]);
        case LeanBVar() || LeanApp():
          final (head, args) = _leanSpine(e);
          if (head is LeanBVar) {
            final binder = head.index - locals.length;
            if (binder >= 0) {
              missed = _decidingBinderMissed(binder, args, locals, s);
            }
          }
          for (final a in args) {
            visit(a, locals);
          }
        default:
      }
    }

    visit(instance, const []);
    return missed;
  }

  /// [_decidabilityMissed] for one use of a binder of the theorem: [binder]
  /// (an index of [s]) applied to [args], under λs of the types [locals].
  /// Null too when it is no decidability instance.
  String? _decidingBinderMissed(
    int binder,
    List<LeanExpr> args,
    List<LeanExpr> locals,
    _Scope s,
  ) {
    final own = _decidedBy(s.typeOf(binder));
    if (own == null || args.length > own.searched.length) return null;
    final arity = own.searched.length;
    for (var i = 0; i < arity; i++) {
      if (!own.searched[i] && !hasLooseBVar(own.proposition, arity - 1 - i)) {
        return 'the decidability instance ${s.nameOf(binder)}, of a constant '
            'predicate, which search does not find';
      }
    }
    // Binders count from the innermost: the lower ones are later.
    final later = [
      for (var k = 0; k < binder; k++)
        if (_decidedBy(s.typeOf(k)) case final family?) (k, family),
    ];
    // Only now, as converting an argument may add an extern to the import.
    if (later.isEmpty) return null;
    var inner = s;
    for (final type in locals) {
      inner = inner.child('x', _term(type, inner));
    }
    // The proposition decided here: at [args], and at unknowns of its own
    // (negative ids) for the arguments not given (`h` as a whole family).
    final given = [
      for (final a in args)
        _openProposition(_term(a, inner), const [], locals: 0),
      for (var i = args.length; i < arity; i++) IrFVar(-1 - i, '_'),
    ];
    IrTerm decided(IrTerm t) =>
        _openProposition(t, given, locals: locals.length);
    final proposition = decided(own.proposition);
    for (final (k, family) in later) {
      final unknowns = [
        for (var i = 0; i < family.searched.length; i++) IrMVar(i),
      ];
      IrTerm pattern(IrTerm t) =>
          _openProposition(t, unknowns, locals: locals.length);
      final found = <int, IrTerm?>{};
      final sameType = switch ((family.at, own.at)) {
        (final theirs?, final ours?) => _instanceMatches(
          pattern(theirs),
          decided(ours),
          found,
        ),
        // Told by the propositions, or not at all.
        _ => true,
      };
      if (sameType &&
          _instanceMatches(pattern(family.proposition), proposition, found) &&
          // Search must find every argument: from the proposition, or, an
          // instance, by itself.
          [
            for (var i = 0; i < family.searched.length; i++)
              family.searched[i] || found.containsKey(i),
          ].every((known) => known)) {
        return 'the decidability instance ${s.nameOf(binder)}, where search '
            'takes ${s.nameOf(k)}: which one is not stated in ProofLang';
      }
    }
    return null;
  }

  /// What an instance of [type] decides, or null when [type] is no
  /// decidability class nor a family of one: the `proposition`, under one
  /// variable per argument the family takes, and for each whether search
  /// finds it as an instance (`searched`). `DecidablePred p`, `(x : α) →
  /// Decidable (p x)` and `DecidablePred fun x => p x` all decide `p(x)`,
  /// as Lean's search unfolds the first and last. A relation between
  /// arguments does not show their type (`a = b` for `DecidableEq α` and
  /// `DecidableEq β` alike): `at` is that type, under the same variables,
  /// or null where the proposition is no such relation. For
  /// [_decidingBinderMissed].
  ({List<bool> searched, IrTerm proposition, IrTerm? at})? _decidedBy(
    IrTerm type,
  ) {
    final searched = <bool>[];
    // Each argument's type, under the arguments before it.
    final domains = <IrTerm>[];
    var t = type;
    while (t is IrPi) {
      searched.add(t.binder.info == BinderInfo.instance);
      domains.add(t.binder.type);
      t = t.body;
    }
    final (head, args) = appSpine(t);
    if (head is! IrConst || args.isEmpty) return null;
    final name =
        Prelude.byRef(head.ref)?.leanName ?? _leanNameOfExtern(head.ref);
    // The arguments the class itself adds: `DecidableRel r` decides `r a b`.
    final added = switch (name) {
      'Decidable' => 0,
      'DecidablePred' => 1,
      'DecidableRel' || 'DecidableEq' || 'DecidableLE' || 'DecidableLT' => 2,
      _ => null,
    };
    if (added == null) return null;
    searched.addAll(List.filled(added, false));
    final relation = switch (name) {
      'DecidableEq' => IrBinaryOp.eq,
      'DecidableLE' => IrBinaryOp.le,
      'DecidableLT' => IrBinaryOp.lt,
      _ => null,
    };
    if (relation != null) {
      return (
        searched: searched,
        proposition: IrBinary(
          relation,
          const IrBVar(1, 'a'),
          const IrBVar(0, 'b'),
        ),
        at: shiftLooseBVars(args.first, added),
      );
    }
    final proposition = betaReduce(
      mkApps(shiftLooseBVars(args.last, added), [
        for (var i = added - 1; i >= 0; i--) IrBVar(i, 'x'),
      ]),
    );
    // `(a b : α) → Decidable (a = b)`: the type of `a`, the variable that
    // many arguments from the last.
    IrTerm? at;
    if (proposition case IrBinary(left: IrBVar(:final index))) {
      final position = searched.length - 1 - index;
      if (position >= 0 && position < domains.length) {
        at = shiftLooseBVars(domains[position], index + 1);
      }
    }
    return (searched: searched, proposition: proposition, at: at);
  }

  /// [term], under one variable for each of [values] (outermost first), at
  /// those values, β-reduced, with every variable of the scope free: named
  /// by its index in the scope that has [locals] more binders than [term]'s.
  /// Free, a variable reads the same under any binder of a term, as
  /// [_instanceMatches] needs. [values] have no loose variable. For
  /// [_decidingBinderMissed].
  static IrTerm _openProposition(
    IrTerm term,
    List<IrTerm> values, {
    required int locals,
  }) => betaReduce(
    transformTerm(term, (t, depth) {
      if (t is! IrBVar || t.index < depth) return null;
      final i = t.index - depth;
      return i < values.length
          ? values[values.length - 1 - i]
          : IrFVar(i - values.length + locals, t.name);
    }),
  );

  /// Whether [pattern] is [target] for some value of its metavariables, as
  /// Lean's search matches an instance's conclusion with its goal; [found]
  /// collects them. One applied to arguments (`?q(x)`) is taken to match
  /// anything, its value null: it then only refuses more. [pattern] and
  /// [target] are terms or parts of them ([IrTerm.props]). For
  /// [_decidingBinderMissed].
  static bool _instanceMatches(
    Object? pattern,
    Object? target,
    Map<int, IrTerm?> found,
  ) {
    if (pattern is IrTerm) {
      if (target is! IrTerm) return false;
      if (pattern is IrMVar) {
        // A value that mentions a variable bound inside [target] is none.
        if (hasLooseBVars(target)) return false;
        final known = found.putIfAbsent(pattern.id, () => target);
        return known == null || known == target;
      }
      final (head, args) = appSpine(pattern);
      if (head is IrMVar && args.isNotEmpty) {
        visitTerm(pattern, (t, _) {
          if (t is IrMVar) found.putIfAbsent(t.id, () => null);
        });
        return true;
      }
      return pattern.runtimeType == target.runtimeType &&
          _instanceMatches(pattern.props, target.props, found);
    }
    if (pattern is List) {
      if (target is! List || pattern.length != target.length) return false;
      for (var i = 0; i < pattern.length; i++) {
        if (!_instanceMatches(pattern[i], target[i], found)) return false;
      }
      return true;
    }
    if (pattern is IrBinder) {
      return target is IrBinder &&
          _instanceMatches(pattern.type, target.type, found);
    }
    return pattern == target;
  }

  /// `LE.le` / `Max.max` / `Min.min` applied at `Set α` with exactly
  /// Mathlib's set instance (`Set.instLE α`, `Set.instMax α`,
  /// `Set.instMin α`): the set operator it is (see [_app]).
  static IrBinaryOp? _setLatticeOp(String head, List<LeanExpr> args) {
    final (op, instance) = switch (head) {
      'LE.le' => (IrBinaryOp.subset, 'Set.instLE'),
      'Max.max' => (IrBinaryOp.union, 'Set.instMax'),
      'Min.min' => (IrBinaryOp.inter, 'Set.instMin'),
      _ => (null, null),
    };
    if (op == null || args.length != 4) return null;
    (LeanExpr, List<LeanExpr>) spineOf(LeanExpr e) =>
        e is LeanApp ? e.spine : (e, const <LeanExpr>[]);
    final (typeHead, typeArgs) = spineOf(args[0]);
    final (instHead, instArgs) = spineOf(args[1]);
    if (typeHead is! LeanConst ||
        typeHead.name != 'Set' ||
        typeArgs.length != 1 ||
        instHead is! LeanConst ||
        instHead.name != instance ||
        instArgs.length != 1) {
      return null;
    }
    return op;
  }

  /// `LE.le` / `Max.max` / `Min.min` applied (under [s]) at `Finset α` with
  /// Mathlib's own instance, `Finset.instPartialOrder` (whose `≤` is `⊆`),
  /// `Finset.instMax` or `Finset.instMin`: the set operator it is, since
  /// 0.131.0. Read as `≤`, `max` and `min` before, so `verify --offline` took
  /// a theorem written with `⊆`, `∪` or `∩` for another statement. For
  /// [_app], beside [_setLatticeOp].
  ///
  /// `∪` and `∩` have no form at an instance, and theirs holds a
  /// `DecidableEq α`: where search may find another ([_operatorInstanceMissed]:
  /// two `DecidableEq α` in scope) or cannot find it (a classical one), null,
  /// and the operator's own form states or refuses it, as before. Not with
  /// [stateLocalInstances] off: every decidability instance means the same,
  /// and offline verification compares what the source wrote.
  IrBinaryOp? _finsetLatticeOp(String head, List<LeanExpr> args, _Scope s) {
    if (args.length != 4) return null;
    final (type, typeArgs) = _leanSpine(args[0]);
    if (type is! LeanConst || type.name != 'Finset' || typeArgs.length != 1) {
      return null;
    }
    var (instance, instanceArgs) = _leanSpine(args[1]);
    // `Preorder.toLE (PartialOrder.toPreorder (Finset.instPartialOrder α))`:
    // each parent projection's last argument is the instance it projects.
    if (head == 'LE.le') {
      for (final projection in const [
        'Preorder.toLE',
        'PartialOrder.toPreorder',
      ]) {
        if (instance is! LeanConst ||
            instance.name != projection ||
            instanceArgs.length != 2) {
          return null;
        }
        (instance, instanceArgs) = _leanSpine(instanceArgs.last);
      }
    }
    if (instance is! LeanConst) return null;
    final op = switch ((head, instance.name)) {
      ('LE.le', 'Finset.instPartialOrder') => IrBinaryOp.subset,
      ('Max.max', 'Finset.instMax') => IrBinaryOp.union,
      ('Min.min', 'Finset.instMin') => IrBinaryOp.inter,
      _ => null,
    };
    if (op == null || !stateLocalInstances) return op;
    // `⊆` is read at the first operand's own type, as `≤` is: stated instead
    // where that is another (`x : Foo α`, `Foo α` a synonym of `Finset α`).
    if (head == 'LE.le' && _readsAtAnotherType(args, s)) return null;
    final classical = _leanConstantNames(args[1])
        .any((n) => n.startsWith('Classical.'));
    final missed = _operatorInstanceMissed(
      head,
      args[1],
      _term(args[0], s),
      s,
      providers: _instanceFormsByLean[head]?.$2,
    );
    return classical || missed != null ? null : op;
  }

  /// `@SDiff.sdiff α i a b`, given as its arguments [args] (under [s]), as
  /// the extern at its instance, `SDiffSdiff{i}(a, b)` (since 0.126.0; `\`
  /// has no form at an instance), or null where `\` says it. Only at an
  /// `i` that is a local instance or a member of a local family, and `α` no
  /// set nor function type; stated
  /// - in a definition's body or an extern's unfolding, always: `\` drops
  ///   `i`, so `symmDiff` at two instances would unfold to one term, and
  ///   the checker would take the two for equal;
  /// - elsewhere, where another binder in scope may provide `\` at `α`
  ///   (`Function.Injective.generalizedCoheytingAlgebra`'s `[Bot α]` beside
  ///   its `[SDiff α]`, whose hierarchy is not known here; refused before),
  ///   and `i` is a binder itself. A family's member (`x j`) there is still
  ///   refused.
  ///
  /// Never with [stateLocalInstances] off. For [_app]'s `SDiff.sdiff`.
  IrTerm? _sdiffAtInstance(List<LeanExpr> args, _Scope s) {
    if (!stateLocalInstances ||
        args.length < 2 ||
        _isSetOrFunctionType(args[0]) ||
        _leanSpine(args[1]).$1 is! LeanBVar) {
      return null;
    }
    const lean = 'SDiff.sdiff';
    if (!_convertingDefinitionBody && !_convertingUnfolding) {
      if (args[1] is! LeanBVar) return null;
      final missed = _operatorInstanceMissed(
        lean,
        args[1],
        _term(args[0], s),
        s,
        providers: _sdiffProviders,
      );
      if (missed == null) return null;
    }
    // Every argument by position, the instance among them: given, so the
    // printer writes it in braces.
    return mkApps(IrConst(_extern(lean)), [for (final a in args) _term(a, s)]);
  }

  /// Whether a set operator (`⊆`, `∪`, `∩`), given as its Lean arguments
  /// [args], is at a type that is known not to be one the checker reads it at:
  /// a constant's, and none of [_setOperatorTypes] (since 0.151.0). A
  /// variable's type may have a `Membership` in scope, which gives it one. For
  /// [_app].
  static bool _isOtherThanCollection(List<LeanExpr> args) {
    if (args.isEmpty) return false;
    final (head, _) = _leanSpine(args[0]);
    return head is LeanConst && !_setOperatorTypes.contains(head.name);
  }

  /// The types the elaborator reads `⊆`, `∪` and `∩` at, by Lean name: its
  /// `_collection`'s and `_globalSetOperatorCollections`. For
  /// [_isOtherThanCollection].
  static const _setOperatorTypes = {
    'Set',
    'Finset',
    'SetRel',
    'FirstOrder.Language.Theory',
    'List',
    'Multiset',
  };

  /// Whether the Lean type [type] is `Set α`, `Finset α` (the prelude's
  /// finite set, whose `\` the checker reads as a collection's too) or a
  /// function type (a Π), where ProofLang's `\` reads Lean's `SDiff.sdiff`
  /// (since 0.119.0). For [_app]'s `SDiff.sdiff`.
  static bool _isSetOrFunctionType(LeanExpr type) {
    if (type is LeanPi) return true;
    final (head, typeArgs) = _leanSpine(type);
    return head is LeanConst &&
        (head.name == 'Set' || head.name == 'Finset') &&
        typeArgs.length == 1;
  }

  /// Imported definitions' parameters, for [_instancePositions].
  final Map<ConstRef, List<IrContextEntry>> _definitionParams = {};

  /// For each leading parameter of [ref], whether it is an instance
  /// parameter.
  List<bool> _instancePositions(ConstRef ref) {
    if (knownConstants.containsValue(ref)) {
      return knownInstancePositions?.call(ref) ?? const [];
    }
    if (ref.isStd) {
      final positions = <bool>[];
      var t = Prelude.byRef(ref)?.type;
      while (t is IrPi) {
        positions.add(t.binder.info == BinderInfo.instance);
        t = t.body;
      }
      return positions;
    }
    final params =
        _definitionParams[ref] ??
        _externs.where((e) => e.ref == ref).firstOrNull?.params ??
        const <IrContextEntry>[];
    return [for (final p in params) p.kind == ContextKind.instance];
  }

  // ===================================================================
  // Propositions
  // ===================================================================

  /// Whether [t] is a proposition (its type is `Prop`), as the elaborator
  /// classifies context entries — the two must agree for the hashes of
  /// imported and re-elaborated declarations to match.
  bool _isProp(IrTerm t, _Scope s) {
    switch (t) {
      case IrBinary(:final op):
        return op.opClass == IrOpClass.logic ||
            op.opClass == IrOpClass.relation;
      case IrUnary(op: IrUnaryOp.not) || IrQuant() || IrBoolProp():
        return true;
      case IrBVar(:final index):
        final type = s.typeOf(index);
        return type is IrSort && type.isProp;
      default:
        final (head, args) = appSpine(t);
        IrTerm? type;
        if (head is IrConst) {
          // A std predicate (`Coprime(x, n)`) is a proposition too, and so
          // is a known (project) one.
          type = head.ref.isStd
              ? Prelude.byRef(head.ref)?.type
              : knownType?.call(head.ref) ?? _externType(head.ref);
          // At the levels it states (since 0.159.0): `x ≈ y` is of `Sort v`,
          // and a proposition where `v` is 0.
          final declared = _externByRef[head.ref]?.levelParams;
          if (type != null && declared != null && declared.isNotEmpty) {
            type = typeAtStatedLevels(type, declared, head);
          }
        }
        if (head is IrBVar) type = s.typeOf(head.index);
        for (var i = 0; i < args.length && type is IrPi; i++) {
          type = type.body;
        }
        return type is IrSort && type.isProp;
    }
  }

  /// Whether a parameter of type [t] (under [s]) is a hypothesis, as the
  /// elaborator classifies it from the type's sort (since 0.150.0): a
  /// proposition ([_isProp]), one only a definition's value shows (`P
  /// X.hom`, `P : MorphismProperty C` being `∀ ⦃X Y⦄, (X ⟶ Y) → Prop`), or
  /// a function into either (`(X : C) → P (F.obj X).hom`). Read as a
  /// variable, the extern's hash was another than its printed form's, and
  /// `MorphismProperty.Comma.mk` and `FullSubcategory.mk` were refused, with
  /// all that is built on them. For the parameters of theorems, definitions
  /// and externs: in a statement such a function keeps its Π ([_isPropValued]),
  /// whose hash is the same on both sides.
  bool _isHypothesis(IrTerm t, _Scope s) {
    if (_isProp(t, s)) return true;
    if (t is IrPi) {
      return _isHypothesis(t.body, s.child(t.binder.name, t.binder.type));
    }
    final (head, args) = appSpine(t);
    var type = switch (head) {
      IrBVar(:final index) => s.typeOf(index),
      IrConst(:final ref) when !ref.isStd =>
        knownType?.call(ref) ?? _externType(ref),
      _ => null,
    };
    var applied = 0;
    while (type is IrPi && applied < args.length) {
      type = type.body;
      applied++;
    }
    if (type == null) return false;
    final (family, _) = appSpine(type);
    if (family is! IrConst) return false;
    final lean = _leanNameOfExtern(family.ref);
    return lean != null && _unfoldsToProp(lean, args.length - applied);
  }

  /// Whether the Lean definition [lean], a type once applied to its own
  /// arguments, is by its value a family of propositions over [arity] more
  /// arguments: `MorphismProperty C`, over three. For [_isHypothesis].
  bool _unfoldsToProp(String lean, int arity) {
    var name = lean;
    var left = arity;
    // A definition's head is one Lean had before it, so this ends.
    while (true) {
      final c = export.constants[name];
      var body = c == null || c.irreducible ? null : c.value;
      while (body is LeanLam) {
        body = body.body;
      }
      while (body is LeanPi && left > 0) {
        body = body.body;
        left--;
      }
      if (body is LeanSort) return left == 0 && body.level.concrete == 0;
      if (body == null || body is LeanPi) return false;
      final (head, _) = _leanSpine(body);
      if (head is! LeanConst) return false;
      name = head.name;
    }
  }

  /// Whether [t] (under [s]) is a proposition — for deciding whether a Lean
  /// `∀` is a quantified proposition or a dependent function type.
  bool _isPropValued(IrTerm t, _Scope s) => _isProp(t, s);
}

/// An instance binder's class and the type it is at (since 0.117.0), from
/// [LeanToIr._instanceSite]: the [binder]'s index in its scope, its class
/// [cls] with [arity] arguments, and the [type] it is at (the class's first
/// argument), null for an instance family, known then by its [head] alone
/// or, with [anyType], not at all. For [LeanToIr._competingInnerInstance].
typedef _InstanceSite = ({
  int binder,
  ConstRef cls,
  int arity,
  IrTerm? type,
  IrTerm? head,
  bool anyType,
});

/// Binder names and types in scope (innermost last): display names made
/// unique so the printed ProofLang never shadows, and types for deciding
/// which terms are propositions.
final class _Scope {
  final List<String> _names;
  final List<IrTerm> _types;

  /// Which binders are Lean instance binders (`[inst : LE α]`), by
  /// position (since 0.57.0): what an operator's instance argument may be
  /// ([LeanToIr._builtFromArguments]).
  final List<bool> _instances;

  /// What [typeOf] gave, by index (since 0.152.0): the checks of one
  /// application's instance arguments ask for the type of every binder, once
  /// for each argument, and shifting a long type builds it again. Emptied by
  /// [push], after which an index means another binder.
  final Map<int, IrTerm> _typesCache = {};

  _Scope([List<String>? names, List<IrTerm>? types, List<bool>? instances])
    : _names = names ?? [],
      _types = types ?? [],
      _instances =
          instances ?? List.filled((names ?? []).length, false, growable: true);

  /// Whether bound variable [index] is an instance binder.
  bool isInstance(int index) => _instances[_instances.length - 1 - index];

  /// The number of binders in scope.
  int get length => _names.length;

  String get innermost => _names.last;

  String nameOf(int index) => _names[_names.length - 1 - index];

  /// The type of bound variable [index], valid in the current scope (shifted
  /// so its own loose indices still point at the right binders).
  IrTerm typeOf(int index) => _typesCache[index] ??= shiftLooseBVars(
    _types[_types.length - 1 - index],
    index + 1,
  );

  /// The type of bound variable [index] as it was where the variable was
  /// bound: its loose indices do not count from here. Cheaper than [typeOf],
  /// for what they do not change, as which constant is its head
  /// ([LeanToIr._isInstanceLike]).
  IrTerm unshiftedTypeOf(int index) => _types[_types.length - 1 - index];

  String _fresh(String lean) {
    var n = LeanToIr._binderName(lean);
    while (_names.contains(n)) {
      n = "$n'";
    }
    return n;
  }

  /// Adds a binder to this scope (for telescopes) and returns its name.
  String push(String lean, IrTerm type, {bool instance = false}) {
    final n = _fresh(lean);
    _names.add(n);
    _types.add(type);
    _instances.add(instance);
    _typesCache.clear();
    return n;
  }

  /// A copy of this scope with one more binder.
  _Scope child(String lean, IrTerm type, {bool instance = false}) {
    final c = _Scope([..._names], [..._types], [..._instances]);
    c.push(lean, type, instance: instance);
    return c;
  }
}
