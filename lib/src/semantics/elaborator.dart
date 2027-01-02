// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';

import '../ast/ast.dart';
import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_json.dart';
import '../ir/ir_match.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_printer.dart';
import '../ir/ir_term.dart';
import '../ir/recorded_answers.dart';
import '../source/source_file.dart';
import '../std/number_casts.dart';
import '../std/prelude.dart';
import '../syntax/parser.dart';
import '../types/unifier.dart';
import 'environment.dart';
import 'project.dart';

/// Result of elaborating a module graph.
final class ElaborationResult {
  final List<IrModule> modules;
  final List<Diagnostic> diagnostics;
  final Environment environment;

  /// Modules not elaborated because they (or a module they import) failed
  /// to parse. Their errors are already among the parse diagnostics.
  final List<String> skipped;

  ElaborationResult({
    required List<IrModule> modules,
    required List<Diagnostic> diagnostics,
    required this.environment,
    required List<String> skipped,
  }) : modules = List.unmodifiable(modules),
       diagnostics = List.unmodifiable(diagnostics),
       skipped = List.unmodifiable(skipped);

  bool get hasErrors => diagnostics.any((d) => d.isError);
}

/// What a module's declarations elaborated to the last times it was checked, to
/// elaborate again only those that would come out otherwise (since 0.156.0).
///
/// An import is checked up to dozens of times until it is settled, each time
/// with a few declarations printed otherwise. One whose text is the same, and
/// that got the same answer to everything it asked of the rest
/// ([Environment.stillAnswers]), elaborates to the same, or fails the same way.
final class ElaborationMemory {
  /// Each declaration's latest elaborations, the latest first, by name: at most
  /// [_kept], since one printed another way for a trial is often printed as
  /// before in the next round.
  final Map<String, List<_ElaboratedDeclaration>> _elaborationsCache = {};

  static const _kept = 2;

  /// What the declaration [name], printed as [text], elaborates to in [env],
  /// or null where it is not known.
  _ElaboratedDeclaration? _find(String name, String text, Environment env) {
    final latest = _elaborationsCache[name];
    if (latest == null) return null;
    for (final e in latest) {
      if (e.text != text || !env.stillAnswers(e.answers)) continue;
      if (!identical(e, latest.first)) {
        latest
          ..remove(e)
          ..insert(0, e);
      }
      return e;
    }
    return null;
  }

  void _keep(String name, _ElaboratedDeclaration elaborated) {
    final latest = _elaborationsCache[name] ??= [];
    latest.insert(0, elaborated);
    if (latest.length > _kept) latest.removeLast();
  }
}

/// A declaration printed as [text], elaborated: [info] and its semantic [hash],
/// or null for both where that failed, given [answers] to what it asked. For
/// [ElaborationMemory].
final class _ElaboratedDeclaration {
  final String text;
  final ConstInfo? info;
  final String? hash;
  final List<RecordedAnswer> answers;

  _ElaboratedDeclaration(this.text, this.info, this.hash, this.answers);
}

/// Elaborates again the module [name], an import, from its declarations'
/// [texts], in order (since 0.156.0): only those not in [memory], which it
/// adds. Its declarations and their hashes come out as [elaborate] has them for
/// the module's text, but for the theorems' proofs, which are left out, and
/// everything said of where they are; no diagnostics are kept.
///
/// No module at all when a text does not parse, as [elaborate] leaves out a
/// module that does not.
ElaborationResult elaborateAgain(
  String name,
  Map<String, String> texts,
  ElaborationMemory memory,
) {
  final env = Environment()..recorder = AnswerRecorder();
  final module = _ModuleElaborator(
    env,
    DiagnosticSink(),
    LoadedModule(
      name: name,
      path: name,
      parsed: parseString('module $name\n', uri: name),
      imports: const [],
    ),
  )._runAgain(texts, memory);
  return ElaborationResult(
    modules: [?module],
    diagnostics: const [],
    environment: env,
    skipped: [if (module == null) name],
  );
}

/// Elaborates every module of [graph] in dependency order.
///
/// For [elaborateAgain] to follow, [memory] is given what the one module, an
/// import whose declarations are printed as [declarationTexts], elaborates to.
ElaborationResult elaborate(
  ModuleGraph graph, {
  ElaborationMemory? memory,
  Map<String, String> declarationTexts = const {},
}) {
  final env = Environment();
  final sink = DiagnosticSink();
  final modules = <IrModule>[];
  final skipped = <String>[];
  final failed = <String>{};
  for (final m in graph.modules) {
    // A later stage never runs on input an earlier stage rejected: a module
    // with parse errors (or importing one) is not elaborated, so its
    // half-recovered AST cannot cause confusing semantic errors.
    if (m.parsed.hasErrors || m.imports.any(failed.contains)) {
      failed.add(m.name);
      skipped.add(m.name);
      continue;
    }
    final elaborator = _ModuleElaborator(env, sink, m);
    if (memory != null && _isRemembered(m, declarationTexts)) {
      env.recorder = AnswerRecorder();
      elaborator
        .._memory = memory
        .._declarationTexts = declarationTexts;
    }
    modules.add(elaborator.run());
  }
  return ElaborationResult(
    modules: modules,
    diagnostics: sink.toList(),
    environment: env,
    skipped: skipped,
  );
}

/// Whether [module]'s declarations are each one of [texts], and only such as an
/// import has: what others ask of the module ([Environment.recorder]), or do to
/// it (a class's fields, a group of mutual definitions), is not written down.
/// For [elaborate].
bool _isRemembered(LoadedModule module, Map<String, String> texts) {
  final names = <String>{};
  for (final d in module.parsed.module.declarations) {
    if (d is ProofDecl) continue;
    if (!_isImported(d) || !names.add(d.name.name)) return false;
  }
  return module.imports.isEmpty &&
      names.length == texts.length &&
      names.every(texts.containsKey);
}

/// Whether an import may have the declaration [d]. For [_isRemembered] and
/// [_ModuleElaborator._runAgain].
bool _isImported(Declaration d) => switch (d) {
  ExternDecl() => true,
  DefinitionDecl(:final mutual) || TheoremDecl(:final mutual) => !mutual,
  _ => false,
};

/// The module a search pattern is elaborated in ([elaboratePattern]): not
/// a ProofLang module name (it has a `#`), so no project module is it.
const patternModuleName = 'find#pattern';

/// Elaborates [pattern] (since 0.58.0), a ProofLang proposition or term
/// in which each `_` is a hole (`_ ∣ _ * _`, `_ × _`), for `prooflang
/// find`: in the scope of the modules [imports], already elaborated into
/// [env] (which gains the pattern's declaration, in [patternModuleName]).
/// The result is the pattern, each hole (and anything only a hole
/// determines, such as an operator's carrier) an [IrHole]; null, with
/// [diagnostics] saying why, when it does not elaborate.
({IrTerm? statement, List<Diagnostic> diagnostics}) elaboratePattern(
  Environment env,
  List<String> imports,
  String pattern,
) {
  // On one line: a pattern spanning lines would break the layout.
  final line = pattern.replaceAll('\n', ' ');
  // A proposition, as a theorem's statement.
  final asProposition = _elaboratePatternDecl(
    env,
    imports,
    'theorem pattern: $line\n',
  );
  final theorem = asProposition.decl;
  if (theorem is IrTheorem) {
    return (statement: theorem.statement, diagnostics: asProposition.errors);
  }
  // Not a proposition (`_ × _`, `f(_)`): a term, as a definition's value.
  if (!asProposition.errors.any(
    (d) => d.code == TypeCodes.expectedProposition,
  )) {
    return (statement: null, diagnostics: asProposition.errors);
  }
  final asTerm = _elaboratePatternDecl(
    env,
    imports,
    'definition pattern_term: $line\n',
  );
  final definition = asTerm.decl;
  if (definition is IrDefinition) {
    return (statement: definition.value, diagnostics: asTerm.errors);
  }
  return (statement: null, diagnostics: asTerm.errors);
}

/// [text], one declaration, elaborated as [elaboratePattern]'s pattern:
/// the declaration, or null with the errors why. The deferral of a hole
/// to Lean is no error here: it is the point. For [elaboratePattern].
({IrDecl? decl, List<Diagnostic> errors}) _elaboratePatternDecl(
  Environment env,
  List<String> imports,
  String text,
) {
  final parsed = parseString(text, uri: '<pattern>');
  if (parsed.hasErrors) return (decl: null, errors: parsed.diagnostics);
  final sink = DiagnosticSink();
  final module = _ModuleElaborator(
    env,
    sink,
    LoadedModule(
      name: patternModuleName,
      path: '<pattern>',
      parsed: parsed,
      imports: imports,
    ),
    patternHoles: true,
  ).run();
  final errors = [
    for (final d in sink.toList())
      if (d.code != TypeCodes.deferredToLean && d.isError) d,
  ];
  if (errors.isNotEmpty) return (decl: null, errors: errors);
  return (decl: module.decls.firstOrNull, errors: errors);
}

/// Unwinds the current declaration after its diagnostic was reported.
final class _ElabError implements Exception {
  const _ElabError();
}

typedef _Typed = ({IrTerm term, IrTerm type});

/// A variable of the local context while elaborating under binders.
final class _Local {
  final IrFVar fvar;
  final IrTerm type;
  final ContextKind kind;
  final SourceSpan? span;

  /// The set a membership binder ranges over (`x ∈ S`), if any; only used
  /// by quantifiers and set builders, which keep it as the IR `bound`.
  final IrTerm? bound;

  /// For a relation binder in a quantifier (`∀ ε > 0`), the condition on
  /// this variable (`ε > 0`), which the quantifier folds into its body.
  /// Set once, right after the local is pushed.
  IrTerm? condition;

  /// Whether [bound] is a `Finset` (not a `Set`): a set builder over it
  /// elaborates to `Finset.filter` and the big operators require it.
  bool boundIsFinite = false;

  /// Whether [bound] is a `Set` or a `Finset`, not another collection `∈`
  /// reads (an `Option`, a `List`, a `Multiset`; since 0.127.0): a set
  /// image is Lean's `Set.image`, which takes no such collection.
  bool boundIsSet = false;

  /// A declaration parameter written `{α: Type}`, or an auto-bound type
  /// variable: its telescope binder is implicit, so callers never pass it.
  /// Since 0.77.0 also a `∀ {x: α}:` binder.
  bool implicit = false;

  /// A `∀ ⦃x: α⦄:` binder (since 0.77.0), with [implicit]: its IR binder is
  /// strict implicit.
  bool strict = false;

  /// An `induction` variable inside its cases (since 0.31.0): it stays in
  /// the context, so entries keep their positions, but no name resolves to
  /// it, as Lean's `induction n with` removes `n` from both cases.
  bool consumed = false;

  _Local(this.fvar, this.type, this.kind, {this.span, this.bound});

  String get name => fvar.name;
}

/// The strategies edition 1 knows (`doc/proof_engine.md` §3) and the
/// arguments each accepts.
///
/// Each argument maps to the form of its value, for hints.
const Map<String, Map<String, String>> _strategyArguments = {
  'automatic': {},
  'search': {'depth': '<natural>', 'timeout': '<duration>'},
  'induction': {'on': '<variable>'},
  'simplify': {'using': '[lemma, …]'},
  'rewrite': {'using': '[lemma, …]'},
};

/// Arguments a strategy cannot do without.
const Map<String, Set<String>> _requiredStrategyArguments = {
  'induction': {'on'},
  'rewrite': {'using'},
};

/// A module's own names and the constants they stand for, each lookup noted
/// ([Environment.noteNamed]). For [_ModuleElaborator].
final class _OwnNames {
  final Environment _env;
  final String _module;
  final Map<String, ConstRef> _refs = {};

  _OwnNames(this._env, this._module);

  ConstRef? operator [](String name) {
    final ref = _refs[name];
    _env.noteNamed(_module, name, ref);
    return ref;
  }

  void operator []=(String name, ConstRef ref) => _refs[name] = ref;

  bool containsKey(String name) => this[name] != null;
}

final class _ModuleElaborator {
  final Environment env;
  final DiagnosticSink sink;
  final LoadedModule module;

  /// This module's declarations elaborated so far (name → ref).
  late final _OwnNames _own = _OwnNames(env, module.name);

  /// Where [run] keeps what the declarations elaborate to, printed as
  /// [_declarationTexts], for [elaborateAgain]; null when nobody asks. Set by
  /// [elaborate].
  ElaborationMemory? _memory;
  Map<String, String> _declarationTexts = const {};

  /// Spans of this module's declarations, for duplicate reports.
  final Map<String, SourceSpan> _ownSpans = {};

  /// Every declaration name in the module, to explain a forward reference.
  late final Set<String> _allNames = {
    for (final d in module.parsed.module.declarations)
      if (d is! ProofDecl) d.name.name,
  };

  final List<IrDecl> _decls = [];
  final List<IrObligation> _obligations = [];

  // Per-declaration state, reset by [_begin].
  late MetaContext _meta;
  late Unifier _unifier;
  final List<_Local> _locals = [];

  /// Every local variable's type the declaration has bound, by id, kept
  /// after it leaves [_locals] (a `∀`'s variable, out of scope once its body
  /// is elaborated): what [_shallowType] reads, at [_finish], when the
  /// local is long gone. Reset by [_begin]; filled by [_push].
  final Map<int, IrTerm> _localTypesCache = {};
  ConstRef? _selfRef;
  IrTerm? _selfType;
  bool _usedSelf = false;

  /// Whether an extern's unfolding is being elaborated (since 0.88.0):
  /// a reference to itself outside a `match` unfolding is then refused
  /// with an extern's reason ([_resolveName]). Set by [_elabExtern] while
  /// it elaborates the unfolding, reset by [_begin].
  bool _elaboratingExtern = false;
  bool _deferredReported = false;
  String? _currentName;

  /// Span of the declaration being elaborated: the fallback position for
  /// diagnostics about generated parts that have no span of their own.
  late SourceSpan _declSpan;

  static int _nextFVarId = 0;

  /// Whether `_` is a hole (since 0.58.0): a metavariable of unknown type,
  /// left as an [IrHole] if nothing solves it; numerals are then not
  /// defaulted either ([_defaultLiterals]). Only for a search pattern
  /// ([elaboratePattern]); elsewhere `_` is a name like any other.
  final bool patternHoles;

  _ModuleElaborator(
    this.env,
    this.sink,
    this.module, {
    this.patternHoles = false,
  });

  String get _moduleName => module.name;

  late final SemanticHasher _hasher = SemanticHasher(
    env.identity,
    // A projection at its constructor hashes as its field (since 0.85.0).
    projectionOf: env.projection,
  );

  late final IrPrinter _printer = IrPrinter(implicitArity: env.implicitArity);

  /// The number of mutual definition and theorem groups the module has
  /// opened so far (since 0.53.0): the next group's number. For [run].
  int _mutualGroupCount = 0;

  /// The group of the mutual definition or theorem [run] is at (since
  /// 0.53.0), resolved from the source order: null outside a group. Stored
  /// as the declaration's `mutualGroup`.
  int? _mutualGroupResolved;

  /// The members of the latest `mutual definition` group (since 0.53.0),
  /// set by [_preRegisterMutualDefinitions] when the group begins (and
  /// kept until the next one): a call to one of them makes a member's body
  /// recursive ([_elabDefinition], which consults it for mutual
  /// definitions only).
  final Set<ConstRef> _mutualDefinitionsResolved = {};

  /// The members of the current `mutual definition` group elaborated so
  /// far (since 0.53.0), in source order: hashed together by
  /// [_hashMutualDefinitions] at the group's end, then cleared.
  final List<IrDefinition> _mutualDefinitionsElaborated = [];

  IrModule run() {
    final ast = module.parsed.module;
    final proofs = <ProofDecl>[];
    final decls = ast.declarations;
    for (var i = 0; i < decls.length; i++) {
      final d = decls[i];
      // A run of `mutual definition`s or `mutual theorem`s in the source is
      // one group (since 0.53.0); any other declaration, a `proof`
      // included, ends it.
      final mutualKind = switch (d) {
        DefinitionDecl(mutual: true) => DefinitionDecl,
        TheoremDecl(mutual: true) => TheoremDecl,
        _ => null,
      };
      if (mutualKind == null) {
        _mutualGroupResolved = null;
      } else if (i == 0 ||
          _mutualGroupResolved == null ||
          decls[i - 1].runtimeType != mutualKind) {
        _mutualGroupResolved = _mutualGroupCount++;
      }
      if (d is ProofDecl) {
        proofs.add(d);
        continue;
      }
      // The first of a run of `mutual inductive`s: register all their
      // types now, so their constructors can refer to each other.
      if (d is InductiveDecl &&
          d.mutual &&
          (i == 0 ||
              decls[i - 1] is! InductiveDecl ||
              !(decls[i - 1] as InductiveDecl).mutual)) {
        _preRegisterMutual(_mutualRun(decls, i));
      }
      // The first of a run of `mutual definition`s (since 0.53.0): their
      // types now, so their bodies can call each other.
      if (d is DefinitionDecl &&
          d.mutual &&
          (i == 0 ||
              decls[i - 1] is! DefinitionDecl ||
              !(decls[i - 1] as DefinitionDecl).mutual)) {
        _preRegisterMutualDefinitions(_mutualDefinitionRun(decls, i));
      }
      final name = d.name.name;
      final ref = ConstRef(_moduleName, name);
      if (_ownSpans.containsKey(name)) {
        sink.add(
          Diagnostic(
            SemanticCodes.duplicateDeclaration,
            d.name.span,
            "'$name' is already declared in this module",
            related: [
              RelatedInformation(_ownSpans[name]!, 'first declared here'),
            ],
          ),
        );
        continue;
      }
      _ownSpans[name] = d.name.span;
      if (_memory case final memory?) {
        _elaborateRemembering(d, ref, _declarationTexts[name]!, memory);
      } else {
        _elaborate(d, ref);
      }
      // The last of a run of `mutual definition`s: the group hashed as one.
      if (d is DefinitionDecl &&
          d.mutual &&
          (i + 1 == decls.length ||
              decls[i + 1] is! DefinitionDecl ||
              !(decls[i + 1] as DefinitionDecl).mutual)) {
        _hashMutualDefinitions();
      }
    }
    _attachProofs(proofs);
    return IrModule(
      name: _moduleName,
      imports: module.imports,
      decls: _decls,
      obligations: _obligations,
      hashes: {for (final d in _decls) d.ref: ?env.hashes[d.ref]},
      leanImports: [
        for (final i in ast.imports)
          if (i.isLean) i.name.dotted,
      ],
    );
  }

  /// Elaborates [d] and registers it as [ref], or, where it is wrong, says so
  /// and leaves [ref] as failed. For [run] and [_elaborateRemembering].
  void _elaborate(Declaration d, ConstRef ref) {
    try {
      _begin(d.name.name);
      _declSpan = d.span;
      final decl = _elabDecl(d, ref);
      // A used constant's universe variable, flexible at its use, must
      // not reach what is stored (the hash, the generated Lean): it can
      // only come through a term built from that constant's type (`have
      // h := Setoid`), whose level ProofLang cannot name here.
      if (_storesFlexibleLevel(decl)) {
        _fail(
          TypeCodes.typeMismatch,
          d.name.span,
          'a universe level here comes from a used constant\'s own '
          'universe variable, which ProofLang cannot determine',
          hints: ['state the type with its universe, e.g. `Type(u)`'],
        );
      }
      // An implicit argument outside a binder may be solved by what is
      // under it (the family of `(m: M) ↦ TotalSpaceMk'(b(m), ψ(m))`, whose
      // instances are found at `b(m)`): its value then names a variable that
      // does not exist there (since 0.153.0; before, hashing it threw).
      if (_statedTerms(decl).any(containsFVar)) {
        _fail(
          TypeCodes.typeMismatch,
          d.name.span,
          'an implicit argument here would be a value that mentions a '
          'variable bound further in, which does not exist there',
          hints: ['give the implicit argument by name, `f{x := …}(…)`'],
        );
      }
      _register(decl);
      if (decl is IrDefinition && decl.mutual) {
        _mutualDefinitionsElaborated.add(decl);
      }
      if (decl is IrStructure && decl.isClass) _registerClassFields(decl);
      if (decl is IrInductive) _registerConstructors(decl);
    } on _ElabError {
      _registerFailed(ref);
    }
  }

  /// Leaves [ref] as declared but failed. For [_elaborate] and [_runAgain].
  void _registerFailed(ConstRef ref) {
    env.poison(ref);
    _own[ref.name] = ref;
  }

  /// [_elaborate], keeping in [memory] what came of [d], printed as [text], and
  /// what it asked on the way. For [run] and [_runAgain].
  void _elaborateRemembering(
    Declaration d,
    ConstRef ref,
    String text,
    ElaborationMemory memory,
  ) {
    final recorder = env.recorder!..begin();
    _elaborate(d, ref);
    final answers = recorder.end();
    final failed = env.isPoisoned(ref);
    memory._keep(
      ref.name,
      _ElaboratedDeclaration(
        text,
        failed ? null : env[ref],
        failed ? null : env.hashes[ref],
        answers,
      ),
    );
  }

  /// [run], for [elaborateAgain]: the declarations of [texts], those in
  /// [memory] registered as they came out before. Null when one does not parse.
  IrModule? _runAgain(Map<String, String> texts, ElaborationMemory memory) {
    for (final MapEntry(key: name, value: text) in texts.entries) {
      final ref = ConstRef(_moduleName, name);
      if (memory._find(name, text, env) case final again?) {
        if (again.info case final info?) {
          _registerAs(info, again.hash!);
        } else {
          _registerFailed(ref);
        }
        continue;
      }
      final parsed = parseString(text, uri: name);
      // A theorem's proof follows it.
      final d = parsed.module.declarations.firstOrNull;
      if (parsed.hasErrors || d == null) return null;
      if (!_isImported(d) || d.name.name != name) {
        throw ArgumentError.value(text, name, "not an import's declaration");
      }
      _elaborateRemembering(d, ref, text, memory);
    }
    return IrModule(
      name: _moduleName,
      imports: const [],
      decls: _decls,
      obligations: const [],
      hashes: {for (final d in _decls) d.ref: ?env.hashes[d.ref]},
    );
  }

  /// The type of the local variable with id [id] in the current local
  /// context, or null (it has left the context). For the [Unifier]
  /// [_begin] makes: a pattern's λ binder over a local takes its type.
  IrTerm? _localType(int id) =>
      _locals.where((l) => l.fvar.id == id).lastOrNull?.type;

  void _begin(String name) {
    _meta = MetaContext();
    // Transparent externs unfold where structural unification fails (and
    // since 0.78.0 non-recursive definitions, not in instance search), and
    // a pattern over locals types its λ binders by the locals' types.
    _unifier = Unifier(
      _meta,
      unfoldingOf: env.unfolding,
      definitionUnfoldingOf: env.definitionUnfolding,
      localType: _localType,
      // A projection at its constructor reduces (since 0.85.0).
      projectionOf: env.projection,
      // Lean's definitions the unifier stands for (since 0.87.0).
      leanNameOf: env.leanName,
      siblingNamed: env.siblingNamed,
      // A `Set`'s `∪`, `∩`, `\` told by its operand's type (since 0.91.0).
      typeOfTerm: _shallowType,
      // An unfolding at the levels its use states (since 0.142.0).
      levelParamsOf: _levelParamsOf,
      // An operator's form meets the operator only at the instance search
      // finds (since 0.102.0).
      competingInstance: _competingInstance,
      // `≤`, `max` and `min` at a set are its `⊆`, `∪` and `∩` only while no
      // local instance provides them (since 0.132.0).
      setOperatorCompetes: _setOperatorCompetes,
      // `a ∈ ↑s` is `a ∈ s` only while both are at the one `SetLike` (since
      // 0.135.0).
      membershipCompetes: _membershipCompetes,
      // `F ⟶ G` is a `NatTrans` only in Mathlib's own category (since
      // 0.144.0).
      categoryCompetes: _categoryCompetes,
      searchAgrees: _searchAgrees,
      // Two ways up one instance's parents give one instance (since 0.162.0).
      isLocalInstance: (local) => switch (_localType(local.id)) {
        final type? => _isClassApp(type),
        null => false,
      },
    );
    _locals.clear();
    _localTypesCache.clear();
    _selfRef = null;
    _selfType = null;
    _usedSelf = false;
    _postponedInstances.clear();
    _pendingOrderChecks.clear();
    _elaboratingExtern = false;
    _deferredReported = false;
    _currentName = name;
  }

  /// Whether [decl]'s IR (everything about it that is stored: its JSON)
  /// mentions a level renamed by `flexibleLevels`, whose `?` names start
  /// with `flexibleLevelPrefix`. For the check before [_register].
  ///
  /// Where [_statedTerms] are all that is stored but a proof, they are looked
  /// at directly (since 0.153.0): writing the JSON of long statements took an
  /// eighth of an import's time.
  static bool _storesFlexibleLevel(IrDecl decl) {
    final stated = _statedTerms(decl);
    if (stated.any(hasFlexibleLevel)) return true;
    final rest = switch (decl) {
      IrTheorem(:final proof) => IrJson.proof(proof),
      _ when stated.isNotEmpty => null,
      _ => IrJson.decl(decl, null),
    };
    return rest != null &&
        jsonEncode(rest).contains('"param":"$flexibleLevelPrefix');
  }

  /// The terms an extern, a definition, a theorem or an axiom states: its
  /// parameters' types, its type or statement, and its value. Empty for any
  /// other declaration. For the checks before [_register].
  static List<IrTerm> _statedTerms(IrDecl decl) {
    List<IrTerm> under(List<IrContextEntry> params, IrTerm type) => [
      for (final p in params) p.binder.type,
      type,
    ];
    return switch (decl) {
      IrExtern(:final params, :final type, :final value) => [
        ...under(params, type),
        ?value,
      ],
      IrDefinition(:final params, :final type, :final value) => [
        ...under(params, type),
        value,
      ],
      IrTheorem(:final context, :final statement) ||
      IrAxiom(:final context, :final statement) => under(context, statement),
      _ => const [],
    };
  }

  void _register(IrDecl decl) {
    final (kind, type) = switch (decl) {
      IrDefinition(:final params, :final type) => (
        ConstKind.definition,
        closePi(params, type),
      ),
      IrTheorem(:final context, :final statement) => (
        ConstKind.theorem,
        closePi(context, statement),
      ),
      IrAxiom(:final context, :final statement) => (
        ConstKind.axiom,
        closePi(context, statement),
      ),
      IrLaw(:final params) => (ConstKind.law, closePi(params, IrSort.prop)),
      IrExtern(:final params, :final type) => (
        ConstKind.extern,
        closePi(params, type),
      ),
      IrStructure(:final params, :final sort) => (
        ConstKind.structure,
        closePi(params, sort),
      ),
      IrInductive(:final params, :final type) => (
        ConstKind.inductive,
        closePi(params, type),
      ),
      IrCoercion(:final source, :final target) => (
        ConstKind.coercion,
        IrPi(IrBinder('_', source), target),
      ),
      IrInstance(:final target) => (ConstKind.instance, target),
    };
    final info = ConstInfo(
      ref: decl.ref,
      kind: kind,
      type: type,
      decl: decl,
      span: decl.span,
    );
    // Before it is hashed, which may look the declaration itself up.
    env.add(info);
    _registerAs(
      info,
      _stdIdentityOfExtern(decl, type) ?? _hasher.hashDecl(decl),
    );
  }

  /// Registers the declaration of [info], whose semantic hash is [hash]. For
  /// [_register], and [_runAgain] where it was elaborated before.
  void _registerAs(ConstInfo info, String hash) {
    env.add(info);
    env.hashes[info.ref] = hash;
    _own[info.ref.name] = info.ref;
    _decls.add(info.decl!);
  }

  /// An extern naming the same Lean constant as a std entry, with the same
  /// type, *is* that std constant: it gets the std identity, so
  /// `extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime` and the prelude's `Prime`
  /// give equal hashes to equal statements (as two externs naming one Lean
  /// constant already do).
  ///
  /// Not the operators' forms at an explicit instance
  /// ([Prelude.instanceForms], since 0.75.0): `extern MaxMax(…) = Max.max`
  /// stays an extern, as the importer hashes it (it maps only `max{i}(a,
  /// b)` to the form; `Pi.sup_apply`'s over-applied `Max.max` is an
  /// extern).
  static String? _stdIdentityOfExtern(IrDecl decl, IrTerm type) =>
      decl is IrExtern ? Prelude.identityOfExtern(decl.leanName, type) : null;

  // =====================================================================
  // Diagnostics helpers
  // =====================================================================

  Never _fail(
    DiagnosticCode code,
    SourceSpan span,
    String message, {
    List<String> hints = const [],
  }) {
    sink.report(code, span, message, hints: hints);
    throw const _ElabError();
  }

  String _pp(IrTerm t) => _printer.term(_meta.instantiate(t));

  // =====================================================================
  // Declarations
  // =====================================================================

  IrDecl _elabDecl(Declaration d, ConstRef ref) => switch (d) {
    DefinitionDecl() => _elabDefinition(d, ref),
    TheoremDecl() => _elabTheorem(d, ref),
    AxiomDecl() => _elabAxiom(d, ref),
    LawDecl() => _elabLaw(d, ref),
    ExternDecl() => _elabExtern(d, ref),
    StructureDecl() => _elabStructure(d, ref),
    InductiveDecl() => _elabInductive(d, ref),
    CoercionDecl() => _elabCoercion(d, ref),
    InstanceDecl() => _elabInstance(d, ref),
    ProofDecl() => throw StateError('proofs are attached separately'),
  };

  /// An extern is typed here like any declaration, so its uses are checked;
  /// that the Lean constant really has this type is checked by Lean
  /// (`lean_codegen.dart` emits the check).
  ///
  /// Its unfolding (`unfolds to body`, since 0.65.0) is elaborated at the
  /// declared type, as a definition's body is. It may mention the extern
  /// itself only as a `match` (since 0.88.0: `unfolds to match n: 0 ↦ a;
  /// k + 1 ↦ NatIterate(op, k, op(a))`, a structurally recursive Lean
  /// definition's equations), which the unifier unfolds only where the
  /// match reduces; anywhere else the name is refused, as a definition
  /// without a declared type's is, and in the matched values too (`match
  /// F(n):` would unfold to itself before any arm). An arm that does not
  /// shrink its argument (`k + 1 ↦ F(k + 1)`) is no error: Lean's check
  /// holds for it, and the unifier's unfolding budget bounds it.
  IrExtern _elabExtern(ExternDecl d, ConstRef ref) {
    final levelParams = _externLevelParams(d);
    final params = _pushParams(d.params, signature: [d.type]);
    final type = _elabType(d.type).term;
    // A use that states levels is typed at them alone: a parameter left out
    // would stay the extern's own there.
    final undeclared = _unifier.ownLevels.difference(levelParams.toSet());
    if (levelParams.isNotEmpty && undeclared.isNotEmpty) {
      _fail(
        SemanticCodes.invalidLevels,
        d.name.span,
        "'${d.name.name}' declares its universe parameters without "
        '${undeclared.join(', ')}, which its type mentions',
        hints: ["declare every one, in the Lean constant's order"],
      );
    }
    if (d.unfolding is MatchExpr) {
      _selfRef = ref;
      _selfType = closePi(
        _telescope(params),
        _abstractAll(type, [for (final l in params) l.fvar.id]),
      );
    }
    // Only the unfolding's self-references get an extern's reason: one in
    // the signature is refused as before (no `match` would help there).
    _elaboratingExtern = true;
    final unfolding = d.unfolding == null
        ? null
        : _elab(d.unfolding!, expected: type).term;
    _elaboratingExtern = false;
    _selfRef = null;
    if (unfolding is IrMatch &&
        unfolding.scrutinees.any((s) => referencedConstants(s).contains(ref))) {
      _fail(
        TypeCodes.recursionNeedsType,
        d.unfolding!.span,
        "'${d.name.name}' refers to itself in a matched value: only its "
        "match's arms may, so that unfolding it decides an arm first",
      );
    }
    _defaultLiterals();
    _checkOrderRelations();
    final ids = [for (final l in params) l.fvar.id];
    return IrExtern(
      ref,
      params: _finishTelescope(params),
      type: _finish(_abstractAll(type, ids), d.span),
      leanName: d.leanName.dotted,
      leanModule: d.leanModule?.dotted,
      isClass: d.isClass,
      value: unfolding == null
          ? null
          : _finish(_abstractAll(unfolding, ids), d.span),
      projection: _externProjection(d, [for (final l in params) l.type]),
      levelParams: levelParams,
      span: d.name.span,
    );
  }

  /// The universe parameters [d] declares (`extern Small.{w, v}(…)`, since
  /// 0.142.0), each once. For [_elabExtern].
  List<String> _externLevelParams(ExternDecl d) {
    final names = <String>[];
    for (final u in d.levelParams ?? const <Identifier>[]) {
      if (names.contains(u.name)) {
        _fail(
          SemanticCodes.invalidLevels,
          u.span,
          "the universe parameter '${u.name}' is declared twice",
        );
      }
      names.add(u.name);
    }
    return names;
  }

  /// The universe parameters [ref] declares, when it is an extern that
  /// does ([IrExtern.levelParams]).
  List<String> _levelParamsOf(ConstRef ref) =>
      env.extern(ref)?.levelParams ?? const [];

  /// The constant [e] names, at the levels it states (since 0.142.0).
  _ResolvedConst _resolveAtLevels(UniverseLevelsExpr e) {
    final target = e.target;
    final resolved = switch (target) {
      NameExpr(:final name) => _resolveName(name, target.span),
      FieldAccessExpr() => _resolveQualified(target),
      _ => null,
    };
    final parameters = resolved is _ResolvedConst
        ? _levelParamsOf(resolved.ref)
        : const <String>[];
    if (resolved is! _ResolvedConst || parameters.isEmpty) {
      _fail(
        SemanticCodes.invalidLevels,
        e.span,
        "'${target.span.text}' takes no universe level: only an extern that "
        'declares its universe parameters does',
        hints: ['declare them: `extern Cardinal.{u} → Type(u + 1) = Cardinal`'],
      );
    }
    if (parameters.length != e.levels.length) {
      _fail(
        SemanticCodes.invalidLevels,
        e.span,
        "'${target.span.text}' has ${parameters.length} universe "
        'parameter${parameters.length == 1 ? '' : 's'} '
        '(${parameters.join(', ')}), but ${e.levels.length} '
        '${e.levels.length == 1 ? 'level is' : 'levels are'} stated',
      );
    }
    final levels = [for (final l in e.levels) _level(l)];
    return _ResolvedConst(
      resolved.ref,
      substituteLevels(env[resolved.ref]!.type, parameters, levels),
      levels: levels,
    );
  }

  /// The projection an extern's `projects field N of Ctor` claims (since
  /// 0.85.0), or null without the clause. For [_elabExtern], whose
  /// parameters (of [paramTypes]) are the structure's, the structure value,
  /// then the field's own arguments, when it is a function (since 0.144.0).
  ///
  /// Only its shape is checked here: `Ctor` is an extern, the extern has a
  /// structure value to project, and the field is among the constructor's
  /// fields (its parameters after the structure's). That `Ctor` builds the
  /// structure and this is its field is Lean's to confirm
  /// (`lean_codegen.dart` emits the `rfl` check), as an unfolding's claim is.
  IrExternProjection? _externProjection(ExternDecl d, List<IrTerm> paramTypes) {
    final paramCount = paramTypes.length;
    final ctor = d.projectedConstructor;
    final field = d.projectedField;
    if (ctor == null || field == null) return null;
    // A constant, never one of the extern's own parameters, nor the
    // extern itself (which [_resolveName] would take for a recursive
    // reference): either is no constructor.
    if (_lookupLocal(ctor.name) != null || ctor.name == d.name.name) {
      _fail(
        SemanticCodes.invalidProjection,
        ctor.span,
        "'${ctor.name}' is ${ctor.name == d.name.name ? 'this extern' : 'a parameter'}: "
        "a projection's constructor must be another extern",
      );
    }
    final resolved = _resolveName(ctor.name, ctor.span);
    final ctorExtern = resolved is _ResolvedConst
        ? env.extern(resolved.ref)
        : null;
    if (resolved is! _ResolvedConst || ctorExtern == null) {
      _fail(
        SemanticCodes.invalidProjection,
        ctor.span,
        "'${ctor.name}' is no extern: a projection's constructor must be "
        'declared as one',
        hints: ['declare it with `extern ${ctor.name}(…) → … = Lean.name`'],
      );
    }
    if (paramCount == 0) {
      _fail(
        SemanticCodes.invalidProjection,
        d.name.span,
        "'${d.name.name}' has no parameter to project: its last parameter "
        'is the structure value',
      );
    }
    // The structure value is the last parameter, unless one before it is
    // what the constructor builds, `Functor(C, D)`, at as many parameters as
    // come before it: the others are then the field's arguments (since
    // 0.144.0).
    var structureParams = paramCount - 1;
    if (appSpine(ctorExtern.type) case (final IrConst built, final own)
        when own.length < structureParams) {
      final (head, _) = appSpine(
        _unifier.whnf(_meta.instantiate(paramTypes[own.length])),
      );
      if (head is IrConst && head.ref == built.ref) {
        structureParams = own.length;
      }
    }
    final fields = ctorExtern.params.length - structureParams;
    if (field < 1 || field > fields) {
      _fail(
        SemanticCodes.invalidProjection,
        ctor.span,
        "'${ctor.name}' has ${fields < 0 ? 0 : fields} field(s) after the "
        "structure's $structureParams parameter(s): no field $field",
        hints: ['fields count from 1'],
      );
    }
    return IrExternProjection(
      resolved.ref,
      field - 1,
      arguments: paramCount - 1 - structureParams,
    );
  }

  IrDefinition _elabDefinition(DefinitionDecl d, ConstRef ref) {
    // Not the body: a variable used there must be bound by the signature.
    final params = _pushParams(d.params, signature: [d.resultType]);
    IrTerm? resultType;
    if (d.resultType != null) {
      resultType = _elabType(d.resultType!).term;
      // The definition may refer to itself only through its declared type.
      _selfRef = ref;
      // The parameters are abstracted out of the result type too, so a
      // self-call `f(n - 1)` instantiates it (`Fin(n - 1 + 1)`), instead of
      // keeping the outer `n`.
      _selfType = closePi(
        _telescope(params),
        _abstractAll(resultType, [for (final l in params) l.fvar.id]),
      );
    }
    final body = _elab(d.body, expected: resultType);
    final type = resultType ?? body.type;
    // The measure is any term over the parameters; Lean checks it is
    // well-founded and decreases.
    final measure = d.terminationBy == null ? null : _elab(d.terminationBy!);
    _defaultLiterals();
    _checkOrderRelations();
    final ids = [for (final l in params) l.fvar.id];
    final value = _finish(_abstractAll(body.term, ids), d.span);
    // A mutual member calling another member is recursive too (since
    // 0.53.0): Lean must see the group's recursion.
    var callsGroup = false;
    if (d.mutual) {
      visitTerm(value, (t, _) {
        if (t is IrConst && _mutualDefinitionsResolved.contains(t.ref)) {
          callsGroup = true;
        }
      });
    }
    return IrDefinition(
      ref,
      params: _finishTelescope(params),
      type: _finish(_abstractAll(type, ids), d.span),
      value: value,
      recursive: _usedSelf || callsGroup,
      mutualGroup: d.mutual ? _mutualGroupResolved : null,
      terminationBy: measure == null
          ? null
          : _finish(_abstractAll(measure.term, ids), d.span),
      decreasingBy: switch (d.decreasingBy) {
        TacticStep(:final text, :final textSpan) => IrTacticProof(
          text,
          span: textSpan,
        ),
        null => null,
      },
      span: d.name.span,
    );
  }

  IrTheorem _elabTheorem(TheoremDecl d, ConstRef ref) {
    final context = [
      ..._pushParams(d.params, signature: [d.given, d.statement]),
    ];
    var anonymous = 0;
    for (final item in d.given ?? const <GivenItem>[]) {
      switch (item) {
        case GivenBinder(:final binder)
            when binder.kind == BinderKind.membership &&
                binder.names.every((n) => _lookupLocal(n.name) != null):
          // `a ∈ S` with `a` already bound is a hypothesis, not a binder
          // (`doc/language_spec.md` §4.1).
          for (final n in binder.names) {
            final mem = _elabMembership(
              NameExpr(n.span, n.name),
              binder.domain!,
              binder.span,
            );
            anonymous++;
            context.add(
              _push(
                'h${_subscript(anonymous)}',
                mem,
                ContextKind.hypothesis,
                span: binder.span,
              ),
            );
          }
        case GivenBinder(:final binder):
          context.addAll(_pushBinder(binder, hypothesesForSets: true));
        case GivenHypothesis(:final proposition):
          final p = _elab(proposition, expected: IrSort.prop);
          _expectProp(p, proposition);
          anonymous++;
          context.add(
            _push(
              'h${_subscript(anonymous)}',
              p.term,
              ContextKind.hypothesis,
              span: proposition.span,
            ),
          );
      }
    }
    final statement = _elab(d.statement, expected: IrSort.prop);
    _expectProp(statement, d.statement);
    _defaultLiterals();
    _checkOrderRelations();
    _solveForDeclaration(context);
    return IrTheorem(
      ref,
      context: _finishTelescope(context),
      statement: _finish(
        _abstractAll(statement.term, [for (final l in context) l.fvar.id]),
        d.span,
      ),
      mutualGroup: d.mutual ? _mutualGroupResolved : null,
      span: d.name.span,
    );
  }

  IrAxiom _elabAxiom(AxiomDecl d, ConstRef ref) {
    final params = _pushParams(d.params, signature: [d.statement]);
    final statement = _elab(d.statement, expected: IrSort.prop);
    _expectProp(statement, d.statement);
    _defaultLiterals();
    _checkOrderRelations();
    _solveForDeclaration(params);
    return IrAxiom(
      ref,
      context: _finishTelescope(params),
      statement: _finish(
        _abstractAll(statement.term, [for (final l in params) l.fvar.id]),
        d.span,
      ),
      span: d.name.span,
    );
  }

  IrLaw _elabLaw(LawDecl d, ConstRef ref) {
    final params = _pushParams(d.params, signature: [d.statement]);
    final statement = _elab(d.statement, expected: IrSort.prop);
    _expectProp(statement, d.statement);
    _defaultLiterals();
    _checkOrderRelations();
    _solveForDeclaration(params);
    return IrLaw(
      ref,
      params: _finishTelescope(params),
      statement: _finish(
        _abstractAll(statement.term, [for (final l in params) l.fvar.id]),
        d.span,
      ),
      span: d.name.span,
    );
  }

  IrStructure _elabStructure(StructureDecl d, ConstRef ref) {
    final params = _pushParams(d.params);
    final parents = <IrTerm>[];
    // Each field is a local while later fields and laws are elaborated, so
    // `op: carrier → carrier → carrier` can mention `carrier`.
    final fieldLocals = <(_Local, FieldKind)>[];
    var level = IrLevel.one;

    for (final parentExpr in d.parents) {
      final parent = _elabType(parentExpr).term;
      final (head, args) = appSpine(_unifier.whnf(_meta.instantiate(parent)));
      final parentDecl = head is IrConst ? env.structure(head.ref) : null;
      if (parentDecl == null) {
        _fail(
          SemanticCodes.notAStructure,
          parentExpr.span,
          "'${parentExpr.span.text}' is not a structure, so it cannot be "
          'extended',
        );
      }
      parents.add(parent);
      final values = [...args];
      for (final f in parentDecl.fields) {
        final type = instantiateTelescope(f.type, values);
        final local = _push(
          f.name,
          type,
          f.kind == FieldKind.law
              ? ContextKind.hypothesis
              : ContextKind.variable,
          span: parentExpr.span,
        );
        fieldLocals.add((local, f.kind));
        values.add(local.fvar);
      }
      level = IrLevel.max(level, parentDecl.sort.level);
    }

    for (final f in d.fieldDecls) {
      final (:term, :sort) = _elabType(f.type);
      final kind = sort.isProp ? FieldKind.law : FieldKind.data;
      final local = _push(
        f.name.name,
        term,
        kind == FieldKind.law ? ContextKind.hypothesis : ContextKind.variable,
        span: f.name.span,
      );
      fieldLocals.add((local, kind));
      if (!sort.isProp) level = IrLevel.max(level, sort.level);
    }

    for (final law in d.laws) {
      final statement = _elabLawItem(law);
      final local = _push(
        law.name.name,
        statement,
        ContextKind.hypothesis,
        span: law.name.span,
      );
      fieldLocals.add((local, FieldKind.law));
    }

    _defaultLiterals();
    _checkOrderRelations();
    final paramIds = [for (final l in params) l.fvar.id];
    final fields = <IrField>[];
    for (var i = 0; i < fieldLocals.length; i++) {
      final (local, kind) = fieldLocals[i];
      final ids = [
        ...paramIds,
        for (var j = 0; j < i; j++) fieldLocals[j].$1.fvar.id,
      ];
      fields.add(
        IrField(
          local.name,
          _finish(_abstractAll(local.type, ids), d.span),
          kind,
        ),
      );
    }
    return IrStructure(
      ref,
      params: _finishTelescope(params),
      parents: [
        for (final p in parents) _finish(_abstractAll(p, paramIds), d.span),
      ],
      fields: fields,
      sort: IrSort(level),
      isClass: d.isClass,
      span: d.name.span,
    );
  }

  /// An inductive type. Its constructors may mention the type itself
  /// (`node(left: Tree(α), …)`), through the same self-reference a
  /// recursive definition uses; Lean checks strict positivity.
  /// `coercion f`: [f] must be a constant whose type is a non-dependent
  /// function `A → B` between closed types, with `A ≠ B`.
  IrCoercion _elabCoercion(CoercionDecl d, ConstRef ref) {
    final f = _elabCallee(d.function);
    final type = _unifier.whnf(_meta.instantiate(f.type));
    if (f.term is! IrConst ||
        type is! IrPi ||
        type.binder.info != BinderInfo.explicit ||
        hasLooseBVar(type.body, 0) ||
        hasLooseBVars(type.binder.type) ||
        hasLooseBVars(type.body) ||
        type.binder.type == shiftLooseBVars(type.body, -1)) {
      _fail(
        SemanticCodes.unsupportedConstruct,
        d.function.span,
        "a coercion must be a function A → B between two different types, "
        "but '${d.function.span.text}' has type ${_pp(f.type)}",
        hints: ['declare `definition f(x: A) → B: …`, then `coercion f`'],
      );
    }
    final coercion = IrCoercion(
      ref,
      function: (f.term as IrConst).ref,
      source: type.binder.type,
      target: shiftLooseBVars(type.body, -1),
      span: d.name.span,
    );
    env.coercions.add(coercion);
    return coercion;
  }

  /// The coercions this module sees: its own and its imports'.
  Iterable<IrCoercion> get _visibleCoercions => env.coercions.where(
    (c) => c.ref.module == _moduleName || module.imports.contains(c.ref.module),
  );

  /// An inductive's parameters (pushed) and its type after them (`Type`
  /// unless an indexed family declares `→ ℕ → Type`).
  (List<_Local>, IrTerm) _inductiveHeader(InductiveDecl d) {
    final params = _pushParams(d.params);
    final type = d.type == null ? IrSort.type : _elabType(d.type!).term;
    return (params, type);
  }

  /// The consecutive `mutual inductive` declarations starting at [start].
  static List<InductiveDecl> _mutualRun(List<Declaration> decls, int start) {
    final run = <InductiveDecl>[];
    for (var j = start; j < decls.length; j++) {
      final d = decls[j];
      if (d is! InductiveDecl || !d.mutual) break;
      run.add(d);
    }
    return run;
  }

  /// Hashes the `mutual definition` group just elaborated
  /// ([_mutualDefinitionsElaborated]) as one ([SemanticHasher.hashGroup]),
  /// replacing the hashes [_register] gave its members one by one: an
  /// earlier member's then named a later one instead of hashing it. Called
  /// by [run] at the group's last declaration, before anything after the
  /// group is hashed with them.
  void _hashMutualDefinitions() {
    final group = [..._mutualDefinitionsElaborated];
    _mutualDefinitionsElaborated.clear();
    if (group.isEmpty) return;
    final hashes = _hasher.hashGroup(group);
    for (final (i, d) in group.indexed) {
      env.hashes[d.ref] = hashes[i];
    }
  }

  /// The consecutive `mutual definition` declarations starting at [start]
  /// (since 0.53.0). For [run], which pre-registers them.
  static List<DefinitionDecl> _mutualDefinitionRun(
    List<Declaration> decls,
    int start,
  ) {
    final run = <DefinitionDecl>[];
    for (var i = start; i < decls.length; i++) {
      final d = decls[i];
      if (d is! DefinitionDecl || !d.mutual) break;
      run.add(d);
    }
    return run;
  }

  /// Registers the types of a `mutual definition` group before any body is
  /// elaborated (since 0.53.0), so each body may call the others: their
  /// declared result types (a member without one is an error), with no
  /// value yet, so nothing unfolds them meanwhile.
  void _preRegisterMutualDefinitions(List<DefinitionDecl> group) {
    _mutualDefinitionsResolved.clear();
    for (final d in group) {
      // A name declared before keeps its declaration: [run] reports this
      // one as a duplicate.
      if (_ownSpans.containsKey(d.name.name)) continue;
      final ref = ConstRef(_moduleName, d.name.name);
      _mutualDefinitionsResolved.add(ref);
      try {
        _begin(d.name.name);
        if (d.resultType == null) {
          _fail(
            TypeCodes.recursionNeedsType,
            d.name.span,
            "'${d.name.name}' is part of a mutual group, so its result type "
            'must be declared',
            hints: ['write `mutual definition ${d.name.name}(…) → Type: …`'],
          );
        }
        final params = _pushParams(d.params, signature: [d.resultType]);
        final type = _elabType(d.resultType!).term;
        _defaultLiterals();
        _checkOrderRelations();
        final ids = [for (final l in params) l.fvar.id];
        env.add(
          ConstInfo(
            ref: ref,
            kind: ConstKind.definition,
            type: closePi(
              _finishTelescope(params),
              _finish(_abstractAll(type, ids), d.span),
            ),
            span: d.name.span,
          ),
        );
        _own[d.name.name] = ref;
      } on _ElabError {
        // Reported; the declaration itself fails when elaborated.
      }
    }
  }

  /// Registers the types of a `mutual` group before any is elaborated, so
  /// each one's constructors may mention the others.
  void _preRegisterMutual(List<InductiveDecl> group) {
    for (final d in group) {
      final ref = ConstRef(_moduleName, d.name.name);
      try {
        _begin(d.name.name);
        final (params, type) = _inductiveHeader(d);
        _defaultLiterals();
        _checkOrderRelations();
        final ids = [for (final l in params) l.fvar.id];
        env.add(
          ConstInfo(
            ref: ref,
            kind: ConstKind.inductive,
            type: closePi(
              _finishTelescope(params),
              _finish(_abstractAll(type, ids), d.span),
            ),
            span: d.name.span,
          ),
        );
        _own[d.name.name] = ref;
      } on _ElabError {
        // Reported; the declaration itself fails when elaborated.
      }
    }
  }

  IrInductive _elabInductive(InductiveDecl d, ConstRef ref) {
    final (params, headerType) = _inductiveHeader(d);
    _selfRef = ref;
    // Abstracted like the pre-registered header: an index type may mention
    // the parameters (`→ Fin(n) → Type`).
    _selfType = closePi(
      _telescope(params),
      _abstractAll(headerType, [for (final l in params) l.fvar.id]),
    );
    final constructors = <IrConstructor>[];
    final seen = <String>{};
    for (final c in d.constructors) {
      if (!seen.add(c.name.name)) {
        _fail(
          SemanticCodes.duplicateDeclaration,
          c.name.span,
          "constructor '${c.name.name}' is declared twice",
        );
      }
      constructors.add(
        _scoped(() {
          final fields = [
            for (final b in c.params ?? const <Binder>[])
              ..._pushBinder(b, hypothesesForSets: true),
          ];
          final result = c.result == null ? null : _elabType(c.result!).term;
          if (result != null) {
            // It must build this type (Lean checks the rest: parameters
            // unchanged, indices well-typed).
            final (head, _) = appSpine(
              _unifier.whnf(_meta.instantiate(result)),
            );
            if (head is! IrConst || head.ref != ref) {
              _fail(
                TypeCodes.typeMismatch,
                c.result!.span,
                "constructor '${c.name.name}' must build '${d.name.name}', "
                "not '${c.result!.span.text}'",
              );
            }
          } else if (headerType is IrPi) {
            _fail(
              SemanticCodes.unsupportedConstruct,
              c.name.span,
              "constructor '${c.name.name}' of the indexed family "
              "'${d.name.name}' must state its result",
              hints: ['write `${c.name.name}(…) → ${d.name.name}(…, index)`'],
            );
          }
          _defaultLiterals();
          _checkOrderRelations();
          // Telescope over the parameters and fields; keep the fields.
          final all = [...params, ...fields];
          final telescope = _finishTelescope(all);
          return IrConstructor(
            c.name.name,
            telescope.sublist(params.length),
            result: result == null
                ? null
                : _finish(
                    _abstractAll(result, [for (final l in all) l.fvar.id]),
                    c.span,
                  ),
          );
        }),
      );
    }
    if (constructors.isEmpty) {
      _fail(
        SemanticCodes.unsupportedConstruct,
        d.name.span,
        "inductive '${d.name.name}' has no constructors",
      );
    }
    _defaultLiterals();
    _checkOrderRelations();
    return IrInductive(
      ref,
      params: _finishTelescope(params),
      constructors: constructors,
      type: _finish(
        _abstractAll(headerType, [for (final l in params) l.fvar.id]),
        d.span,
      ),
      mutual: d.mutual,
      span: d.name.span,
    );
  }

  /// Registers each constructor of [t] as a global function, Lean's
  /// `Type.ctor : {params} → fields → Type params`, exported under its bare
  /// name too unless the module already declares that name.
  void _registerConstructors(IrInductive t) => _scoped(() {
    final paramLocals = <_Local>[];
    final values = <IrTerm>[];
    for (final p in t.params) {
      final local = _push(
        p.binder.name,
        instantiateTelescope(p.binder.type, values),
        p.kind,
      )..implicit = p.kind != ContextKind.instance;
      paramLocals.add(local);
      values.add(local.fvar);
    }
    final applied = _apply(IrConst(t.ref), values);
    for (final c in t.constructors) {
      _scoped(() {
        final fieldLocals = <_Local>[];
        final fieldValues = [...values];
        for (final f in c.fields) {
          final local = _push(
            f.binder.name,
            instantiateTelescope(f.binder.type, fieldValues),
            f.kind,
          )..implicit = f.binder.info == BinderInfo.implicit;
          fieldLocals.add(local);
          fieldValues.add(local.fvar);
        }
        // An indexed family's constructor states which index it builds.
        final result = c.result == null
            ? applied
            : instantiateTelescope(c.result!, fieldValues);
        final telescope = [...paramLocals, ...fieldLocals];
        final ref = ConstRef(_moduleName, '${t.ref.name}.${c.name}');
        env.constructorOwners[ref] = t.ref;
        env.add(
          ConstInfo(
            ref: ref,
            kind: ConstKind.constructor,
            type: closePi(
              _telescope(telescope),
              _abstractAll(result, [for (final l in telescope) l.fvar.id]),
            ),
            span: t.span,
          ),
        );
        // Constructors are by name (see the inductive's hash).
        env.hashes[ref] = '${env.hashes[t.ref]}.${c.name}';
        if (!_allNames.contains(c.name) && !_own.containsKey(c.name)) {
          env.alias(c.name, ref);
          _own[c.name] = ref;
        }
        _own['${t.ref.name}.${c.name}'] = ref;
      });
    }
  });

  /// Registers each field of class [s] as a global function, Lean's class
  /// projection `Class.field : {params} → [self : Class params] → T`. In
  /// T, earlier fields are those projections applied to the same instance,
  /// so `op(unit, a)` elaborates against whichever instance Lean finds.
  /// Each field is also exported under its bare name unless the module
  /// already declares that name (then only `Class.field` reaches it).
  void _registerClassFields(IrStructure s) => _scoped(() {
    final paramLocals = <_Local>[];
    final values = <IrTerm>[];
    for (final p in s.params) {
      final local = _push(
        p.binder.name,
        instantiateTelescope(p.binder.type, values),
        p.kind,
      )..implicit = p.kind != ContextKind.instance;
      paramLocals.add(local);
      values.add(local.fvar);
    }
    final self = _push(
      'self',
      _apply(IrConst(s.ref), values),
      ContextKind.instance,
    );
    final telescope = [...paramLocals, self];
    final ids = [for (final l in telescope) l.fvar.id];
    final fieldValues = [...values];
    for (final f in s.fields) {
      final ref = ConstRef(_moduleName, '${s.ref.name}.${f.name}');
      final type = instantiateTelescope(f.type, fieldValues);
      env.add(
        ConstInfo(
          ref: ref,
          kind: ConstKind.classField,
          type: closePi(_telescope(telescope), _abstractAll(type, ids)),
          span: s.span,
        ),
      );
      // A field's identity is its class's plus its name (fields are
      // projections by name; see the structure hash).
      env.hashes[ref] = '${env.hashes[s.ref]}.${f.name}';
      if (!_allNames.contains(f.name) && !_own.containsKey(f.name)) {
        env.alias(f.name, ref);
        _own[f.name] = ref;
      }
      _own['${s.ref.name}.${f.name}'] = ref;
      fieldValues.add(_apply(IrConst(ref), [...values, self.fvar]));
    }
  });

  /// A structure law: an inline statement, or a reference to a `law`
  /// declaration (applied to arguments, or bare if it has no parameters).
  IrTerm _elabLawItem(LawItem law) {
    if (law.statement != null) {
      if (law.args != null) {
        _fail(
          SemanticCodes.invalidLawReference,
          law.span,
          'a law is either a reference with arguments or an inline '
          'statement, not both',
        );
      }
      final s = _elab(law.statement!, expected: IrSort.prop);
      _expectProp(s, law.statement!);
      return s.term;
    }
    final target = _resolveName(law.name.name, law.name.span);
    final info = target is _ResolvedConst ? env[target.ref] : null;
    if (info == null || info.kind != ConstKind.law) {
      _fail(
        SemanticCodes.invalidLawReference,
        law.name.span,
        "'${law.name.name}' is not a law",
        hints: [
          'declare it with `law ${law.name.name}(…): …`, or state the law '
              'inline: `${law.name.name}: proposition`',
        ],
      );
    }
    final lawDecl = info.decl as IrLaw;
    final args = law.args ?? const <Expr>[];
    if (args.length != lawDecl.params.length) {
      _fail(
        SemanticCodes.invalidLawReference,
        law.span,
        "law '${law.name.name}' takes ${lawDecl.params.length} "
        'argument${lawDecl.params.length == 1 ? '' : 's'}, '
        'given ${args.length}',
        hints: [
          if (law.args == null)
            'write `${law.name.name}(${lawDecl.params.map((p) => p.binder.name).join(', ')})`',
        ],
      );
    }
    final applied = _elabCall(
      (term: IrConst(info.ref, span: law.name.span), type: info.type),
      args,
      law.span,
    );
    return applied.term;
  }

  IrInstance _elabInstance(InstanceDecl d, ConstRef ref) {
    final target = _elabType(d.target).term;
    final (head, args) = appSpine(_unifier.whnf(_meta.instantiate(target)));
    final structure = head is IrConst ? env.structure(head.ref) : null;
    if (structure == null) {
      _fail(
        SemanticCodes.notAStructure,
        d.target.span,
        "'${d.target.span.text}' is not a ProofLang structure",
        hints: [
          'instances of Mathlib classes are written in Lean in edition 1',
        ],
      );
    }
    if (args.length != structure.params.length) {
      _fail(
        TypeCodes.typeMismatch,
        d.target.span,
        "structure '${structure.ref.name}' takes "
        '${structure.params.length} argument(s), given ${args.length}',
      );
    }

    final assignments = {for (final a in d.assignments) a.name.name: a};
    final lawProofs = {for (final l in d.lawProofs) l.name.name: l};
    for (final a in d.assignments) {
      final f = structure.field(a.name.name);
      if (f == null || f.kind == FieldKind.law) {
        _fail(
          SemanticCodes.unknownField,
          a.name.span,
          f == null
              ? "structure '${structure.ref.name}' has no field "
                    "'${a.name.name}'"
              : "'${a.name.name}' is a law; prove it under 'laws:'",
        );
      }
    }
    for (final l in d.lawProofs) {
      final f = structure.field(l.name.name);
      if (f == null || f.kind != FieldKind.law) {
        _fail(
          SemanticCodes.unknownField,
          l.name.span,
          "structure '${structure.ref.name}' has no law '${l.name.name}'",
        );
      }
    }

    final values = <IrTerm>[...args];
    final fieldValues = <(String, IrTerm)>[];
    final lawGoals = <(IrField, IrTerm)>[];
    for (final f in structure.fields) {
      // Field values are substituted into later field types; β-reducing
      // presents `op := λ a, b ↦ a + b` in a law as `0 + a`, not as an
      // applied λ (definitional, so the goal is the same proposition).
      final type = betaReduce(
        _meta.instantiate(instantiateTelescope(f.type, values)),
      );
      if (f.kind == FieldKind.law) {
        lawGoals.add((f, type));
        // A later field never depends on a law's proof in edition 1.
        values.add(const IrHole());
        continue;
      }
      final a = assignments[f.name];
      if (a == null) {
        _fail(
          SemanticCodes.missingField,
          d.name.span,
          "instance '${d.name.name}' does not define field '${f.name}'",
          hints: ['add `${f.name} := …`'],
        );
      }
      final value = _elab(a.value, expected: type);
      fieldValues.add((f.name, value.term));
      values.add(value.term);
    }
    _defaultLiterals();
    _checkOrderRelations();
    final finishedValues = [
      for (final (name, v) in fieldValues) (name, _finish(v, d.span)),
    ];
    final specs = <String, IrProofSpec>{};
    for (final (field, goal) in lawGoals) {
      final proof = lawProofs[field.name];
      final spec = proof == null ? null : _proofSpec(proof.step);
      if (spec != null) specs[field.name] = spec;
      final closedGoal = _finish(goal, d.span);
      _obligations.add(
        IrObligation(
          id: _hasher.hashSequent(const [], closedGoal),
          origin: InstanceLawOrigin(ref, field.name),
          context: const [],
          goal: closedGoal,
          proof: spec,
          span: proof?.name.span ?? d.name.span,
        ),
      );
    }
    return IrInstance(
      ref,
      target: _finish(target, d.span),
      fieldValues: finishedValues,
      lawProofs: specs,
      span: d.name.span,
    );
  }

  // =====================================================================
  // Proofs
  // =====================================================================

  void _attachProofs(List<ProofDecl> proofs) {
    final byName = <String, ProofDecl>{};
    for (final p in proofs) {
      final name = p.name.name;
      final ref = _own[name];
      if (ref == null || env.isPoisoned(ref)) {
        if (ref == null) {
          sink.add(
            Diagnostic(
              SemanticCodes.proofWithoutTheorem,
              p.name.span,
              "no theorem named '$name' in this module",
              hints: ['a proof must be in the same module as its theorem'],
            ),
          );
        }
        continue;
      }
      if (env[ref]?.kind != ConstKind.theorem) {
        sink.add(
          Diagnostic(
            SemanticCodes.proofWithoutTheorem,
            p.name.span,
            "'$name' is not a theorem, so it cannot be proved",
          ),
        );
        continue;
      }
      if (byName.containsKey(name)) {
        sink.add(
          Diagnostic(
            SemanticCodes.duplicateProof,
            p.name.span,
            "theorem '$name' already has a proof",
            related: [
              RelatedInformation(byName[name]!.name.span, 'first proof here'),
            ],
          ),
        );
        continue;
      }
      byName[name] = p;
    }

    for (var i = 0; i < _decls.length; i++) {
      final d = _decls[i];
      if (d is! IrTheorem) continue;
      final proofDecl = byName[d.ref.name];
      IrProofSpec? spec;
      if (proofDecl != null) {
        spec = _proofSpec(proofDecl.step, theorem: d);
        // `strategy induction` on a mutual theorem is a mutual induction
        // over its group (since 0.53.0).
        if (d.mutual && spec is IrStrategyProof && spec.name == 'induction') {
          try {
            spec = _mutualInductionProof(d, spec, _mutualTheoremGroup(i));
          } on _ElabError {
            spec = null;
          }
        }
        // A mutual theorem's `by:` block carries its group (since 0.55.0).
        if (d.mutual && spec is IrTacticProof) {
          final mutual = _mutualTactics(d, _mutualTheoremGroup(i), byName);
          if (mutual != null) {
            spec = IrTacticProof(spec.text, mutual: mutual, span: spec.span);
          }
        }
        if (spec != null) {
          _decls[i] = d.withProof(spec);
          env.add(
            ConstInfo(
              ref: d.ref,
              kind: ConstKind.theorem,
              type: env[d.ref]!.type,
              decl: _decls[i],
              span: d.span,
            ),
          );
        }
      } else {
        sink.add(
          Diagnostic(
            SemanticCodes.openObligation,
            d.span!,
            "theorem '${d.ref.name}' has no proof; it remains an open "
            'obligation and will not be marked verified',
            hints: ['add `proof ${d.ref.name}:` with a strategy or `by:`'],
          ),
        );
      }
      _obligations.add(
        IrObligation(
          id: _hasher.hashSequent(d.context, d.statement),
          origin: TheoremOrigin(d.ref),
          context: d.context,
          goal: d.statement,
          proof: spec,
          span: d.span,
        ),
      );
    }
  }

  /// The `mutual theorem` group of the theorem at [index] of [_decls]: the
  /// consecutive mutual theorems around it, in source order. For
  /// [_mutualInductionProof].
  List<IrTheorem> _mutualTheoremGroup(int index) {
    final group = (_decls[index] as IrTheorem).mutualGroup;
    bool member(int i) =>
        i >= 0 &&
        i < _decls.length &&
        _decls[i] is IrTheorem &&
        (_decls[i] as IrTheorem).mutualGroup == group;
    var start = index;
    while (member(start - 1)) {
      start--;
    }
    return [for (var i = start; member(i); i++) _decls[i] as IrTheorem];
  }

  /// The type a mutual theorem [t] is about, when its context is variables
  /// alone, the last of a project inductive type without indices (`t:
  /// Tree`, or since 0.56.0 `ts: Seq(Rose)`, a nested occurrence), whose
  /// parameters mention no other variables than the ones before it: the
  /// type, its declaration, its parameters and how many variables precede
  /// it; null otherwise. For [_mutualMembers].
  ///
  /// The variable may follow [shared] variables (since 0.66.0 for a `by:`
  /// block, 0.68.0 for `strategy induction`: `α: Type` in `count_copy(α:
  /// Type, r: Rose(α))`), which the parameters may mention: they are then
  /// under them, as the variable's type is.
  ({IrTerm type, IrInductive decl, List<IrTerm> params, int shared})?
  _mutualSubject(IrTheorem t) {
    final shared = t.context.length - 1;
    if (shared < 0 || t.context.any((e) => e.kind != ContextKind.variable)) {
      return null;
    }
    final type = _unifier.whnf(t.context.last.binder.type);
    final (head, args) = appSpine(type);
    final decl = head is IrConst ? env[head.ref]?.decl : null;
    // Its loose bound variables are the shared ones (none without).
    if (decl is! IrInductive ||
        decl.indexed ||
        args.length != decl.params.length ||
        (shared == 0 && args.any(hasLooseBVars))) {
      return null;
    }
    return (type: type, decl: decl, params: args, shared: shared);
  }

  /// [t], under [under] bound variables of its own and the [params.length]
  /// parameters of an inductive type around them (a constructor's field
  /// type), with the parameters replaced by [params] (outermost first):
  /// `Seq(α)`'s `tail: Seq(α)` at `α := Rose`. A parameter's own loose
  /// bound variables (a mutual group's shared ones, since 0.66.0) are
  /// shifted past the binders it is put under. For [_mutualCases].
  static IrTerm _atParams(IrTerm t, int under, List<IrTerm> params) {
    if (params.isEmpty) return t;
    final np = params.length;
    return transformTerm(t, (x, depth) {
      if (x is! IrBVar || x.index < depth + under) return null;
      final k = x.index - depth - under;
      if (k < np) return shiftLooseBVars(params[np - 1 - k], depth + under);
      return IrBVar(x.index - np, x.name, span: x.span);
    });
  }

  /// [statement] (under a mutual group's shared variables and a member's
  /// own variable) at [value] for that variable, under [lift] binders of a
  /// case (its fields, and hypotheses before): the shared variables'
  /// indices lifted past them (none without shared ones). For
  /// [_mutualCases]'s hypotheses and goal.
  static IrTerm _caseInstance(IrTerm statement, IrTerm value, int lift) =>
      instantiate(shiftLooseBVars(statement, lift, 1), value);

  /// `strategy induction(on = t)` [spec] on the mutual theorem [d] of
  /// [group] (since 0.53.0) as an [IrMutualInductionProof]: each case of
  /// `t`'s type, with a hypothesis per field whose type a theorem of the
  /// group is about (itself included). Each theorem of the group proved so
  /// must be about one variable, of a type of one mutual block, and no two
  /// about the same type (the block recursor has one motive per type);
  /// Lean checks the recursion is structural.
  ///
  /// Since 0.68.0 the variable may follow shared leading variables, as in
  /// a `by:` block's group (0.66.0, [_mutualMembers]): `mutual theorem
  /// count_copy(α: Type, r: Rose(α))`, its cases under `α`.
  IrMutualInductionProof _mutualInductionProof(
    IrTheorem d,
    IrStrategyProof spec,
    List<IrTheorem> group,
  ) {
    final span = spec.span ?? d.span!;
    final variable = (spec.args['on']! as IrNameArg).value;
    final members = _mutualMembers(
      d,
      group,
      onDuplicateSubjectType: (first, second, type) => _fail(
        TypeCodes.typeMismatch,
        span,
        "two theorems of this mutual group, '${first.name}' and "
        "'${second.name}', are about ${_pp(type)}: a mutual induction has "
        'one statement per type',
        hints: ['state them as one theorem with ∧'],
      ),
    );
    if (members == null || d.context.last.binder.name != variable) {
      _fail(
        TypeCodes.typeMismatch,
        span,
        'induction in a mutual group needs the theorem to be about one '
        'variable of an inductive type without indices, after any '
        'variables every theorem of the group shares '
        "(`mutual theorem ${d.ref.name}(t: T): …`, or `(α: Type, t: T(α))`), "
        "and 'on' to name it",
        hints: ['state any other assumption inside the statement'],
      );
    }
    return IrMutualInductionProof(
      members.firstWhere((m) => m.theorem == d.ref).inductive,
      members.firstWhere((m) => m.theorem == d.ref).cases,
      members,
      span: spec.span,
    );
  }

  /// The members of the mutual theorem [d]'s [group] a mutual induction or
  /// a `by:` block without Lean can use: its theorems about one variable
  /// of a type of a block, after shared leading variables (since 0.66.0:
  /// as many as [d]'s, of the same types; none before), each with its
  /// cases ([_mutualCases]). A theorem with other variables is left out,
  /// as one about no type of the block is. Null when [d] itself is not
  /// about one such variable. Two theorems about one type call
  /// [onDuplicateSubjectType] (the first's, the second's and the type), which may
  /// throw; the group is null when it returns. For [_mutualInductionProof]
  /// and [_mutualTactics].
  List<IrMutualMember>? _mutualMembers(
    IrTheorem d,
    List<IrTheorem> group, {
    required void Function(ConstRef first, ConstRef second, IrTerm type)
    onDuplicateSubjectType,
  }) {
    final own = _mutualSubject(d);
    if (own == null) return null;

    /// The types of [t]'s first [n] context entries (its shared variables'
    /// types): what [subjectOf] compares with [d]'s.
    List<IrTerm> sharedTypes(IrTheorem t, int n) => [
      for (final e in t.context.take(n)) e.binder.type,
    ];
    final ownSharedTypes = sharedTypes(d, own.shared);

    /// [t]'s subject ([_mutualSubject]) when [t] is a member of [d]'s
    /// group: as many shared variables as [d], of the same types; null
    /// otherwise. Used by the `theoremOf` and `members` loops below, which
    /// must agree on the members.
    ({IrTerm type, IrInductive decl, List<IrTerm> params, int shared})?
    subjectOf(IrTheorem t) {
      final s = _mutualSubject(t);
      if (s == null || s.shared != own.shared) return null;
      final types = sharedTypes(t, s.shared);
      for (var i = 0; i < types.length; i++) {
        if (types[i] != ownSharedTypes[i]) return null;
      }
      return s;
    }

    // The type each theorem of the group is about.
    final theoremOf = <IrTerm, ConstRef>{};
    for (final t in group) {
      final s = subjectOf(t);
      if (s == null) continue;
      if (theoremOf[s.type] case final first?) {
        onDuplicateSubjectType(first, t.ref, s.type);
        return null;
      }
      theoremOf[s.type] = t.ref;
    }
    final statementOf = {for (final t in group) t.ref: t.statement};
    // Every member's cases: its own, and its siblings' (the block
    // recursor's minor premises, for a proof without Lean).
    return [
      for (final t in group)
        if (subjectOf(t) case final s?)
          IrMutualMember(
            t.ref,
            s.decl.ref,
            [t.context.last],
            t.statement,
            _mutualCases(t, s, theoremOf, statementOf),
            shared: t.context.sublist(0, s.shared),
          ),
    ];
  }

  /// The group of the mutual theorem [d] proved by a `by:` block, for a
  /// proof without Lean (since 0.55.0): its members ([_mutualMembers]) and
  /// their blocks ([proofs], by name). Null when [d] is not about one such
  /// variable or two theorems are about one type: Lean alone runs the
  /// block then, as any other, with no error. For [_attachProofs].
  IrMutualTactics? _mutualTactics(
    IrTheorem d,
    List<IrTheorem> group,
    Map<String, ProofDecl> proofs,
  ) {
    final members = _mutualMembers(
      d,
      group,
      onDuplicateSubjectType: (_, _, _) {},
    );
    if (members == null) return null;
    final texts = <ConstRef, String>{
      for (final m in members)
        if (proofs[m.theorem.name]?.step case TacticStep(:final text))
          m.theorem: text,
    };
    return IrMutualTactics(d.ref, members, texts);
  }

  /// The types of [subject]'s block: the run of `mutual inductive`s it was
  /// declared in (just [subject] when it is not mutual). Its module's
  /// declarations are registered in source order, a run's types together
  /// before any of their constructors ([_preRegisterMutual]), so the run
  /// is the consecutive mutual inductive types around [subject] there.
  /// For [_mutualCases]: only a field of a type of the same block is a
  /// structural recursion Lean accepts.
  Set<ConstRef> _mutualBlockOf(IrInductive subject) {
    if (!subject.mutual) return {subject.ref};
    final runs = <List<ConstRef>>[[]];
    for (final ref in env.exportsOf(subject.ref.module).values) {
      final decl = env[ref]?.decl;
      if (decl is IrInductive && decl.mutual) {
        runs.last.add(ref);
      } else if (runs.last.isNotEmpty) {
        runs.add([]);
      }
    }
    return {
      ...runs.firstWhere(
        (r) => r.contains(subject.ref),
        orElse: () => [subject.ref],
      ),
    };
  }

  /// The cases of the mutual theorem [d] about [subject] (one per
  /// constructor), each with a hypothesis per field of a type of the block
  /// that a theorem of the group is about ([theoremOf], their statements
  /// [statementOf]). For [_mutualMembers].
  ///
  /// With shared variables (since 0.66.0), [subjectOf]'s type and
  /// parameters are under them, and so is every case: they are its
  /// outermost binders, outside the fields.
  List<IrMutualCase> _mutualCases(
    IrTheorem d,
    ({IrTerm type, IrInductive decl, List<IrTerm> params, int shared})
    subjectOf,
    Map<IrTerm, ConstRef> theoremOf,
    Map<ConstRef, IrTerm> statementOf,
  ) {
    final subject = subjectOf.decl;
    final params = subjectOf.params;
    final cases = <IrMutualCase>[];
    // The block the recursion is over: the subject's own, or (a nested
    // occurrence, since 0.56.0: `Seq(Rose)`) its arguments' type's.
    IrInductive? root = subject;
    if (params.isNotEmpty) {
      root = null;
      for (final p in params) {
        if (appSpine(p).$1 case IrConst(:final ref)
            when env[ref]?.decl is IrInductive) {
          root = env[ref]!.decl as IrInductive;
          break;
        }
      }
    }
    // The subject's own block always (`Seq(ℕ)`'s `tail: Seq(ℕ)`), and the
    // nested occurrence's root block when there is one.
    final block = {
      ..._mutualBlockOf(subject),
      if (root != null) ..._mutualBlockOf(root),
    };
    // Whether [t] is a type of the block or a nested occurrence of one
    // (`Seq(Rose)`): a field of it is a structural recursion Lean accepts.
    bool inBlock(IrTerm t) {
      final (head, args) = appSpine(t);
      if (head is! IrConst) return false;
      if (block.contains(head.ref)) return true;
      return args.any((a) {
        final h = appSpine(a).$1;
        return h is IrConst && block.contains(h.ref);
      });
    }

    for (final ctor in subject.constructors) {
      final nf = ctor.fields.length;
      // The fields' types at the subject's parameters.
      final fieldTypes = [
        for (var q = 0; q < nf; q++)
          _atParams(ctor.fields[q].binder.type, q, params),
      ];
      final hypothesisFields = <int>[];
      final hypothesisTheorems = <ConstRef>[];
      for (var q = 0; q < nf; q++) {
        final whnf = _unifier.whnf(fieldTypes[q]);
        // A type mentioning an earlier field is no type of the block; one
        // mentioning only the shared variables is compared as they are
        // outside the fields (where the members' types are).
        if (List.generate(q, (i) => hasLooseBVar(whnf, i)).any((m) => m)) {
          continue;
        }
        final type = shiftLooseBVars(whnf, -q, q);
        if (subjectOf.shared == 0 && hasLooseBVars(type)) continue;
        final sibling = theoremOf[type];
        if (sibling == null || !inBlock(type)) continue;
        hypothesisFields.add(q);
        hypothesisTheorems.add(sibling);
      }
      final nh = hypothesisFields.length;
      final hypothesisTypes = [
        for (var h = 0; h < nh; h++)
          _caseInstance(
            statementOf[hypothesisTheorems[h]]!,
            IrBVar(
              nf - 1 - hypothesisFields[h] + h,
              ctor.fields[hypothesisFields[h]].binder.name,
            ),
            nf + h,
          ),
      ];
      final constructorRef = ConstRef(
        subject.ref.module,
        '${subject.ref.name}.${ctor.name}',
      );
      final goal = _caseInstance(
        d.statement,
        mkApps(IrConst(constructorRef), [
          for (final p in params) shiftLooseBVars(p, nf + nh),
          for (var q = 0; q < nf; q++)
            IrBVar(nf - 1 - q + nh, ctor.fields[q].binder.name),
        ]),
        nf + nh,
      );
      cases.add(
        IrMutualCase(
          constructorRef,
          [for (final f in ctor.fields) f.binder.name],
          fieldTypes,
          hypothesisFields,
          hypothesisTheorems,
          hypothesisTypes,
          goal,
        ),
      );
    }
    return cases;
  }

  /// Validates and converts a proof step; reports and returns null if the
  /// strategy or its arguments are invalid. [theorem] is the theorem being
  /// proved (absent for instance laws), which a structured proof needs.
  /// Inside a structured proof, [context] (the theorem's context and the
  /// earlier claims, as locals) and [goal] (under it) are what a nested
  /// calculation elaborates against.
  IrProofSpec? _proofSpec(
    ProofStep step, {
    IrTheorem? theorem,
    List<_Local>? context,
    IrTerm? goal,
  }) {
    switch (step) {
      case TacticStep(:final text, :final textSpan):
        // The text's own span, so Lean errors map to the tactic's lines.
        return IrTacticProof(text, span: textSpan);
      case CalcStep():
        if (context != null && goal != null) {
          return _calcProof(step, context, goal);
        }
        if (theorem == null) {
          sink.add(
            Diagnostic(
              SemanticCodes.unsupportedConstruct,
              step.span,
              'calculations are for theorems; prove a law with a strategy or '
              '`by:`',
            ),
          );
          return null;
        }
        return _calcProof(step, _reopenContext(theorem), theorem.statement);
      case CasesStep() ||
          SplitStep() ||
          InductionStep() ||
          StrongInductionStep() ||
          ShapeCasesStep() ||
          StructuralInductionStep():
        // In a context (a structured proof's closing step, or a claim's),
        // or as a theorem's whole proof.
        final List<_Local> locals;
        final IrTerm closedGoal;
        if (context != null && goal != null) {
          (locals, closedGoal) = (context, goal);
        } else if (theorem != null) {
          (locals, closedGoal) = (_reopenContext(theorem), theorem.statement);
        } else {
          sink.add(
            Diagnostic(
              SemanticCodes.unsupportedConstruct,
              step.span,
              '`cases`, `split` and `induction` are for theorems; prove a '
              'law with a strategy or `by:`',
            ),
          );
          return null;
        }
        final open = instantiateTelescope(closedGoal, [
          for (final l in locals) l.fvar,
        ]);
        try {
          return switch (step) {
            CasesStep() => _casesProof(step, locals, open),
            InductionStep() =>
              _projectInductive(step.variable, locals)
                  ? _structuralInductionProof(
                      StructuralInductionStep(step.span, step.variable, [
                        InductionCase(
                          step.zero.span,
                          Identifier(step.zero.span, 'zero'),
                          const [],
                          const [],
                          step.zero,
                        ),
                        InductionCase(
                          step.succ.span,
                          Identifier(step.succ.span, 'succ'),
                          [step.predecessor],
                          [step.hypothesis],
                          step.succ,
                        ),
                      ]),
                      locals,
                      open,
                    )
                  : _inductionProof(step, locals, open),
            StrongInductionStep() => _strongInductionProof(step, locals, open),
            ShapeCasesStep() => _shapeCasesProof(step, locals, open),
            StructuralInductionStep() => _structuralInductionProof(
              step,
              locals,
              open,
            ),
            _ => _splitProof(step as SplitStep, locals, open),
          };
        } on _ElabError {
          return null;
        }
      case StructuredProof():
        // A claim's own steps (since 0.30.0: `have even: IsEven(n)` with
        // `use n / 2` under it), in the claim's context, on its statement.
        if (context != null && goal != null) {
          final mark = _locals.length;
          try {
            return _structuredSteps(
              step,
              [...context],
              instantiateTelescope(goal, [for (final l in context) l.fvar]),
              ownGoal: true,
            );
          } finally {
            _locals.removeRange(mark, _locals.length);
          }
        }
        if (theorem == null) {
          sink.add(
            Diagnostic(
              SemanticCodes.unsupportedConstruct,
              step.span,
              'structured proofs (`have`) are for theorems; prove a law with '
              'a strategy or `by:`',
            ),
          );
          return null;
        }
        return _structuredProof(step, theorem);
      case StrategyStep(:final name, :final args, :final span):
        final allowed = _strategyArguments[name.name];
        if (allowed == null) {
          sink.add(
            Diagnostic(
              SemanticCodes.unknownStrategy,
              name.span,
              "unknown strategy '${name.name}'",
              hints: [
                'edition 1 strategies: ${_strategyArguments.keys.join(', ')}',
              ],
            ),
          );
          return null;
        }
        final hint = allowed.isEmpty
            ? "'${name.name}' takes no arguments"
            : 'arguments: '
                  '${allowed.entries.map((e) => '${e.key} = ${e.value}').join(', ')}';
        final values = <String, IrStrategyArg>{};
        for (final a in args ?? const <NamedArgument>[]) {
          final arg = a.name.name;
          final value = switch (a.value) {
            NatLiteral(:final value) => IrNatArg(value),
            DurationLiteral(:final amount, :final unit) => IrDurationArg(
              _duration(amount, unit),
            ),
            NameExpr(:final name) => IrNameArg(name),
            ListExpr(:final elements) => _lemmasArg(elements),
            _ => null,
          };
          final valid =
              allowed.containsKey(arg) &&
              value != null &&
              !values.containsKey(arg) &&
              switch (arg) {
                'depth' => value is IrNatArg,
                'timeout' => value is IrDurationArg,
                'on' => value is IrNameArg,
                'using' => value is IrLemmasArg,
                _ => true,
              };
          if (!valid) {
            sink.add(
              Diagnostic(
                SemanticCodes.invalidStrategyArgument,
                a.span,
                allowed.containsKey(arg)
                    ? (values.containsKey(arg)
                          ? "argument '$arg' given twice"
                          : "invalid value for '$arg': expected "
                                '${allowed[arg]}')
                    : "strategy '${name.name}' has no argument '$arg'",
                hints: [hint],
              ),
            );
            return null;
          }
          values[arg] = value;
        }
        for (final required
            in _requiredStrategyArguments[name.name] ?? const <String>{}) {
          if (!values.containsKey(required)) {
            sink.add(
              Diagnostic(
                SemanticCodes.invalidStrategyArgument,
                span,
                "strategy '${name.name}' needs the argument '$required'",
                hints: [
                  'write `strategy ${name.name}($required = '
                      '${allowed[required]})`',
                ],
              ),
            );
            return null;
          }
        }
        if (values['on'] case IrNameArg(value: final variable)
            when theorem != null && !_bindsVariable(theorem, variable)) {
          sink.add(
            Diagnostic(
              SemanticCodes.invalidStrategyArgument,
              span,
              "induction on '$variable', but the theorem has no variable "
              "'$variable'",
              hints: [
                'name a parameter of the theorem or a variable of its '
                    'leading ∀',
              ],
            ),
          );
          return null;
        }
        return IrStrategyProof(name.name, values, span: span);
    }
  }

  /// The lemmas of `using = [l₁, …]`, or null if an element is not a name.
  /// A name that is a ProofLang declaration (own, imported, or a class
  /// field) refers to it; any other name — `Nat.add_comm`, `mul_comm` — is
  /// taken as a Lean constant, which Lean itself checks.
  IrLemmasArg? _lemmasArg(List<Expr> elements) {
    final lemmas = <IrLemmaRef>[];
    for (final e in elements) {
      final dotted = _dottedName(e);
      if (dotted == null) return null;
      final parts = dotted.split('.');
      // `Algebra.Groups.mul_one`: everything before the last part is the
      // module (module names may contain dots).
      final qualifier = parts.sublist(0, parts.length - 1).join('.');
      final ref =
          _own[dotted] ??
          [for (final m in module.imports) ?env.exportsOf(m)[dotted]]
              .firstOrNull ??
          (parts.length > 1 &&
                  (qualifier == _moduleName ||
                      module.imports.contains(qualifier))
              ? (qualifier == _moduleName
                    ? _own[parts.last]
                    : env.exportsOf(qualifier)[parts.last])
              : null);
      lemmas.add(
        ref != null ? IrLemmaRef.proofLang(ref) : IrLemmaRef.lean(dotted),
      );
    }
    return IrLemmasArg(lemmas);
  }

  /// `a`, `A.b.c` as a dotted string; null for any other expression.
  static String? _dottedName(Expr e) => switch (e) {
    NameExpr(:final name) => name,
    FieldAccessExpr(:final target, :final field) => switch (_dottedName(
      target,
    )) {
      final prefix? => '$prefix.${field.name}',
      null => null,
    },
    _ => null,
  };

  /// Whether [variable] is a parameter of [theorem] or bound by one of the
  /// leading `∀` of its statement (what `induction` can work on).
  static bool _bindsVariable(IrTheorem theorem, String variable) {
    if (theorem.context.any((e) => e.binder.name == variable)) return true;
    var s = theorem.statement;
    while (s is IrQuant && s.kind == IrQuantKind.forall) {
      if (s.binder.name == variable) return true;
      s = s.body;
    }
    return false;
  }

  /// `have` claims are elaborated in [theorem]'s context, reopened as
  /// locals, each claim then joining it as a hypothesis for the next ones —
  /// so they are type-checked ProofLang statements, not opaque text.
  /// Reports and returns null if a claim or a step is invalid.
  ///
  /// Since 0.25.0 the steps may also work on the goal, kept open here (the
  /// context's variables in place of its bound ones): `intro` takes its
  /// leading binders into the context, `obtain` adds a witness and its fact
  /// (after proving the `∃` claim), `use` instantiates an `∃` goal. The
  /// closing step then proves the goal they leave, in the context they
  /// leave.
  IrStructuredProof? _structuredProof(StructuredProof p, IrTheorem theorem) {
    final locals = _reopenContext(theorem);
    final goal = instantiateTelescope(theorem.statement, [
      for (final l in locals) l.fvar,
    ]);
    return _structuredSteps(p, locals, goal, ownGoal: false);
  }

  /// The steps of [p] from [locals] (the context, open, extended in place)
  /// and [goal] (open); see [_structuredProof]. [ownGoal]: the goal is not
  /// the theorem's (a `cases`/`split` branch, since 0.26.0), so the closing
  /// step always proves a goal of its own.
  IrStructuredProof? _structuredSteps(
    StructuredProof p,
    List<_Local> locals,
    IrTerm goal, {
    required bool ownGoal,
  }) {
    final steps = <IrProofStep>[];
    // Whether a step other than `have` changed the goal or the context (or
    // the goal is a branch's): the closing step then proves a goal of its
    // own.
    var goalChanged = ownGoal;
    var ok = true;
    List<int> ids() => [for (final l in locals) l.fvar.id];
    // [t] (open) under the current context's telescope.
    IrTerm closed(IrTerm t, SourceSpan? span) =>
        _finish(_abstractAll(t, ids()), span);
    IrProofSpec? proofOf(ProofStep? step, IrTerm statement, SourceSpan span) =>
        step == null
        ? IrStrategyProof('automatic', const {}, span: span)
        : _proofSpec(step, context: locals, goal: statement);
    for (final s in p.steps) {
      try {
        switch (s) {
          case HaveStep(:final name, :final statement, :final justification):
            final claim = _elab(statement, expected: IrSort.prop);
            _expectProp(claim, statement);
            _defaultLiterals();
            _checkOrderRelations();
            final closedClaim = closed(claim.term, s.span);
            final proof = proofOf(justification, closedClaim, s.span);
            if (proof == null) {
              ok = false;
            } else {
              steps.add(
                IrHave(
                  name.name,
                  closedClaim,
                  proof,
                  id: _hasher.hashSequent(
                    _finishTelescope(locals),
                    closedClaim,
                  ),
                  span: s.span,
                ),
              );
            }
            // Later steps may use this one, as a hypothesis named after it.
            locals.add(
              _push(
                name.name,
                claim.term,
                ContextKind.hypothesis,
                span: name.span,
              ),
            );
          case IntroStep(:final names):
            final before = locals.length;
            for (final n in names) {
              final (local, rest) = _introduce(goal, n);
              locals.add(local);
              goal = rest;
            }
            steps.add(IrIntro(_finishTelescope(locals).sublist(before)));
            goalChanged = true;
          case ObtainStep(
            :final witness,
            :final type,
            :final hypotheses,
            :final statements,
            :final justification,
          ):
            // The witness and each part named once: a repeat would hide the
            // earlier for good (an error, not the shadowing warning).
            final seen = {witness.name};
            for (final h in hypotheses) {
              if (h.name != '_' && !seen.add(h.name)) {
                ok = false;
                sink.add(
                  Diagnostic(
                    SemanticCodes.duplicateStepName,
                    h.span,
                    "'${h.name}' is named twice in this obtain",
                  ),
                );
              }
            }
            final t = _elabType(type);
            final x = _push(
              witness.name,
              t.term,
              ContextKind.variable,
              span: witness.span,
            );
            // Each part under the context and the witness (they are one
            // `∧`: a part does not see the names of those before it).
            final parts = <IrTerm>[];
            for (final statement in statements) {
              final part = _elab(statement, expected: IrSort.prop);
              _expectProp(part, statement);
              parts.add(part.term);
            }
            _defaultLiterals();
            _checkOrderRelations();
            // `P₁ ∧ (P₂ ∧ … Pₙ)`, nested to the right as `∧` parses.
            final fact = parts.reversed.reduce(
              (right, left) => IrBinary(IrBinaryOp.and, left, right),
            );
            // `∃ x : T, P` under the context before the witness.
            final claim = IrQuant(
              IrQuantKind.exists,
              IrBinder(witness.name, closed(t.term, s.span)),
              null,
              _finish(_abstractAll(fact, [...ids(), x.fvar.id]), s.span),
              span: s.span,
            );
            // The claim's own proof is in the context before the witness:
            // out of scope while it is elaborated (a `calc` there must not
            // see it, nor have it shadow a parameter of the same name).
            _locals.remove(x);
            final proof = proofOf(justification, claim, s.span);
            _locals.add(x);
            if (proof == null) {
              ok = false;
            } else {
              steps.add(
                IrObtain(
                  witness.name,
                  [for (final h in hypotheses) h.name],
                  claim,
                  proof,
                  id: _hasher.hashSequent(_finishTelescope(locals), claim),
                  span: s.span,
                ),
              );
            }
            locals.add(x);
            for (final (i, h) in hypotheses.indexed) {
              locals.add(
                _push(h.name, parts[i], ContextKind.hypothesis, span: h.span),
              );
            }
            goalChanged = true;
          case SupposeStep(:final name):
            // A proof by contradiction: the negated goal, then `False`.
            locals.add(
              _push(
                name.name,
                IrUnary(IrUnaryOp.not, _meta.instantiate(goal)),
                ContextKind.hypothesis,
                span: name.span,
              ),
            );
            steps.add(IrSuppose(_finishTelescope(locals).last));
            goal = const IrBoolProp(false);
            goalChanged = true;
          case UseStep(:final witness):
            final head = _goalHead(goal);
            final g = _divisibilityWitness(head) ?? head;
            if (g is! IrQuant ||
                g.kind != IrQuantKind.exists ||
                g.bound != null) {
              _fail(
                TypeCodes.typeMismatch,
                s.span,
                "'use' needs a goal `∃ x: P`, but the goal is "
                '${_pp(_meta.instantiate(goal))}',
              );
            }
            final w = _elab(witness, expected: g.binder.type);
            _defaultLiterals();
            _checkOrderRelations();
            final existential = closed(g, s.span) as IrQuant;
            goal = instantiate(g.body, _meta.instantiate(w.term));
            steps.add(
              IrUse(closed(w.term, s.span), existential, closed(goal, s.span)),
            );
            goalChanged = true;
        }
      } on _ElabError {
        // Reported; later steps that use this one fail quietly with it.
        return null;
      }
    }
    // A `cases`/`split` closing step is elaborated in the context the steps
    // leave (its disjunction and branches mention the claims), so it is
    // planned there, as a goal of its own.
    if (p.conclusion is CasesStep ||
        p.conclusion is SplitStep ||
        p.conclusion is InductionStep ||
        p.conclusion is StrongInductionStep ||
        p.conclusion is ShapeCasesStep ||
        p.conclusion is StructuralInductionStep) {
      goalChanged = true;
    }
    // The goal the steps leave, under the context they leave.
    final finalGoal = closed(goal, p.span);
    final conclusion = p.conclusion == null
        ? IrStrategyProof('automatic', const {}, span: p.span)
        : _proofSpec(p.conclusion!, context: locals, goal: finalGoal);
    if (!ok || conclusion == null) return null;
    return IrStructuredProof(
      steps,
      conclusion,
      goal: goalChanged ? finalGoal : null,
      goalId: goalChanged
          ? _hasher.hashSequent(_finishTelescope(locals), finalGoal)
          : null,
      span: p.span,
    );
  }

  /// `cases h: P ∨ Q` on [goal] (open) under [context]: the disjunction
  /// (proved by `strategy automatic`), then each branch's structured proof
  /// of the goal with `h : P`, then `h : Q`, in context. For [_proofSpec].
  IrCasesProof? _casesProof(CasesStep c, List<_Local> context, IrTerm goal) {
    final d = _elab(c.disjunction, expected: IrSort.prop);
    _expectProp(d, c.disjunction);
    _defaultLiterals();
    _checkOrderRelations();
    final disjunction = _unifier.whnf(_meta.instantiate(d.term));
    if (disjunction is! IrBinary || disjunction.op != IrBinaryOp.or) {
      _fail(
        TypeCodes.typeMismatch,
        c.disjunction.span,
        "'cases' needs a disjunction `P ∨ Q`, but "
        "'${c.disjunction.span.text}' is ${_pp(disjunction)}",
      );
    }
    final ids = [for (final l in context) l.fvar.id];
    final closed = _finish(_abstractAll(disjunction, ids), c.span) as IrBinary;
    IrStructuredProof? branch(IrTerm fact, StructuredProof body) {
      final mark = _locals.length;
      final h = _push(
        c.name.name,
        fact,
        ContextKind.hypothesis,
        span: c.name.span,
      );
      try {
        return _structuredSteps(body, [...context, h], goal, ownGoal: true);
      } finally {
        _locals.removeRange(mark, _locals.length);
      }
    }

    final left = branch(disjunction.left, c.left);
    final right = branch(disjunction.right, c.right);
    if (left == null || right == null) return null;
    return IrCasesProof(
      c.name.name,
      closed,
      IrStrategyProof('automatic', const {}, span: c.span),
      left,
      right,
      disjunctionId: _hasher.hashSequent(_finishTelescope(context), closed),
      span: c.span,
    );
  }

  /// The position in [context] of the induction variable [variable]: a
  /// variable of ℕ that no later entry mentions (Lean would revert such a
  /// hypothesis into the goal, changing the cases' shape), or with
  /// [generalizing] no later variable: a hypothesis may then mention it
  /// (strong induction generalizes it, see [_strongInductionProof]). An
  /// error otherwise, also when an enclosing step consumed it
  /// ([_Local.consumed]: Lean's `match`/`induction` replaced it). Entries
  /// consumed so are not in Lean's context, so they are not checked for
  /// mentions. [what] names the step in the messages (`induction`,
  /// `cases`). For [_inductionProof], [_strongInductionProof] and
  /// [_shapeCasesProof].
  int _inductionVariable(
    Identifier variable,
    List<_Local> context, {
    bool generalizing = false,
    String what = 'induction',
    bool natOnly = true,
  }) {
    // [natOnly] false (since 0.34.0): any variable; the caller checks its
    // type ([_structuralInductionProof], a project inductive).
    final name = variable.name;
    final position = context.lastIndexWhere((l) => l.fvar.name == name);
    if (position < 0) {
      _fail(
        SemanticCodes.unknownName,
        variable.span,
        "'$what' on '$name', which is not in the context",
      );
    }
    final n = context[position];
    if (n.consumed) {
      _fail(
        SemanticCodes.unknownName,
        variable.span,
        "'$what' on '$name', which the enclosing case analysis or induction "
        'replaced',
        hints: ['name the case\'s own variable instead'],
      );
    }
    final type = _unifier.whnf(_meta.instantiate(n.type));
    if (natOnly &&
        (n.kind != ContextKind.variable ||
            type is! IrConst ||
            type.ref != Prelude.nat.ref)) {
      _fail(
        TypeCodes.typeMismatch,
        variable.span,
        "'$what' needs a variable of ℕ, but '$name' is "
        '${n.kind == ContextKind.variable ? 'of type ${_pp(type)}' : 'a hypothesis'}',
      );
    }
    bool mentions(IrTerm t) {
      var found = false;
      visitTerm(_meta.instantiate(t), (x, _) {
        if (x is IrFVar && x.id == n.fvar.id) found = true;
      });
      return found;
    }

    for (final later in context.sublist(position + 1)) {
      if (later.consumed) continue;
      if (generalizing && later.kind == ContextKind.hypothesis) continue;
      if (mentions(later.type)) {
        _fail(
          TypeCodes.typeMismatch,
          variable.span,
          "'$what' on '$name', which '${later.fvar.name}' mentions",
          hints: [
            'state it in the goal instead (`… → …`), and `intro` it in each '
                'case',
          ],
        );
      }
    }
    return position;
  }

  /// `induction n strong, ih:` on [goal] (open) under [context] (since
  /// 0.32.0): `n` a variable of ℕ that no later variable mentions
  /// ([_inductionVariable]); the block proves the goal itself with `ih :
  /// ∀ k ∈ ℕ: k < n → H₁(k) → … → G(k)` in context, `Hᵢ` the hypotheses
  /// that mention `n` (generalized, as Lean's `induction` does: `given: m ≥
  /// 2` stays a hypothesis, and `ih` asks it of `k`). `n` stays nameable:
  /// Lean's case names it again, and the hypotheses too. For [_proofSpec].
  IrStrongInductionProof? _strongInductionProof(
    StrongInductionStep s,
    List<_Local> context,
    IrTerm goal,
  ) {
    final position = _inductionVariable(
      s.variable,
      context,
      generalizing: true,
    );
    final n = context[position];
    final nat = Prelude.nat.term;
    bool mentionsN(IrTerm t) {
      var found = false;
      visitTerm(_meta.instantiate(t), (x, _) {
        if (x is IrFVar && x.id == n.fvar.id) found = true;
      });
      return found;
    }

    // Not the entries an enclosing `cases`/`induction` consumed: Lean
    // reverted them already, and its `ih` does not ask them.
    final generalized = [
      for (var i = position + 1; i < context.length; i++)
        if (!context[i].consumed && mentionsN(context[i].type)) i,
    ];
    // `∀ k: k < n → H₁(k) → … → G(k)`: each of `H₁ … G` with `n`
    // abstracted is itself at the binder (bound variable 0), under `→`s,
    // which bind nothing.
    var premises = _abstractOne(goal, n.fvar.id);
    for (final i in generalized.reversed) {
      premises = IrBinary(
        IrBinaryOp.implies,
        _abstractOne(context[i].type, n.fvar.id),
        premises,
      );
    }
    final hypothesisType = IrQuant(
      IrQuantKind.forall,
      IrBinder('k', nat),
      null,
      IrBinary(
        IrBinaryOp.implies,
        IrBinary(IrBinaryOp.lt, const IrBVar(0, 'k'), n.fvar),
        premises,
      ),
    );
    final mark = _locals.length;
    try {
      final ih = _push(
        s.hypothesis.name,
        hypothesisType,
        ContextKind.hypothesis,
        span: s.hypothesis.span,
      );
      final body = _structuredSteps(
        s.body,
        [...context, ih],
        goal,
        ownGoal: true,
      );
      if (body == null) return null;
      final ids = [for (final l in context) l.fvar.id];
      return IrStrongInductionProof(
        position,
        s.hypothesis.name,
        _finish(_abstractAll(hypothesisType, ids), s.span),
        body,
        generalized: generalized,
        span: s.span,
      );
    } finally {
      _locals.removeRange(mark, _locals.length);
    }
  }

  /// `induction t` on [goal] (open) under [context] (since 0.34.0), `t` a
  /// variable of a project inductive type without parameters or indices,
  /// that no later entry mentions (as for ℕ, [_inductionVariable]); one
  /// block per constructor in order, each proving the goal at `ctor(fields)`
  /// with the fields and an induction hypothesis per recursive field (the
  /// goal at it) in context. `t` is not nameable in the blocks
  /// ([_Local.consumed]), as Lean's `induction` replaces it. For
  /// [_proofSpec].
  /// Whether [variable] names, in [context], a variable of a project
  /// inductive type (since 0.34.0): `induction m` with `zero:` and `succ k,
  /// ih:` is then its constructors' cases (a type of its own with `zero`
  /// and `succ(n)`), not ℕ's. For [_proofSpec], on an [InductionStep].
  bool _projectInductive(Identifier variable, List<_Local> context) {
    final position = context.lastIndexWhere(
      (l) => l.fvar.name == variable.name,
    );
    if (position < 0) return false;
    final type = _unifier.whnf(_meta.instantiate(context[position].type));
    return type is IrConst &&
        type.ref != Prelude.nat.ref &&
        env[type.ref]?.decl is IrInductive;
  }

  IrStructuralInductionProof? _structuralInductionProof(
    StructuralInductionStep s,
    List<_Local> context,
    IrTerm goal,
  ) {
    final name = s.variable.name;
    // Found, not replaced, no later entry mentioning it: as for ℕ.
    final position = _inductionVariable(s.variable, context, natOnly: false);
    final t = context[position];
    final type = _unifier.whnf(_meta.instantiate(t.type));
    final decl = type is IrConst ? env[type.ref]?.decl : null;
    if (t.kind != ContextKind.variable ||
        decl is! IrInductive ||
        decl.params.isNotEmpty ||
        decl.indexed ||
        decl.mutual) {
      _fail(
        TypeCodes.typeMismatch,
        s.variable.span,
        "'induction' with constructor cases needs a variable of an inductive "
        "type without parameters or indices, but '$name' is of type "
        '${_pp(type)}',
        hints: ['on ℕ, the cases are `zero:` and `succ k, ih:`'],
      );
    }
    final constructors = decl.constructors;
    // A recursive occurrence other than a field of the type itself (`f: ℕ →
    // T`, `List(T)`): its recursor's hypotheses are not one per field, so
    // refused, as mutual types are.
    bool mentionsType(IrTerm term) {
      var found = false;
      visitTerm(term, (x, _) {
        if (x is IrConst && x.ref == decl.ref) found = true;
      });
      return found;
    }

    for (final c in constructors) {
      for (final f in c.fields) {
        final ft = f.binder.type;
        final direct = ft is IrConst && ft.ref == decl.ref;
        if (!direct && mentionsType(ft)) {
          _fail(
            TypeCodes.typeMismatch,
            s.variable.span,
            "'induction' on '$name': the field '${f.binder.name}' of "
            "'${c.name}' holds ${decl.ref.name} other than directly (of "
            'type ${_pp(ft)}), which is not supported',
          );
        }
      }
    }
    final expected = constructors.map((c) => c.name).join(', ');
    if (s.cases.length != constructors.length) {
      _fail(
        TypeCodes.typeMismatch,
        s.span,
        "'induction' on '$name' needs a case per constructor of "
        '${decl.ref.name}, in order: $expected',
      );
    }
    final body = _abstractOne(goal, t.fvar.id);
    final ids = [for (final l in context) l.fvar.id];
    final cases = <IrStructuralCase>[];
    var ok = true;
    t.consumed = true;
    try {
      for (final (i, c) in s.cases.indexed) {
        final ctor = constructors[i];
        if (c.constructor.name != ctor.name) {
          _fail(
            TypeCodes.typeMismatch,
            c.constructor.span,
            "case '${c.constructor.name}' where '${ctor.name}' comes: the "
            'cases follow the constructors of ${decl.ref.name} in order '
            '($expected)',
          );
        }
        if (c.bindings.length != ctor.fields.length) {
          _fail(
            TypeCodes.typeMismatch,
            c.constructor.span,
            "'${ctor.name}' has ${ctor.fields.length} field(s), named "
            '${c.bindings.length} here',
          );
        }
        final mark = _locals.length;
        try {
          final fields = <_Local>[];
          final fieldTypes = <IrTerm>[];
          for (final (j, f) in ctor.fields.indexed) {
            final fieldType = instantiateTelescope(f.binder.type, [
              for (final x in fields) x.fvar,
            ]);
            fieldTypes.add(
              _finish(
                _abstractAll(fieldType, [
                  ...ids,
                  for (final x in fields) x.fvar.id,
                ]),
                c.span,
              ),
            );
            fields.add(
              _push(
                c.bindings[j].name,
                fieldType,
                ContextKind.variable,
                span: c.bindings[j].span,
              ),
            );
          }
          final recursive = [
            for (final x in fields)
              if (_unifier.whnf(x.type) case IrConst(:final ref)
                  when ref == decl.ref)
                x,
          ];
          if (c.hypotheses.length != recursive.length) {
            _fail(
              TypeCodes.typeMismatch,
              c.constructor.span,
              "'${ctor.name}' has ${recursive.length} recursive field(s), so "
              '${recursive.length} induction hypothesis name(s), not '
              '${c.hypotheses.length}',
            );
          }
          final hypotheses = <_Local>[];
          final hypothesisTypes = <IrTerm>[];
          for (final (j, r) in recursive.indexed) {
            final ihType = instantiate(body, r.fvar);
            hypothesisTypes.add(
              _finish(
                _abstractAll(ihType, [
                  ...ids,
                  for (final x in fields) x.fvar.id,
                  for (final h in hypotheses) h.fvar.id,
                ]),
                c.span,
              ),
            );
            hypotheses.add(
              _push(
                c.hypotheses[j].name,
                ihType,
                ContextKind.hypothesis,
                span: c.hypotheses[j].span,
              ),
            );
          }
          final constructorRef = ConstRef(
            decl.ref.module,
            '${decl.ref.name}.${ctor.name}',
          );
          final caseGoal = instantiate(
            body,
            mkApps(IrConst(constructorRef), [for (final x in fields) x.fvar]),
          );
          final proof = _structuredSteps(
            c.body,
            [...context, ...fields, ...hypotheses],
            caseGoal,
            ownGoal: true,
          );
          if (proof == null) {
            ok = false;
            continue;
          }
          cases.add(
            IrStructuralCase(
              constructorRef,
              [for (final b in c.bindings) b.name],
              fieldTypes,
              [for (final h in c.hypotheses) h.name],
              hypothesisTypes,
              _finish(
                _abstractAll(caseGoal, [
                  ...ids,
                  for (final x in fields) x.fvar.id,
                  for (final h in hypotheses) h.fvar.id,
                ]),
                c.span,
              ),
              proof,
            ),
          );
        } finally {
          _locals.removeRange(mark, _locals.length);
        }
      }
    } finally {
      t.consumed = false;
    }
    if (!ok) return null;
    return IrStructuralInductionProof(position, decl.ref, cases, span: s.span);
  }

  /// `cases n:` on [goal] (open) under [context] (since 0.33.0): `n` a
  /// variable of ℕ that no later variable mentions ([_inductionVariable]);
  /// each block proves the goal at its shape (`0`, …, `k + c`), with the
  /// hypotheses that mention `n` again at that shape, under their names.
  /// `n` and those hypotheses are not nameable in the blocks
  /// ([_Local.consumed]), as Lean's `match` replaces them. A cast of `n`
  /// (`↑n`) is refused: Lean's goal would state `↑(k + 2)`, not ProofLang's
  /// leaf casts. For [_proofSpec].
  IrShapeCasesProof? _shapeCasesProof(
    ShapeCasesStep s,
    List<_Local> context,
    IrTerm goal,
  ) {
    final position = _inductionVariable(
      s.variable,
      context,
      generalizing: true,
      what: 'cases',
    );
    final n = context[position];
    final nat = Prelude.nat.term;
    bool mentionsN(IrTerm t) {
      var found = false;
      visitTerm(_meta.instantiate(t), (x, _) {
        if (x is IrFVar && x.id == n.fvar.id) found = true;
      });
      return found;
    }

    bool castsN(IrTerm t) {
      var found = false;
      visitTerm(_meta.instantiate(t), (x, _) {
        if (x case IrCoe(term: IrFVar(:final id)) when id == n.fvar.id) {
          found = true;
        }
      });
      return found;
    }

    // Not the entries an enclosing `cases`/`induction` consumed: Lean
    // reverted them already, so `revert` could not name them.
    final generalized = [
      for (var i = position + 1; i < context.length; i++)
        if (!context[i].consumed && mentionsN(context[i].type)) i,
    ];
    if (castsN(goal) || generalized.any((i) => castsN(context[i].type))) {
      _fail(
        TypeCodes.typeMismatch,
        s.variable.span,
        "'cases ${s.variable.name}:' on a goal that casts '${s.variable.name}' "
        'to another number type',
        hints: ['use `induction` (its `succ` case handles the cast)'],
      );
    }
    final ids = [for (final l in context) l.fvar.id];
    final consumed = [n, for (final i in generalized) context[i]];
    // Each flag as it was, restored afterwards: all are false today
    // ([_inductionVariable] refuses a consumed `n`, and [generalized] skips
    // consumed entries), but an enclosing step's hiding must survive.
    final wasConsumed = [for (final l in consumed) l.consumed];
    final cases = <IrShapeCase>[];
    var ok = true;
    for (final l in consumed) {
      l.consumed = true;
    }
    try {
      final c = s.numerals.length;
      for (var i = 0; i <= c; i++) {
        final mark = _locals.length;
        try {
          final last = i == c;
          final k = last
              ? _push(
                  s.predecessor.name,
                  nat,
                  ContextKind.variable,
                  span: s.predecessor.span,
                )
              : null;
          final value = last
              ? IrBinary(IrBinaryOp.add, k!.fvar, IrNatLit(BigInt.from(c), nat))
              : IrNatLit(BigInt.from(i), nat);
          IrTerm at(IrTerm t) => instantiate(_abstractOne(t, n.fvar.id), value);
          final scope = [...ids, ?k?.fvar.id];
          final again = <_Local>[];
          final types = <IrTerm>[];
          for (final g in generalized) {
            final type = at(context[g].type);
            types.add(
              _finish(
                _abstractAll(type, [
                  ...scope,
                  for (final h in again) h.fvar.id,
                ]),
                s.span,
              ),
            );
            again.add(_push(context[g].name, type, ContextKind.hypothesis));
          }
          final caseGoal = at(goal);
          final proof = _structuredSteps(
            last ? s.rest : s.numerals[i],
            [...context, ?k, ...again],
            caseGoal,
            ownGoal: true,
          );
          if (proof == null) {
            ok = false;
            continue;
          }
          cases.add(
            IrShapeCase(
              types,
              _finish(
                _abstractAll(caseGoal, [
                  ...scope,
                  for (final h in again) h.fvar.id,
                ]),
                s.span,
              ),
              proof,
            ),
          );
        } finally {
          _locals.removeRange(mark, _locals.length);
        }
      }
    } finally {
      for (final (i, l) in consumed.indexed) {
        l.consumed = wasConsumed[i];
      }
    }
    if (!ok) return null;
    return IrShapeCasesProof(
      position,
      generalized,
      s.predecessor.name,
      nat,
      cases,
      span: s.span,
    );
  }

  /// `induction n` on [goal] (open) under [context] (since 0.31.0): `n` a
  /// variable of ℕ in [context] that no later entry mentions (Lean would
  /// revert such a hypothesis into the goal, changing the cases' shape);
  /// the goal at `0` proved by the `zero:` block, at `k + 1` by the `succ
  /// k, ih:` block with `k : ℕ` and `ih` (the goal at `k`) in context. `n`
  /// stays in each case's context, unused. For [_proofSpec].
  IrInductionProof? _inductionProof(
    InductionStep s,
    List<_Local> context,
    IrTerm goal,
  ) {
    final position = _inductionVariable(s.variable, context);
    final n = context[position];
    final nat = Prelude.nat.term;
    // The goal as a function of `n`, at 0, at k and at k + 1.
    final body = _abstractOne(goal, n.fvar.id);
    IrTerm at(IrTerm value) => instantiate(body, value);
    final ids = [for (final l in context) l.fvar.id];
    final zeroGoal = at(IrNatLit(BigInt.zero, nat));
    // `n` is not nameable in either case ([_Local.consumed]), as in Lean:
    // a step mentioning it would be accepted here and fail there. (So
    // `succ n, ih` reusing its name shadows nothing either.)
    n.consumed = true;
    try {
      return _inductionCases(s, context, position, goal, body, ids, zeroGoal);
    } finally {
      n.consumed = false;
    }
  }

  /// The two cases of [_inductionProof], on the variable at [position] of
  /// [context]: [goal] is the goal (open), [body] it as a function of the
  /// variable (bound variable 0), [zeroGoal] it at 0, [ids] the context's
  /// variables.
  IrInductionProof? _inductionCases(
    InductionStep s,
    List<_Local> context,
    int position,
    IrTerm goal,
    IrTerm body,
    List<int> ids,
    IrTerm zeroGoal,
  ) {
    final n = context[position];
    final nat = Prelude.nat.term;
    IrTerm at(IrTerm value) => instantiate(body, value);
    final mark = _locals.length;
    final IrStructuredProof? zero;
    try {
      zero = _structuredSteps(s.zero, [...context], zeroGoal, ownGoal: true);
    } finally {
      _locals.removeRange(mark, _locals.length);
    }
    final IrStructuredProof? succ;
    final IrTerm hypothesisType, succGoal;
    try {
      final k = _push(
        s.predecessor.name,
        nat,
        ContextKind.variable,
        span: s.predecessor.span,
      );
      hypothesisType = at(k.fvar);
      final ih = _push(
        s.hypothesis.name,
        hypothesisType,
        ContextKind.hypothesis,
        span: s.hypothesis.span,
      );
      // `↑n` becomes `↑k + 1`, not `↑(k + 1)`: casts at the leaves, as the
      // elaborator writes them everywhere else, so `ih`'s `↑k` and the
      // goal's are one atom of the arithmetic. Only a cast of `n` itself:
      // a cast of a compound term (`↑(2 * n)`, from a function's argument)
      // stays whole. Lean's goal states `↑(k + 1)`: the codegen rewrites
      // exactly those by `Nat.cast_succ` ([IrInductionProof.castsPushed]).
      var castsPushed = false;
      final leafCasts = transformTerm(_meta.instantiate(goal), (t, _) {
        if (t case IrCoe(term: IrFVar(:final id), :final targetType)
            when id == n.fvar.id) {
          castsPushed = true;
          return IrBinary(
            IrBinaryOp.add,
            IrCoe(k.fvar, targetType),
            IrNatLit(BigInt.one, targetType),
          );
        }
        return null;
      });
      succGoal = instantiate(
        _abstractOne(leafCasts, n.fvar.id),
        IrBinary(IrBinaryOp.add, k.fvar, IrNatLit(BigInt.one, nat)),
      );
      succ = _structuredSteps(
        s.succ,
        [...context, k, ih],
        succGoal,
        ownGoal: true,
      );
      if (zero == null || succ == null) return null;
      return IrInductionProof(
        position,
        s.predecessor.name,
        s.hypothesis.name,
        nat,
        _finish(_abstractAll(zeroGoal, ids), s.span),
        _finish(_abstractAll(hypothesisType, [...ids, k.fvar.id]), s.span),
        _finish(
          _abstractAll(succGoal, [...ids, k.fvar.id, ih.fvar.id]),
          s.span,
        ),
        zero,
        succ,
        castsPushed: castsPushed,
        span: s.span,
      );
    } finally {
      _locals.removeRange(mark, _locals.length);
    }
  }

  /// `split` on [goal] (open) under [context]: an `A ∧ B` goal as `A` and
  /// `B`, an `A ↔ B` one as `A → B` and `B → A` (definitions at the head
  /// unfolded), each part proved by its branch. For [_proofSpec].
  IrSplitProof? _splitProof(SplitStep s, List<_Local> context, IrTerm goal) {
    final g = _goalHeadOf(goal);
    final (IrTerm, IrTerm, bool) parts = switch (g) {
      IrBinary(op: IrBinaryOp.and, :final left, :final right) => (
        left,
        right,
        false,
      ),
      IrBinary(op: IrBinaryOp.iff, :final left, :final right) => (
        IrBinary(IrBinaryOp.implies, left, right),
        IrBinary(IrBinaryOp.implies, right, left),
        true,
      ),
      _ => _fail(
        TypeCodes.typeMismatch,
        s.span,
        "'split' needs a goal `A ∧ B` or `A ↔ B`, but the goal is "
        '${_pp(_meta.instantiate(goal))}',
      ),
    };
    IrStructuredProof? branch(IrTerm part, StructuredProof body) {
      final mark = _locals.length;
      try {
        return _structuredSteps(body, [...context], part, ownGoal: true);
      } finally {
        _locals.removeRange(mark, _locals.length);
      }
    }

    final left = branch(parts.$1, s.left);
    final right = branch(parts.$2, s.right);
    if (left == null || right == null) return null;
    final ids = [for (final l in context) l.fvar.id];
    return IrSplitProof(
      _finish(_abstractAll(parts.$1, ids), s.span),
      _finish(_abstractAll(parts.$2, ids), s.span),
      left,
      right,
      iff: parts.$3,
      span: s.span,
    );
  }

  /// The most definitions [_goalHead] and [_goalHeadOf] unfold at a goal's
  /// head. Far more than a statement nests (`ConvergesTo` is one); a bound
  /// at all because a recursive definition at the head would unfold
  /// without end.
  static const _maxGoalUnfoldings = 16;

  /// [goal] (open) with project definitions at its head unfolded until it
  /// shows `∧` or `↔` (or anything [_goalHead] stops at). For [_splitProof].
  IrTerm _goalHeadOf(IrTerm goal) {
    var g = _unifier.whnf(_meta.instantiate(goal));
    for (var unfolded = 0; unfolded < _maxGoalUnfoldings; unfolded++) {
      if (g is IrBinary && (g.op == IrBinaryOp.and || g.op == IrBinaryOp.iff)) {
        return g;
      }
      final next = _goalHead(g);
      if (identical(next, g)) return g;
      g = next;
    }
    return g;
  }

  /// [goal] (open) with its leading binder introduced as [name]: the new
  /// local (a variable for `∀ x`, a hypothesis for a premise `A →`) and the
  /// goal after it. A bounded `∀ x ∈ S, P` leaves `x ∈ S → P`, so the next
  /// name is the membership, as in Lean. For `intro` ([_structuredProof]);
  /// an error when the goal has no leading binder.
  (_Local, IrTerm) _introduce(IrTerm goal, Identifier name) {
    final g = _goalHead(goal);
    switch (g) {
      case IrQuant(kind: IrQuantKind.forall, :final binder, :final bound):
        final x = _push(
          name.name,
          binder.type,
          ContextKind.variable,
          span: name.span,
        );
        final body = instantiate(g.body, x.fvar);
        return (
          x,
          bound == null
              ? body
              : IrBinary(
                  IrBinaryOp.implies,
                  IrBinary(IrBinaryOp.mem, x.fvar, bound),
                  body,
                ),
        );
      case IrBinary(op: IrBinaryOp.implies, :final left, :final right):
        return (
          _push(name.name, left, ContextKind.hypothesis, span: name.span),
          right,
        );
      case IrPi(:final binder, :final body):
        final x = _push(
          name.name,
          binder.type,
          ContextKind.variable,
          span: name.span,
        );
        return (x, instantiate(body, x.fvar));
      default:
        _fail(
          TypeCodes.typeMismatch,
          name.span,
          "nothing to introduce as '${name.name}': the goal is "
          '${_pp(_meta.instantiate(goal))}',
          hints: ['`intro` takes the variables of `∀` and the premises of `→`'],
        );
    }
  }

  /// [goal] with project definitions at its head unfolded until it shows a
  /// quantifier, an implication or a Π (`ConvergesTo(u, a)` is its `∀ ε`),
  /// as Lean's `intro` and `refine ⟨_, ?_⟩` see through them. For
  /// [_introduce] and `use`.
  IrTerm _goalHead(IrTerm goal) {
    var g = _unifier.whnf(_meta.instantiate(goal));
    for (var unfolded = 0; unfolded < _maxGoalUnfoldings; unfolded++) {
      if (g is IrQuant || g is IrPi) return g;
      if (g is IrBinary && g.op == IrBinaryOp.implies) return g;
      final args = <IrTerm>[];
      var head = g;
      while (head is IrApp) {
        args.insert(0, head.arg);
        head = head.fn;
      }
      if (head is! IrConst) return g;
      final d = env[head.ref]?.decl;
      if (d is! IrDefinition || d.params.length != args.length) return g;
      g = _unifier.whnf(instantiateTelescope(d.value, args));
    }
    return g;
  }

  /// The goal `a ∣ b` (open) as the `∃ c: b = a * c` it unfolds to in Lean
  /// (`Nat.instDvd`, `Int.instDvd`), for `use` (since 0.30.0); null when
  /// [g] is no divisibility, or the number type of neither side is evident
  /// from its shape ([_evidentNumberType]; both sides have one type, `2 ∣
  /// n` shows it on the right). Lean's `refine ⟨w, ?_⟩` and the native
  /// `Exists.intro` both take the goal so, by unfolding.
  IrTerm? _divisibilityWitness(IrTerm g) {
    if (g is! IrBinary || g.op != IrBinaryOp.dvd) return null;
    final type = _evidentNumberType(g.left) ?? _evidentNumberType(g.right);
    if (type == null) return null;
    return IrQuant(
      IrQuantKind.exists,
      IrBinder('c', type),
      null,
      IrBinary(
        IrBinaryOp.eq,
        g.right,
        IrBinary(IrBinaryOp.mul, g.left, const IrBVar(0, 'c')),
      ),
    );
  }

  /// The type of the open term [t] when its shape shows it: a local's
  /// declared type, through arithmetic (`+ - * / %`: either operand's, the
  /// left first, as both have the result's type; `^`: the base's, as the
  /// exponent is ℕ), negation and casts. For [_divisibilityWitness]; a
  /// numeral or an application gives null.
  IrTerm? _evidentNumberType(IrTerm t) => switch (t) {
    IrFVar(:final id) => [
      for (final l in _locals)
        if (l.fvar.id == id) l.type,
    ].lastOrNull,
    IrBinary(op: IrBinaryOp.pow, :final left) => _evidentNumberType(left),
    IrBinary(:final op, :final left, :final right)
        when const {
          IrBinaryOp.add,
          IrBinaryOp.sub,
          IrBinaryOp.mul,
          IrBinaryOp.div,
          IrBinaryOp.mod,
        }.contains(op) =>
      _evidentNumberType(left) ?? _evidentNumberType(right),
    IrUnary(op: IrUnaryOp.neg, :final operand) => _evidentNumberType(operand),
    IrCoe(:final targetType) => targetType,
    _ => null,
  };

  /// [theorem]'s context reopened as locals (a fresh elaboration state),
  /// for steps that elaborate terms in it.
  List<_Local> _reopenContext(IrTheorem theorem) {
    _begin(theorem.ref.name);
    final locals = <_Local>[];
    for (final e in theorem.context) {
      locals.add(
        _push(
          e.binder.name,
          instantiateTelescope(e.binder.type, [for (final l in locals) l.fvar]),
          e.kind,
        )..implicit = e.binder.info == BinderInfo.implicit,
      );
    }
    return locals;
  }

  /// A calculation proving [goal] (under [context]'s telescope): each link
  /// is elaborated as the proposition `tᵢ opᵢ tᵢ₊₁`, the relations must
  /// compose, and the composite must be exactly the goal. Reports and
  /// returns null otherwise.
  IrCalcProof? _calcProof(CalcStep c, List<_Local> context, IrTerm goal) {
    final ids = [for (final l in context) l.fvar.id];
    final telescope = _finishTelescope(context);
    // Each term is elaborated once, all in one session, each expected to
    // have the previous term's type: `1 * 1` after `x * x` is real, as it
    // is in the chain (elaborating each link apart would default it to ℕ).
    final terms = <IrTerm>[];
    final ops = <IrBinaryOp>[];
    // The chain's terms' type, which its order relations compare at (since
    // 0.115.0, [IrBinary.at]); finished as the terms are.
    IrTerm? chainType;
    try {
      var previous = _elab(c.first);
      final elaborated = [previous.term];
      for (final link in c.links) {
        final op = _calcOp(link.op);
        final next = _elab(
          link.term,
          expected: op == IrBinaryOp.iff ? IrSort.prop : previous.type,
        );
        if (!_unifier.unify(next.type, previous.type)) {
          _fail(
            TypeCodes.typeMismatch,
            link.term.span,
            "'${link.term.span.text}' has type ${_pp(next.type)}, but the "
            'previous term has type ${_pp(previous.type)}',
          );
        }
        elaborated.add(next.term);
        ops.add(op);
        previous = next;
      }
      _defaultLiterals();
      _checkOrderRelations();
      for (final t in elaborated) {
        terms.add(_finish(_abstractAll(t, ids), c.span));
      }
      chainType = _finish(_abstractAll(previous.type, ids), c.span);
    } on _ElabError {
      return null;
    }
    final proofs = <IrProofSpec>[];
    final linkIds = <String>[];
    for (var i = 0; i < ops.length; i++) {
      final link = c.links[i];
      final closed = IrBinary(
        ops[i],
        terms[i],
        terms[i + 1],
        at: ops[i].isOrder ? chainType : null,
      );
      linkIds.add(_hasher.hashSequent(telescope, closed));
      final proof = link.justification == null
          ? IrStrategyProof('automatic', const {}, span: link.span)
          : _proofSpec(link.justification!, context: context, goal: closed);
      if (proof == null) return null;
      proofs.add(proof);
    }
    final composite = _composeRelations(ops);
    if (composite == null) {
      sink.report(
        SemanticCodes.unsupportedConstruct,
        c.span,
        'the calculation mixes relations that do not compose '
        '(${ops.map((o) => o.symbol).join(', ')})',
        hints: [
          'chain `=` with any one relation, `<`/`≤` together, `>`/`≥` '
              'together, or `⊆`, `∣`, `↔` with themselves',
        ],
      );
      return null;
    }
    // Lean's `calc` composes two `⊆` by a `Trans` instance, which Mathlib
    // has for sets, Finsets and lists but not for multisets.
    if (ops.where((o) => o == IrBinaryOp.subset).length > 1 &&
        _collectionOf(chainType)?.collection == 'Multiset') {
      sink.report(
        SemanticCodes.unsupportedConstruct,
        c.span,
        'a calculation cannot chain `⊆` between multisets: Mathlib has no '
        '`Trans` instance for it',
        hints: ['prove it with `by: exact Multiset.Subset.trans h k`'],
      );
      return null;
    }
    final proved = IrBinary(
      composite,
      terms.first,
      terms.last,
      at: composite.isOrder ? chainType : null,
    );
    // Equal as written, and, for an order relation, at a type of the same
    // order as the goal's (since 0.115.0: `==` leaves the type out).
    final goalAt = goal is IrBinary ? goal.at : null;
    final sameOrder =
        !composite.isOrder ||
        goalAt == null ||
        !_unifier.dualParityDiffers(chainType, goalAt);
    if (proved != goal || !sameOrder) {
      sink.report(
        TypeCodes.typeMismatch,
        c.span,
        'the calculation proves ${_printer.sequent(telescope, proved)}, '
        'but the goal is ${_printer.sequent(telescope, goal)}',
        hints: ['start at the goal\'s left side and end at its right side'],
      );
      return null;
    }
    return IrCalcProof(terms, ops, proofs, linkIds, span: c.span);
  }

  /// A universe level: a universe variable (any name: universes have their
  /// own namespace, and a declaration's variables are the ones it uses),
  /// a natural, `l + n`, or `max(l₁, l₂)`.
  IrLevel _level(Expr e) {
    switch (e) {
      case NameExpr(:final name):
        // The declaration's own universe variable: rigid in unification
        // (`Unifier.ownLevels`), unlike a used constant's.
        _unifier.ownLevels.add(name);
        return LevelParam(name);
      case NatLiteral(:final value):
        return LevelNat(value.toInt());
      case BinaryExpr(
        op: BinaryOperator.add,
        :final left,
        right: NatLiteral(:final value),
      ):
        var l = _level(left);
        for (var i = 0; i < value.toInt(); i++) {
          l = l.succ();
        }
        return l;
      case CallExpr(callee: NameExpr(name: 'max'), :final args)
          when args.length == 2:
        return IrLevel.max(_level(args[0]), _level(args[1]));
      default:
        _fail(
          SemanticCodes.unsupportedConstruct,
          e.span,
          "'${e.span.text}' is not a universe level",
          hints: ['levels are `u`, `0`, `u + 1` or `max(u, v)`'],
        );
    }
  }

  /// The IR relation of a calculation line (the parser admits only these).
  static IrBinaryOp _calcOp(BinaryOperator op) => switch (op) {
    BinaryOperator.eq => IrBinaryOp.eq,
    BinaryOperator.lt => IrBinaryOp.lt,
    BinaryOperator.le => IrBinaryOp.le,
    BinaryOperator.gt => IrBinaryOp.gt,
    BinaryOperator.ge => IrBinaryOp.ge,
    BinaryOperator.subset => IrBinaryOp.subset,
    BinaryOperator.divides => IrBinaryOp.dvd,
    BinaryOperator.iff => IrBinaryOp.iff,
    _ => throw StateError('not a calculation relation: $op'),
  };

  /// The relation a chain of [ops] proves, or null if they do not compose:
  /// `=` is neutral; `<`/`≤` give `<` if any link is strict, else `≤` (and
  /// dually `>`/`≥`); `⊆`, `∣` and `↔` compose with themselves.
  static IrBinaryOp? _composeRelations(List<IrBinaryOp> ops) {
    IrBinaryOp result = IrBinaryOp.eq;
    for (final op in ops) {
      if (op == IrBinaryOp.eq) continue;
      if (result == IrBinaryOp.eq) {
        result = op;
        continue;
      }
      final pair = {result, op};
      if (pair.every((o) => o == IrBinaryOp.lt || o == IrBinaryOp.le)) {
        result = pair.contains(IrBinaryOp.lt) ? IrBinaryOp.lt : IrBinaryOp.le;
      } else if (pair.every((o) => o == IrBinaryOp.gt || o == IrBinaryOp.ge)) {
        result = pair.contains(IrBinaryOp.gt) ? IrBinaryOp.gt : IrBinaryOp.ge;
      } else if (result != op) {
        return null;
      }
    }
    return result;
  }

  static Duration _duration(BigInt amount, DurationUnit unit) {
    final n = amount.toInt();
    return switch (unit) {
      DurationUnit.ms => Duration(milliseconds: n),
      DurationUnit.s => Duration(seconds: n),
      DurationUnit.m => Duration(minutes: n),
      DurationUnit.h => Duration(hours: n),
    };
  }

  // =====================================================================
  // Local context and telescopes
  // =====================================================================

  _Local _push(
    String name,
    IrTerm type,
    ContextKind kind, {
    SourceSpan? span,
    IrTerm? bound,
  }) {
    if (span != null && _lookupLocal(name) != null && name != '_') {
      sink.add(
        Diagnostic(
          SemanticCodes.shadowedName,
          span,
          "'$name' shadows an outer variable of the same name",
        ),
      );
    }
    final local = _Local(
      IrFVar(_nextFVarId++, name, span: span),
      type,
      kind,
      span: span,
      bound: bound,
    );
    _locals.add(local);
    _localTypesCache[local.fvar.id] = type;
    return local;
  }

  _Local? _lookupLocal(String name) {
    // `_` binds nothing nameable: a wildcard is never referenced.
    if (name == '_') return null;
    for (var i = _locals.length - 1; i >= 0; i--) {
      // A consumed `induction` variable hides nothing outer either: Lean
      // has no `n` there at all, so neither does ProofLang.
      if (_locals[i].name == name) {
        return _locals[i].consumed ? null : _locals[i];
      }
    }
    return null;
  }

  /// Runs [body] with the locals pushed inside it removed afterwards.
  T _scoped<T>(T Function() body) {
    final mark = _locals.length;
    try {
      return body();
    } finally {
      _locals.removeRange(mark, _locals.length);
    }
  }

  /// Pushes a declaration's parameters, preceded by its auto-bound type
  /// variables: a Greek letter (`α`, `β₁`, `γ'`) used in the signature
  /// [signature] but bound nowhere in it and not a global name becomes an
  /// implicit `{α: Type}` parameter, as Lean's auto-bound implicits do
  /// (`doc/type_system.md` §3). Restricting it to Greek letters keeps a
  /// misspelt ordinary name an error (`PL2006`), never a silent variable.
  List<_Local> _pushParams(
    List<Binder>? params, {
    List<Object?> signature = const [],
  }) => [
    for (final name in _autoBound([params, ...signature]))
      _push(name, IrSort.type, ContextKind.variable)..implicit = true,
    for (final b in params ?? const <Binder>[])
      ..._pushBinder(b, hypothesesForSets: true),
  ];

  /// The auto-bound type variables of [nodes], in order of first use.
  List<String> _autoBound(List<Object?> nodes) {
    final used = <String>[];
    final bound = <String>{};
    void walk(Object? node) {
      switch (node) {
        case NameExpr(:final name):
          if (!used.contains(name)) used.add(name);
        case Binder(:final names):
          bound.addAll(names.map((n) => n.name));
          walk(node.domain);
        case AstNode():
          node.fields.values.forEach(walk);
        case List():
          node.forEach(walk);
      }
    }

    nodes.forEach(walk);
    return [
      for (final name in used)
        if (_isGreekTypeVariable(name) &&
            !bound.contains(name) &&
            _lookupLocal(name) == null &&
            !_isGlobalName(name))
          name,
    ];
  }

  /// One Greek lower-case letter (λ excepted: it is the lambda token),
  /// optionally followed by digits, subscripts or primes.
  static final _greekTypeVariable = RegExp(
    r"^[α-κμ-ω][0-9₀-₉']*$",
    unicode: true,
  );

  static bool _isGreekTypeVariable(String name) =>
      _greekTypeVariable.hasMatch(name);

  /// Whether [name] resolves to a module-level, imported or std name.
  bool _isGlobalName(String name) =>
      _own.containsKey(name) ||
      module.imports.any((m) => env.exportsOf(m).containsKey(name)) ||
      Prelude.provides(name);

  /// Pushes the locals a binder introduces. With [hypothesesForSets], a
  /// membership binder over a *set* adds a hypothesis `hx : x ∈ S` after
  /// each variable (declaration parameters and `given:`), whereas
  /// quantifiers keep the set as their bound instead.
  ///
  /// A binder whose type is a class's is an instance (language spec §4),
  /// since 0.71.0 a class of propositions's too (`h: Fact(p)`,
  /// `Nonempty(α)`), as Lean's `[h : Fact p]`. So an extern's explicit
  /// Lean argument of a class (`Classical.choice : Nonempty α → α`) has no
  /// ProofLang spelling, as for any class: its import is dropped by the
  /// self-check, and a hand-written one fails Lean's signature check.
  List<_Local> _pushBinder(
    Binder b, {
    required bool hypothesesForSets,
    IrTerm? expectedType,
  }) {
    final pushed = <_Local>[];
    switch (b.kind) {
      case BinderKind.membership:
        final (:type, :bound, :finite, :isSet) = _membershipDomain(b.domain!);
        for (final n in b.names) {
          final v = _push(
            n.name,
            type,
            ContextKind.variable,
            span: n.span,
            bound: hypothesesForSets ? null : bound,
          );
          v
            ..boundIsFinite = finite
            ..boundIsSet = isSet;
          pushed.add(v);
          if (bound != null && hypothesesForSets) {
            pushed.add(
              _push(
                'h${n.name}',
                IrBinary(IrBinaryOp.mem, v.fvar, bound, span: b.span),
                ContextKind.hypothesis,
              ),
            );
          }
        }
      case BinderKind.typed:
        final (:term, :sort) = _elabType(b.domain!);
        // `[i: C] → β` (since 0.109.0): only a class has instances to
        // search for, as in Lean (`[x : α]` at a non-class is an error).
        if (b.instance && !_isClassApp(term)) {
          _fail(
            TypeCodes.typeMismatch,
            b.domain!.span,
            "an instance binder needs a class, but ${_pp(term)} is not one",
            hints: ['write (x: T) → … for an explicit parameter'],
          );
        }
        // A class first: a class of propositions (`Fact(p)`, `Nonempty(α)`)
        // is an instance too (since 0.71.0; it was a hypothesis). Not when
        // written explicit, `(s: Setoid(α))`, nor implicit, `{ra:
        // Setoid(α)}` (Lean's `{ra : Setoid α}`, filled by unification, not
        // search: `Quotient.congr`'s; since 0.77.0).
        final kind = _isClassApp(term) && !b.explicit && !b.implicit
            ? ContextKind.instance
            : (sort.isProp ? ContextKind.hypothesis : ContextKind.variable);
        for (final n in b.names) {
          pushed.add(
            _push(n.name, term, kind, span: n.span)
              ..implicit = b.implicit
              ..strict = b.strict,
          );
        }
      case BinderKind.untyped:
        for (final n in b.names) {
          pushed.add(
            _push(
              n.name,
              expectedType ?? _meta.fresh(),
              ContextKind.variable,
              span: n.span,
            ),
          );
        }
      case BinderKind.relation:
        // `x > e`: `x` has `e`'s type (or, for `x ∉ S`, S's element type),
        // and the relation becomes a condition on `x` — a hypothesis for
        // parameters, or part of the body for quantifiers, exactly as Lean
        // unfolds its binder predicates.
        final bound = _elab(b.domain!);
        final op = _relationOp(b.relation!);
        final type = switch (op) {
          IrBinaryOp.notMem => _requireSet(bound, b.domain!, membership: true),
          _ => bound.type,
        };
        for (final n in b.names) {
          final v = _push(n.name, type, ContextKind.variable, span: n.span);
          final condition = IrBinary(
            op,
            v.fvar,
            bound.term,
            // An order relation's type, as a comparison's (since 0.115.0,
            // [IrBinary.at]): the bound variable's.
            at: op.isOrder ? type : null,
            span: b.span,
          );
          if (hypothesesForSets) {
            pushed
              ..add(v)
              ..add(_push('h${n.name}', condition, ContextKind.hypothesis));
          } else {
            v.condition = condition;
            pushed.add(v);
          }
        }
    }
    return pushed;
  }

  static IrBinaryOp _relationOp(BinaryOperator op) => switch (op) {
    BinaryOperator.lt => IrBinaryOp.lt,
    BinaryOperator.le => IrBinaryOp.le,
    BinaryOperator.gt => IrBinaryOp.gt,
    BinaryOperator.ge => IrBinaryOp.ge,
    BinaryOperator.neq => IrBinaryOp.ne,
    BinaryOperator.notMem => IrBinaryOp.notMem,
    BinaryOperator.subset => IrBinaryOp.subset,
    _ => throw StateError('not a binder relation: $op'),
  };

  /// `x ∈ D`: if `D` is a type, `x : D`; if `D : Set α`, `x : α` bounded by
  /// `D` (`doc/semantic_model.md` §3).
  ///
  /// [finite] says the bound is a `Finset`, which set builders over it need
  /// (they become `Finset.filter`, keeping the result finite); [isSet] that
  /// it is a `Set` or a `Finset`, which a set image needs
  /// ([_Local.boundIsSet]).
  ({IrTerm type, IrTerm? bound, bool finite, bool isSet}) _membershipDomain(
    Expr domain,
  ) {
    final d = _elab(domain);
    final dt = _unifier.whnf(_meta.instantiate(d.type));
    if (dt is IrSort) {
      return (type: d.term, bound: null, finite: false, isSet: false);
    }
    if (_collection(dt) case (:final element, :final finite)) {
      return (type: element, bound: d.term, finite: finite, isSet: true);
    }
    if (_membershipElement(dt) ?? _globalMembershipElement(dt)
        case final element?) {
      return (type: element, bound: d.term, finite: false, isSet: false);
    }
    _fail(
      TypeCodes.notASetOrType,
      domain.span,
      "'${domain.span.text}' has type ${_pp(d.type)}, which is neither a "
      'type nor a set',
      hints: ['write `x ∈ T` for a type T, or `x ∈ S` for S : Set(α)'],
    );
  }

  /// `α` if [type] is a collection of α — `Set α` or `Finset α`. Membership,
  /// bounded binders, ⊆ ∪ ∩ \ and builders accept both; each operation
  /// keeps its operand's own collection type.
  IrTerm? _setElement(IrTerm type) => _collection(type)?.element;

  /// Mathlib's `abbrev`s of a set, by Lean name: `SetRel α β` is `Set (α ×
  /// β)`. Lean's search sees through an `abbrev`, so its `∈`, `⊆` and the
  /// like are the set's. Named, as an extern does not say whether its
  /// `unfolds to` is an `abbrev`'s: another type may be a set by definition
  /// and have a `Membership` of its own (`Language α`). For [_collection].
  /// Since 0.151.0 also a first-order `Theory`, a set of sentences.
  static const _setAbbreviations = {'SetRel', 'FirstOrder.Language.Theory'};

  /// The element type of `Set α` / `Finset α`, and whether it is finite;
  /// since 0.141.0 also of a type that abbreviates a set
  /// ([_setAbbreviations]), by its unfolding.
  ({IrTerm element, bool finite})? _collection(IrTerm type) {
    var t = _unifier.whnf(type);
    if (appSpine(t).$1 case IrConst(:final ref)
        when _setAbbreviations.contains(env.leanName(ref))) {
      t = _unifier.whnfUnfolded(t);
    }
    if (t is IrApp) {
      final fn = _unifier.whnf(t.fn);
      if (fn is IrConst && fn.ref == Prelude.set.ref) {
        return (element: t.arg, finite: false);
      }
      if (fn is IrConst && fn.ref == Prelude.finset.ref) {
        return (element: t.arg, finite: true);
      }
    }
    return null;
  }

  IrTerm _setOf(IrTerm element) => IrApp(Prelude.set.term, element);

  /// The element type `α` of a collection of [type] that is neither a set
  /// nor a Finset (since 0.71.0): when an instance of Lean's `Membership(α,
  /// T)` (an `extern class`) with `T` [type] is in scope, as in Mathlib's
  /// theorems over any collection (`[Membership α β] (s : β)`, `a ∈ s`).
  /// Lean finds that instance for `∈` the same way; ProofLang's `∈` drops
  /// it as it drops a set's. The latest such instance first; null if none.
  /// Used by [_requireSet] (`a ∈ s`) and [_membershipDomain] (`∀ a ∈ s`).
  IrTerm? _membershipElement(IrTerm type) {
    // A collection type not known yet would unify with any instance's: the
    // latest one in scope is no reason to pick it.
    if (appSpine(_unifier.whnf(_meta.instantiate(type))).$1 is IrMVar) {
      return null;
    }
    for (final l in _locals.reversed) {
      // However it is bound (since 0.135.0), as in [_setLikeElement].
      final (head, args) = appSpine(_unifier.whnf(_meta.instantiate(l.type)));
      if (head is! IrConst || args.length != 2) continue;
      final extern = env.extern(head.ref);
      if (extern == null ||
          !extern.isClass ||
          extern.leanName != 'Membership') {
        continue;
      }
      // A failed unification assigns nothing (since 0.69.0). As instance
      // search: through no definition (since 0.78.0), as Lean finds no
      // `Membership α (Coll α)` for a `def Coll α := Set α`.
      if (_unifier.unifyReducible(args[1], type)) return args[0];
    }
    return null;
  }

  /// The element type `A` of [type] when an instance of Mathlib's
  /// `SetLike(type, A)` is in scope (since 0.135.0), as in its theorems over
  /// any kind of subobject (`[SetLike S G] [SubgroupClass S G] (K : S)`, `a
  /// ∈ K`): `SetLike.instMembership` then gives Lean its `∈`. It gives no
  /// `⊆ ∪ ∩ \`, so apart from [_membershipElement], whose instances come
  /// first in Lean's search too (this one goes through a global one). The
  /// latest such instance first; null if none. For [_globalMembershipElement].
  IrTerm? _setLikeElement(IrTerm type) {
    // As in [_membershipElement]: a type not known yet matches any instance.
    if (appSpine(_unifier.whnf(_meta.instantiate(type))).$1 is IrMVar) {
      return null;
    }
    for (final l in _locals.reversed) {
      // However it is bound: Lean takes any local of a class type as an
      // instance (`∀ {x: SetLike(S, G)}`, `InvMemClass.inv_mem`'s), though
      // ProofLang's kind for an implicit one is a variable's.
      final (head, args) = appSpine(_unifier.whnf(_meta.instantiate(l.type)));
      if (head is! IrConst || args.length != 2) continue;
      final extern = env.extern(head.ref);
      if (extern == null || !extern.isClass || extern.leanName != 'SetLike') {
        continue;
      }
      if (_unifier.unifyReducible(args[0], type)) return args[1];
    }
    return null;
  }

  /// The Lean collections with a global `Membership` instance of their own
  /// (`Option.instMembership`, `List.instMembership`,
  /// `Array.instMembership`, and since 0.127.0 `Multiset.instMembership`),
  /// by Lean name, with the position of their elements' type among their
  /// arguments. Since 0.151.0 every one of Mathlib v4.36.0's whose elements'
  /// type is an argument, as Lean lists its instances, but for those of the
  /// Lean compiler's own data structures. For [_globalMembershipElement].
  static const _globalMembershipCollections = {
    'Option': 0,
    'List': 0,
    'Array': 0,
    'Multiset': 0,
    // Since 0.151.0.
    'AList': 0,
    'Computation': 0,
    'Cycle': 0,
    'Delone.DeloneSet': 0,
    'DiscreteTiling.PlacedTile': 1,
    'DiscreteTiling.Prototile': 1,
    'EuclideanGeometry.Sphere': 0,
    'Finmap': 0,
    'FreeAddMonoid': 0,
    'FreeMonoid': 0,
    'NonemptyInterval': 0,
    'OmegaCompletePartialOrder.Chain': 0,
    'Ordnode': 0,
    'Ordset': 0,
    'Part': 0,
    'RelSeries': 0,
    'Semiquot': 0,
    'SetSemiring': 0,
    "Stream'": 0,
    "Stream'.Seq": 0,
    "Stream'.WSeq": 0,
    'Sym': 0,
    'Vector': 0,
    // `abbrev`s of a `RelSeries`, on the same type.
    'CompositionSeries': 0,
    'LTSeries': 0,
  };

  /// The Lean collections with a global `Membership (Set α) C` instance, whose
  /// members are sets: `Filter` (since 0.130.0), and since 0.151.0 the others
  /// of Mathlib. By Lean name, with `α`'s position among their arguments. For
  /// [_globalMembershipElement].
  static const _globalCollectionsOfSets = {
    'Filter': 0,
    'AddGroupFilterBasis': 0,
    'FilterBasis': 0,
    'GroupFilterBasis': 0,
    'ModuleFilterBasis': 1,
    'RingFilterBasis': 0,
    'Ultrafilter': 0,
  };

  /// The Lean collections with a global `Membership` instance of their own
  /// whose elements are of the same type (since 0.153.0): the members of a
  /// `ZFSet` are `ZFSet`s. By Lean name. For [_globalMembershipElement].
  static const _globalCollectionsOfThemselves = {'Class', 'PSet', 'ZFSet'};

  /// The Lean collections with a global `Membership` instance of their own
  /// whose elements' type is the *type* of one of their arguments (since
  /// 0.153.0): the members of a `Prepartition I`, at a box `I : Box ι`, are
  /// boxes in `Box ι`. By Lean name, with that argument's position. For
  /// [_globalMembershipElement].
  static const _globalCollectionsOfArgumentType = {
    'BoxIntegral.Prepartition': 1,
    'BoxIntegral.TaggedPrepartition': 1,
  };

  /// The Lean name of Mathlib's boxes, `Box ι`, whose members are the points
  /// of `ι → ℝ` (since 0.153.0). For [_globalMembershipElement].
  static const _boxCollection = 'BoxIntegral.Box';

  /// Whether the type of Lean name [name] has a global `Membership` instance
  /// of its own, which Lean's `∈` takes before any `SetLike`. For
  /// [_membershipCompetes].
  static bool _hasGlobalMembership(String? name) =>
      _globalMembershipCollections.containsKey(name) ||
      _globalCollectionsOfSets.containsKey(name) ||
      _globalCollectionsOfThemselves.contains(name) ||
      _globalCollectionsOfArgumentType.containsKey(name) ||
      const {
        'AddCon',
        'Associates.FactorSet',
        'Con',
        'StructureGroupoid',
      }.contains(name) ||
      name == _boxCollection;

  /// The type of the elements of [collection] applied to [args], one of
  /// Mathlib's types of subobjects whose elements' type is built of its
  /// arguments (since 0.159.0), as Lean lists its instances: the cells of a
  /// Young diagram are pairs of numbers, and the members of a structure groupoid
  /// on `H` partial homeomorphisms of `H`. Null for any other, and where the
  /// module declares no extern for that type. For [_globalMembershipElement].
  IrTerm? _builtElementType(ConstRef collection, List<IrTerm> args) {
    IrTerm pairOf(IrTerm a, IrTerm b) => IrBinary(IrBinaryOp.prod, a, b);
    IrTerm? sibling(String leanName, List<IrTerm> arguments) =>
        switch (env.siblingNamed(collection, leanName)) {
          final ref? => mkApps(IrConst(ref), arguments),
          null => null,
        };
    return switch ((env.leanName(collection), args)) {
      ('YoungDiagram', []) => pairOf(Prelude.nat.term, Prelude.nat.term),
      // (M) [Mul M]: a congruence is a set of pairs.
      ('Con' || 'AddCon', [final m, _]) => pairOf(m, m),
      // (ι): its faces.
      (
        'AbstractSimplicialComplex' || 'PreAbstractSimplicialComplex',
        [final vertices],
      ) =>
        IrApp(Prelude.finset.term, vertices),
      // (H) [TopologicalSpace H]
      ('StructureGroupoid', [final h, final space]) => sibling(
        'OpenPartialHomeomorph',
        [h, h, space, space],
      ),
      // (α) [CommMonoidWithZero α], of `(M) [Monoid M]`.
      ('Associates.FactorSet', [final m, _]) => sibling('Associates', [
        m,
        const IrHole(),
      ]),
      // (K) (V) [DivisionRing K] [AddCommGroup V] [Module K V]: its points.
      ('Projectivization.Subspace', [_, _, _, _, _]) => sibling(
        'Projectivization',
        args,
      ),
      // (L) {M} [L.Structure M] (A) (α): assignments of the variables `α`.
      ('FirstOrder.Language.DefinableSet', [_, final m, _, _, final a]) => IrPi(
        IrBinder('_', a),
        m,
      ),
      _ => null,
    };
  }

  /// Mathlib's types of subobjects with a global `SetLike` instance, which
  /// gives them `∈` (since 0.135.0), by Lean name, with the position of the
  /// type of their elements among their arguments: `Subgroup G`'s `G`,
  /// `Submodule R M`'s `M`, and since 0.138.0 `Subalgebra R A`'s `A`. Since
  /// 0.151.0 every one of Mathlib v4.36.0's whose elements' type is an
  /// argument, as Lean lists its instances; another is refused as a
  /// collection. For [_globalMembershipElement].
  static const _setLikeCollections = {
    'Subsemigroup': 0,
    'AddSubsemigroup': 0,
    'Submonoid': 0,
    'AddSubmonoid': 0,
    'Subgroup': 0,
    'AddSubgroup': 0,
    'Subsemiring': 0,
    'Subring': 0,
    'NonUnitalSubsemiring': 0,
    'NonUnitalSubring': 0,
    'Subfield': 0,
    'Ideal': 0,
    'TwoSidedIdeal': 0,
    'Submodule': 1,
    // An `abbrev` of the submodules of a vector space (since 0.145.0).
    'Subspace': 1,
    'SubMulAction': 1,
    'Subalgebra': 1,
    'NonUnitalSubalgebra': 1,
    'StarSubalgebra': 1,
    'IntermediateField': 1,
    'Sylow': 1,
    'UpperSet': 0,
    'LowerSet': 0,
    'TopologicalSpace.Opens': 0,
    'TopologicalSpace.Closeds': 0,
    'Sym2': 0,
    // Since 0.143.0. A `Cofinal P` has a `Membership` instance of its own,
    // which gives the same `∈`. A `G.ConnectedComponent`'s elements are
    // vertices: of its first argument, `V`, which `G` leaves implicit.
    'Order.Ideal': 0,
    'Order.PFilter': 0,
    'Order.Cofinal': 0,
    'Flag': 0,
    'SimpleGraph.ConnectedComponent': 0,
    // Since 0.146.0: `AffineSubspace k {V} P`, whose elements are points.
    'AffineSubspace': 2,
    // Since 0.148.0, each instance checked in Lean.
    'SubAddAction': 1,
    'TopologicalSpace.Compacts': 0,
    'TopologicalSpace.NonemptyCompacts': 0,
    'TopologicalSpace.PositiveCompacts': 0,
    'TopologicalSpace.CompactOpens': 0,
    'TopologicalSpace.Clopens': 0,
    'TopologicalSpace.IrreducibleCloseds': 0,
    'OpenSubgroup': 0,
    'OpenAddSubgroup': 0,
    'OpenNormalSubgroup': 0,
    'ClosedSubgroup': 0,
    'LieSubalgebra': 1,
    'LieSubmodule': 2,
    'Sublattice': 0,
    'CompleteSublattice': 0,
    'BooleanSubalgebra': 0,
    'ConvexCone': 1,
    'ValuationSubring': 0,
    'NonUnitalStarSubalgebra': 1,
    // Since 0.151.0.
    'AddGroupCone': 0,
    'ClopenUpperSet': 0,
    'ClosedAddSubgroup': 0,
    'ClosedSubmodule': 1,
    'ConvexBody': 0,
    'DividedPowers.SubDPIdeal': 0,
    'FiniteIndexNormalAddSubgroup': 0,
    'FiniteIndexNormalSubgroup': 0,
    'FirstOrder.Language.ElementarySubstructure': 1,
    'FirstOrder.Language.Substructure': 1,
    'FractionalIdeal': 3,
    'GroupCone': 0,
    'HomogeneousIdeal': 2,
    'HomogeneousSubmodule': 5,
    'HomogeneousSubsemiring': 2,
    'Interval': 0,
    'LieRinehartSubalgebra': 1,
    'MeasureTheory.MeasuredSets': 0,
    'NonUnitalStarSubsemiring': 0,
    'NonemptyChain': 0,
    'OpenNormalAddSubgroup': 0,
    'Partition': 0,
    'PointedCone.Face': 1,
    'ProperCone': 1,
    'RelLowerSet': 0,
    'RelUpperSet': 0,
    'RingCone': 0,
    'RingPreordering': 0,
    'SaturatedAddSubmonoid': 0,
    'SaturatedSubmonoid': 0,
    'SimpleGraph.ComponentCompl': 0,
    'StarSubsemiring': 0,
    'Sublocale': 0,
    'Subrepresentation': 2,
    'TopologicalSpace.OpenNhdsOf': 0,
    'Topology.RelCWComplex.Subcomplex': 0,
    // `abbrev`s of one listed above: a `LieIdeal R L` is a `LieSubmodule R L
    // L`, a `PointedCone R E` a submodule of `E`.
    'AddSemigroupIdeal': 0,
    'LieIdeal': 1,
    'PointedCone': 1,
    'SemigroupIdeal': 0,
  };

  /// Mathlib's `abbrev`s of one of [_setLikeCollections] whose elements' type
  /// is none of their arguments (since 0.151.0), by Lean name: a scheme's
  /// `X.Opens` are the opens of its space of points. Read by their unfolding.
  /// For [_globalMembershipElement].
  static const _setLikeAbbreviations = {'AlgebraicGeometry.Scheme.Opens'};

  /// Those of [_globalMembershipCollections] with global `HasSubset (C α)`,
  /// `Union (C α)` and `Inter (C α)` instances too, by Lean name: `l₁ ⊆ l₂`
  /// (`List.instHasSubset`, `Multiset.instHasSubset`, since 0.130.0), `s ∪
  /// t` and `s ∩ t` (`Multiset.instUnion`, `Multiset.instInter` and
  /// Batteries' for `List`, since 0.135.0; they need `DecidableEq α`, which
  /// Lean checks, as for a `Finset`'s). For [_globalSetOperatorElement].
  static const _globalSetOperatorCollections = {'List', 'Multiset'};

  /// The Lean name of `C` and `α` if [type] is `C(α)` for a constant `C`, an
  /// extern or the prelude's. For [_globalMembershipElement] and
  /// [_globalSetOperatorElement].
  ({String? collection, IrTerm argument})? _collectionOf(IrTerm type) {
    final (head, args) = appSpine(_unifier.whnf(_meta.instantiate(type)));
    if (head is! IrConst || args.length != 1) return null;
    // The one lookup the unifier's `Option` fallback uses too.
    return (collection: env.leanName(head.ref), argument: args.single);
  }

  /// The elements' type if [type] is one of Lean's
  /// [_globalMembershipCollections] (since 0.83.0: `b ∈ g(x)` at `g: β →
  /// Option(α)`, `Function.injective_of_isPartialInv_right`): an extern of
  /// that Lean name, or the prelude's `List`. `Set(α)` if it is one of
  /// [_globalCollectionsOfSets], as `Filter(α)`: a filter's members are sets,
  /// Mathlib's `Membership (Set α) (Filter α)`. Since 0.135.0 also through
  /// `SetLike`: at a local
  /// instance of it ([_setLikeElement]), or at one of [_setLikeCollections]
  /// (`x ∈ H` at `H: Subgroup(G)`). Lean finds the global instance by
  /// instance search; no local one is needed. Only past
  /// [_membershipElement]'s local instances, which Lean tries first. For
  /// `∈` and `∉` alone ([_membershipDomain], and [_requireSet] with
  /// `membership`): Lean has no `\` on these, and `⊆`, `∪` and `∩` only on
  /// [_globalSetOperatorElement]'s.
  IrTerm? _globalMembershipElement(IrTerm type) {
    var t = _unifier.whnf(_meta.instantiate(type));
    if (appSpine(t).$1 case IrConst(:final ref)
        when _setLikeAbbreviations.contains(env.leanName(ref))) {
      t = _unifier.whnfUnfolded(t);
    }
    final (head, args) = appSpine(t);
    final name = head is IrConst ? env.leanName(head.ref) : null;
    // The argument a table of positions gives, if any.
    IrTerm? argumentOf(Map<String, int> positions) {
      final position = positions[name];
      return position != null && position < args.length ? args[position] : null;
    }

    // A type's own `Membership` before any `SetLike`, a local one too:
    // `SetLike.instMembership` has a low priority in Lean's search (100).
    if (argumentOf(_globalCollectionsOfSets) case final a?) return _setOf(a);
    if (_globalCollectionsOfThemselves.contains(name)) return t;
    // A formal language's members are words (since 0.157.0).
    if (name == 'Language' && args.length == 1) {
      return IrApp(const IrConst(ConstRef.std('List')), args.single);
    }
    if (name == _boxCollection && args.length == 1) {
      return IrPi(IrBinder('_', args.single), Prelude.real.term);
    }
    if (_globalCollectionsOfArgumentType[name] case final position?
        when position < args.length) {
      // The parameter's type as the constant declares it, at the arguments
      // before it.
      final applied = _shallowType(mkApps(head, args.take(position)));
      return applied is IrPi ? applied.binder.type : null;
    }
    return argumentOf(_globalMembershipCollections) ??
        _setLikeElement(type) ??
        argumentOf(_setLikeCollections) ??
        (head is IrConst ? _builtElementType(head.ref, args) : null);
  }

  /// `α` if [type] is `C(α)` for a `C` of [_globalSetOperatorCollections].
  /// For [_requireSet] with `setOperator`.
  IrTerm? _globalSetOperatorElement(IrTerm type) {
    final c = _collectionOf(type);
    return c != null && _globalSetOperatorCollections.contains(c.collection)
        ? c.argument
        : null;
  }

  /// Whether Lean's instance search finds `SDiff(type)`, so `a \ b` at
  /// [type] means what Lean's does (since 0.83.0: `Pi.sdiff_def`, `x \ y`
  /// at `(i: ι) → π(i)`). An instance in scope at [type], or a family of
  /// them (`[∀ i, SDiff (π i)]`) at an instance of its argument; at a
  /// function type, Lean's pointwise `Pi.instSDiff`, an instance at the
  /// codomain. Decides only: the assignments it makes are undone. A set's
  /// or a Finset's `\` is [_requireSet]'s. Used by [_elabBinary].
  bool _hasSDiffInstance(IrTerm type) {
    final mark = _meta.assignmentCount;
    final found = _findSDiffInstance(type, depth: 0);
    _meta.rollback(mark);
    return found;
  }

  /// [_hasSDiffInstance]'s search, through at most a few nested function
  /// types (a bound, as instance search has).
  bool _findSDiffInstance(IrTerm type, {required int depth}) {
    final t = _unifier.whnf(_meta.instantiate(type));
    // A type not known yet would unify with any instance's.
    if (appSpine(t).$1 is IrMVar) return false;
    // A set's or a Finset's, Lean's `Set.instSDiff`/`Finset.instSDiff`
    // (a codomain's: `ι → Set(α)`).
    if (_setElement(t) != null) return true;
    if (_hasLocalInstance(t, const {'SDiff'})) return true;
    // `Pi.instSDiff` needs `∀ i, SDiff (π i)`: the codomain at a fresh
    // variable, as Lean's search introduces `i`, which only an instance
    // for every `i` (a family) matches. A metavariable would match an
    // instance at one fibre (`SDiff(π(c))`), which Lean does not take.
    if (t is IrPi && depth < 4) {
      return _findSDiffInstance(
        instantiate(t.body, IrFVar(_nextFVarId++, t.binder.name)),
        depth: depth + 1,
      );
    }
    return false;
  }

  /// The prelude constant [name], as notation elaborates it.
  static _Typed _stdConst(String name, SourceSpan span) {
    final e = Prelude.byRef(ConstRef.std(name))!;
    return (term: IrConst(e.ref, span: span), type: e.type);
  }

  /// `fn a₁ … aₙ`, for the prelude constants behind syntax (`filter`, `∏`,
  /// `∑`) whose implicit arguments the elaborator already knows.
  static IrTerm _apply(IrTerm fn, List<IrTerm> args, {SourceSpan? span}) {
    var term = fn;
    for (final a in args) {
      term = IrApp.indexed(term, a, span: span);
    }
    return term;
  }

  /// Whether [type] is a class's, so a binder of it is an instance: its
  /// head past any leading Πs (since 0.71.0: a family of instances,
  /// `(x: α) → Decidable(P(x))`, as Lean's `isClass?` sees through them;
  /// a family of propositions' instances is a `∀`, `∀ i: Nonempty(α(i))`,
  /// and a premise an implication, `∀ x: P(x) → Nonempty(β(x))`). Used by
  /// [_pushBinder].
  bool _isClassApp(IrTerm type) {
    var t = _unifier.whnf(_meta.instantiate(type));
    while (true) {
      if (t is IrPi) {
        t = t.body;
      } else if (t case IrQuant(kind: IrQuantKind.forall, bound: null)) {
        t = t.body;
      } else if (t case IrBinary(op: IrBinaryOp.implies, :final right)) {
        t = right;
      } else {
        break;
      }
    }
    final (head, _) = appSpine(t);
    return head is IrConst &&
        (Prelude.byRef(head.ref)?.kind == StdKind.typeClass ||
            (env.structure(head.ref)?.isClass ?? false) ||
            (env.extern(head.ref)?.isClass ?? false));
  }

  /// The prelude classes that may provide each operator class's operation,
  /// by Lean name (`≤` comes from an `LE`, a `Preorder`, …), as the
  /// importer's `_leProviders`, `_ltProviders` and `instanceForms`
  /// providers list them. For [_competingInstance].
  static const _operatorProviders = {
    'LE': {'LE', 'Preorder', 'PartialOrder', 'LinearOrder'},
    'LT': {'LT', 'Preorder', 'PartialOrder', 'LinearOrder'},
    'Min': {'Min', 'LinearOrder'},
    'Max': {'Max', 'LinearOrder'},
    // Arithmetic (since 0.162.0), as the importer's `_operatorClassProviders`.
    'Add': _additiveProviders,
    'Sub': _additiveProviders,
    'Mul': _multiplicativeProviders,
    'Div': _multiplicativeProviders,
  };

  /// The prelude classes that may provide `+` and `-`, and those that may
  /// provide `*` and `/`. For [_operatorProviders].
  static const _additiveProviders = {
    'AddMonoid',
    'AddCommMonoid',
    'AddGroup',
    'AddCommGroup',
    'Ring',
    'CommRing',
    'Field',
  };
  static const _multiplicativeProviders = {
    'Monoid',
    'CommMonoid',
    'Group',
    'CommGroup',
    'Ring',
    'CommRing',
    'Field',
  };

  /// Whether a local instance other than [root] may provide
  /// [operatorClass] at [carrier]: the [Unifier]'s `competingInstance`
  /// (since 0.102.0), so `min(a, b)` meets `min{LatticeToMin{l}}(a, b)` only
  /// while `l` is the one instance search can take. A local of a class
  /// applied to [carrier] alone (or to a term still unsolved) counts when
  /// the class is a prelude one of [_operatorProviders], or one outside the
  /// prelude whose instances are data (`Lattice(α)`: which of its ancestors
  /// it extends is not tracked, so any may provide the operator; not a
  /// class of propositions, `Nontrivial(α)`, nor one of
  /// [_operatorFreeClasses], `SizeOf(α)`). This refuses more than Lean
  /// would (a class unrelated to the operator), never less. A null [root]
  /// (since 0.103.0: search's own instance at `OrderDual(α)`) excludes no
  /// local.
  bool _competingInstance(IrFVar? root, IrTerm carrier, String operatorClass) =>
      _operatorInstances(
        carrier,
        operatorClass,
      ).any((candidate) => candidate.local.fvar.id != root?.id);

  /// Whether a local instance may provide [operatorClass] at [collection],
  /// a set or finite set type: the [Unifier]'s `setOperatorCompetes` (since
  /// 0.132.0). One at that very type ([_competingInstance]), or a family
  /// that may be at it: at any type (`(β: Type) → LE(β)`), or at every set
  /// (`(β: Type) → LE(Set(β))`). One at a component (`LE(α)`) does not
  /// count: a set's order is not built from its elements'.
  bool _setOperatorCompetes(IrTerm collection, String operatorClass) =>
      _competingInstance(null, collection, operatorClass) ||
      _componentInstances(collection, operatorClass).any(
        (candidate) =>
            candidate.family &&
            (_isUnknownHead(candidate.at) ||
                appSpine(candidate.at).$1 == appSpine(collection).$1),
      );

  /// Whether a local instance may give `∈` at the collection type
  /// [collection] another meaning than the `SetLike` that `↑s` is at: the
  /// [Unifier]'s `membershipCompetes` (since 0.135.0). A local
  /// `Membership(α, collection)`, which Lean's `∈` takes first
  /// ([_membershipElement]); or two `SetLike(collection, β)`, a global one
  /// (`Finset.instSetLike`) included, as `↑s` and `∈` may each be at either,
  /// by where they were written. So does the type's own `Membership`, a
  /// list's. A family of them, one at a type still unsolved, or one at a
  /// type that unfolds (or where [collection] does) may be at any type:
  /// refused rather than unified, as the unifier that asks is mid-way.
  bool _membershipCompetes(IrTerm collection) {
    final (collectionHead, _) = appSpine(_unifier.whnf(collection));
    bool unfolds(IrTerm head) =>
        head is IrConst && env.anyUnfolding(head.ref) != null;
    var setLikes = 0;
    if (collectionHead is IrConst) {
      final name = env.leanName(collectionHead.ref);
      if (_hasGlobalMembership(name)) return true;
      if (collectionHead.ref == Prelude.finset.ref ||
          _setLikeCollections.containsKey(name) ||
          _setLikeAbbreviations.contains(name)) {
        setLikes = 1;
      }
    }
    for (final local in _locals) {
      if (!_isClassApp(local.type)) continue;
      var type = _unifier.whnf(_meta.instantiate(local.type));
      while (type is IrPi) {
        type = type.body;
      }
      final (head, args) = appSpine(type);
      if (head is! IrConst || args.length != 2) continue;
      // Neither class is the prelude's.
      final className = env.extern(head.ref)?.leanName;
      final at = switch (className) {
        'Membership' => args[1],
        'SetLike' => args[0],
        _ => null,
      };
      if (at == null) continue;
      final (atHead, _) = appSpine(at);
      final mayBeAtIt =
          at == collection ||
          containsMVar(at) ||
          _isUnknownHead(at) ||
          unfolds(atHead) ||
          unfolds(collectionHead) ||
          // A family over the elements (`(β: Type) → Membership(β, F(β))`).
          (hasLooseBVars(at) && atHead == collectionHead);
      if (!mayBeAtIt) continue;
      if (className == 'Membership') return true;
      if (++setLikes > 1) return true;
    }
    return false;
  }

  /// The classes whose instance at a type gives its arrows (`X ⟶ Y`), by
  /// Lean name. For [_categoryCompetes].
  static const _arrowClasses = {
    'Quiver',
    'CategoryTheory.CategoryStruct',
    'CategoryTheory.Category',
  };

  /// The classes whose instance on a category gives its `X ⊗ Y`, by Lean name.
  /// For [_categoryCompetes].
  static const _monoidalClasses = {
    'CategoryTheory.MonoidalCategoryStruct',
    'CategoryTheory.MonoidalCategory',
    'CategoryTheory.SemiCartesianMonoidalCategory',
    'CategoryTheory.CartesianMonoidalCategory',
  };

  /// The classes of a monoidal category's actions, by Lean name. For
  /// [_categoryCompetes].
  static const _actionClasses = {
    'CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct',
    'CategoryTheory.MonoidalCategory.MonoidalLeftAction',
    'CategoryTheory.MonoidalCategory.MonoidalRightActionStruct',
    'CategoryTheory.MonoidalCategory.MonoidalRightAction',
  };

  /// Whether a local instance may give the arrows of the type [objects]
  /// another meaning than its global category's: the [Unifier]'s
  /// `categoryCompetes` (since 0.144.0). One of [_arrowClasses] at that very
  /// type, at one still unsolved, or a family of them that may be at it; any
  /// of the same head, while [objects] is itself not fully known.
  ///
  /// With [monoidal] (since 0.151.0), whether one may give its `X ⊗ Y` another
  /// meaning: a local instance of one of [_monoidalClasses], which take the
  /// type and its category. With [acting] (since 0.157.0), whether one gives an
  /// action of a monoidal category, of whichever one.
  bool _categoryCompetes(
    IrTerm objects, {
    bool monoidal = false,
    bool acting = false,
  }) {
    if (acting) {
      return _locals.any((local) {
        var type = _unifier.whnf(_meta.instantiate(local.type));
        while (type is IrPi) {
          type = type.body;
        }
        final (head, _) = appSpine(type);
        return head is IrConst &&
            _actionClasses.contains(env.leanName(head.ref));
      });
    }
    final classes = monoidal ? _monoidalClasses : _arrowClasses;
    final objectsType = _unifier.whnf(_meta.instantiate(objects));
    final (objectsHead, _) = appSpine(objectsType);
    final unsolved = containsMVar(objectsType);
    for (final local in _locals) {
      if (!_isClassApp(local.type)) continue;
      var type = _unifier.whnf(_meta.instantiate(local.type));
      while (type is IrPi) {
        type = type.body;
      }
      final (head, args) = appSpine(type);
      if (head is! IrConst ||
          args.length != (monoidal ? 2 : 1) ||
          !classes.contains(env.leanName(head.ref))) {
        continue;
      }
      final inFamily = hasLooseBVars(args.first);
      final at = inFamily ? args.first : _unifier.whnf(args.first);
      if (at == objectsType ||
          containsMVar(at) ||
          _isUnknownHead(at) ||
          ((inFamily || unsolved) && appSpine(at).$1 == objectsHead)) {
        return true;
      }
    }
    return false;
  }

  /// The local instances that may provide [operatorClass] at [carrier], as
  /// [_competingInstance] describes them, each with its class and the type
  /// it is at. For [_competingInstance] and [_searchAgrees].
  Iterable<({_Local local, ConstRef instanceClass, IrTerm at})>
  _operatorInstances(IrTerm carrier, String operatorClass) sync* {
    for (final local in _locals) {
      if (!_isClassApp(local.type)) continue;
      final (head, args) = appSpine(
        _unifier.whnf(_meta.instantiate(local.type)),
      );
      if (head is! IrConst || args.length != 1) continue;
      // A class at another type (`Lattice(β)` beside `Lattice(α)`) provides
      // nothing at [carrier]; one at an unsolved type may.
      final at = args.single;
      if (at != carrier && !containsMVar(at)) continue;
      if (_mayProvide(head.ref, operatorClass)) {
        yield (local: local, instanceClass: head.ref, at: at);
      }
    }
  }

  /// Whether an instance of the class [instanceClass] may provide
  /// [operatorClass]'s operator at its type: a prelude class listed in
  /// [_operatorProviders], or one outside the prelude whose instances are
  /// data and not known to be free of it. For [_operatorInstances] and
  /// [_componentInstances].
  bool _mayProvide(ConstRef instanceClass, String operatorClass) =>
      switch (Prelude.byRef(instanceClass)) {
        final prelude? =>
          _operatorProviders[operatorClass]?.contains(prelude.leanName) ??
              false,
        null =>
          !_operatorFreeClasses.contains(env.leanName(instanceClass)) &&
              (_arithmeticClasses.contains(operatorClass) ||
                  !_orderFreeClasses.contains(env.leanName(instanceClass))) &&
              !_isPropositionClass(instanceClass),
      };

  /// The classes of arithmetic's operators (since 0.162.0), by Lean name, which
  /// an algebraic class provides. For [_mayProvide].
  static const _arithmeticClasses = {'Add', 'Sub', 'Mul', 'Div'};

  /// The local instances from which one of [operatorClass] at [carrier] may
  /// be built (since 0.130.0): those at a type [carrier] is made of (`LE(α)`,
  /// at `α × α`, which Lean's `Prod.instLE` takes), and families of them
  /// (`(i: ι) → LE(π(i))`, at `π(j)` or `(i: ι) → π(i)`), told by the head
  /// of the type they are at. Not those at [carrier] itself
  /// ([_operatorInstances]). For [_searchAgrees] and
  /// [_setOperatorCompetes].
  Iterable<({IrTerm at, bool family})> _componentInstances(
    IrTerm carrier,
    String operatorClass,
  ) sync* {
    for (final local in _locals) {
      if (!_isClassApp(local.type)) continue;
      var type = _unifier.whnf(_meta.instantiate(local.type));
      final family = type is IrPi;
      while (type is IrPi) {
        type = type.body;
      }
      final (head, args) = appSpine(type);
      if (head is! IrConst || args.length != 1) continue;
      final at = args.single;
      final within = family
          ? _isUnknownHead(at) || irOccurs(appSpine(at).$1, carrier)
          : at != carrier && irOccurs(at, carrier);
      if (within && _mayProvide(head.ref, operatorClass)) {
        yield (at: at, family: family);
      }
    }
  }

  /// Whether [type]'s head is a bound or unsolved variable, so an instance
  /// at it may be at any type (`(β: Type) → LE(β)`). For
  /// [_componentInstances] and [_mayMeet].
  static bool _isUnknownHead(IrTerm type) {
    final (head, _) = appSpine(type);
    return head is IrBVar || head is IrMVar;
  }

  /// Whether [a] and [b], of [_componentInstances], may provide an instance
  /// at one type, so that search can take either. For [_searchAgrees].
  static bool _mayMeet(
    ({IrTerm at, bool family}) a,
    ({IrTerm at, bool family}) b,
  ) {
    if (!a.family && !b.family) return a.at == b.at;
    return _isUnknownHead(a.at) ||
        _isUnknownHead(b.at) ||
        appSpine(a.at).$1 == appSpine(b.at).$1;
  }

  /// The prelude classes whose instances provide each order class, by Lean
  /// name; any other class is provided by itself alone. For
  /// [_searchAgrees].
  static const _orderClassProviders = {
    'Preorder': {'Preorder', 'PartialOrder', 'LinearOrder'},
    'PartialOrder': {'PartialOrder', 'LinearOrder'},
  };

  /// Whether Lean's search takes for an instance of [instanceClass] (a Lean
  /// name) at [carrier] left to it the one it takes for [operatorClass]'s
  /// operator there: the [Unifier]'s `searchAgrees` (since 0.129.0), so
  /// `Monotone(f)`, its `Preorder(α)` left to search, meets the plain `≤`.
  ///
  /// With no local instance that may provide the operator, both are the
  /// type's own. With one, both are that one: where its class is known to
  /// provide [instanceClass] too, or [carrier] is a type variable, which
  /// has no instances but local ones (`[Lattice α]`, whose ancestors are
  /// not tracked). With more, which one each takes depends on where it was
  /// written (`h: IsTop(a)` before a second `LE(α)`): never.
  ///
  /// Nor (since 0.130.0) where [carrier]'s instance may be built from either
  /// of two others ([_componentInstances]): beside `x: Preorder(α)` and `l:
  /// LE(α)`, `Monotone(f)` at `α × α` is at `x`'s order and the plain `≤` at
  /// `l`'s; or from one and also taken from a local at [carrier].
  bool _searchAgrees(
    IrTerm carrier,
    String operatorClass,
    String instanceClass,
  ) {
    final candidates = _operatorInstances(carrier, operatorClass).toList();
    final components = _componentInstances(carrier, operatorClass).toList();
    if (candidates.isEmpty) {
      for (var i = 0; i < components.length; i++) {
        for (var j = i + 1; j < components.length; j++) {
          if (_mayMeet(components[i], components[j])) return false;
        }
      }
      return true;
    }
    if (candidates.length > 1 || components.isNotEmpty) return false;
    final only = candidates.single;
    if (only.at != carrier) return false;
    if (instanceClass == operatorClass || carrier is IrFVar) return true;
    final providers = _orderClassProviders[instanceClass] ?? {instanceClass};
    return providers.contains(env.leanName(only.instanceClass));
  }

  /// Lean classes outside the prelude whose instances provide no order or
  /// lattice operator, by Lean name: beside an operator's instance they
  /// compete with nothing. `SizeOf` is every structure's (its
  /// `mk.sizeOf_spec` lemmas take `[SizeOf α]` beside `[Min α]`), `Inhabited`
  /// and `Unique` provide a default element (`OrderIso.ofUnique` takes
  /// `[Unique α]` beside `[Preorder α]`); the others mirror the importer's
  /// operator-free classes. For [_competingInstance].
  static const _operatorFreeClasses = {
    'SizeOf',
    'Inhabited',
    'Unique',
    'DecidableEq',
    'TopologicalSpace',
    'Fintype',
  };

  /// The algebraic classes with no order (since 0.153.0): `[NonAssocRing R]
  /// [LinearOrder R]`, where `<` is the linear order's. They provide arithmetic
  /// ([_arithmeticClasses]), so beside its operators any of them competes. For
  /// [_mayProvide].
  static const _orderFreeClasses = {
    'AddMonoid',
    'AddCommMonoid',
    'AddGroup',
    'AddCommGroup',
    'Monoid',
    'CommMonoid',
    'Group',
    'CommGroup',
    'NonUnitalNonAssocSemiring',
    'NonUnitalSemiring',
    'NonAssocSemiring',
    'Semiring',
    'CommSemiring',
    'NonUnitalNonAssocRing',
    'NonUnitalRing',
    'NonAssocRing',
    'Ring',
    'CommRing',
    'DivisionRing',
    'Semifield',
    'Field',
  };

  /// Whether the class [ref] outside the prelude is one of propositions
  /// (its type ends in `Prop`: `Nontrivial`), whose instances provide no
  /// operator. For [_competingInstance].
  bool _isPropositionClass(ConstRef ref) {
    var type = env.extern(ref)?.type;
    while (type is IrPi) {
      type = type.body;
    }
    return type == IrSort.prop;
  }

  /// Abstracts locals out of [term] — always after instantiating solved
  /// metavariables. Abstraction cannot see inside an unsolved `?m`, so if
  /// `?m` was solved with a type mentioning a local (`1 : ?m`, `?m := G`),
  /// abstracting first would let `G` leak back in as a free variable when
  /// `?m` is instantiated later. Every binder the elaborator closes goes
  /// through these two methods, so the rule holds everywhere.
  IrTerm _abstractAll(IrTerm term, List<int> fvarIds) =>
      abstractFVars(_meta.instantiate(term), fvarIds);

  IrTerm _abstractOne(IrTerm term, int fvarId) =>
      abstractFVar(_meta.instantiate(term), fvarId);

  /// The telescope of [locals]: each entry's type abstracted over the
  /// entries before it.
  List<IrContextEntry> _telescope(List<_Local> locals) => [
    for (var i = 0; i < locals.length; i++)
      IrContextEntry(
        IrBinder(
          locals[i].name,
          _abstractAll(locals[i].type, [
            for (var j = 0; j < i; j++) locals[j].fvar.id,
          ]),
          // Instance entries keep `explicit` info (their kind already prints
          // them as `[…]` in Lean); changing that would change existing
          // signatures and hashes.
          info: locals[i].implicit ? BinderInfo.implicit : BinderInfo.explicit,
        ),
        locals[i].kind,
        span: locals[i].span,
      ),
  ];

  List<IrContextEntry> _finishTelescope(List<_Local> locals) => [
    for (final e in _telescope(locals))
      IrContextEntry(
        e.binder.withType(_finish(e.binder.type, e.span)),
        e.kind,
        span: e.span,
      ),
  ];

  // =====================================================================
  // Finalization
  // =====================================================================

  /// Defaults literals nothing constrained: naturals to ℕ (as Lean does) and
  /// decimals to ℝ (`MVarOrigin.decimal`).
  void _defaultLiterals() {
    // A search pattern's numeral is at any type (since 0.58.0): its type,
    // left unsolved, becomes a hole, and so does every type it fixes (a set
    // literal's element type, a binder's), so `_ ∈ {0, 1}` matches a real
    // set too.
    if (patternHoles) return;
    // A numeral's type unified with another unsolved metavariable (since
    // 0.54.0: `cons(5, nil)`, `5`'s type the vector's implicit `α`) still
    // defaults, through it, as Lean's does.
    void defaultTo(MVarOrigin origin, IrTerm type) {
      for (final id in _meta.withOrigin(origin).toList()) {
        final v = _meta.instantiate(IrMVar(id));
        if (v is IrMVar && !_meta.isAssigned(v.id)) _meta.assign(v.id, type);
      }
    }

    // Decimals first: a numeral unified with a decimal (`1 + 0.5`) is ℝ
    // through it, never the decimal ℕ through the numeral.
    defaultTo(MVarOrigin.decimal, Prelude.real.term);
    defaultTo(MVarOrigin.numeral, Prelude.nat.term);
  }

  /// Solves what the types of solved implicit arguments fix (since 0.69.0),
  /// as Lean's elaborator type-checks each assignment: `Eq.trans`'s `{a}`
  /// solved as `α` (a local of type `Sort(u)`) fixes its `{α}`, of which
  /// `α = β` (no type argument in ProofLang) says nothing. Each typed
  /// metavariable ([MetaContext.typed]) whose value is known and whose type
  /// is not has its value's type ([_shallowType]) unified with it, until a
  /// round solves nothing. A failed unification is ignored: what it would
  /// fix stays a hole, for Lean, as before. For [_finish].
  ///
  /// A solution may mention the locals [params] (since 0.71.0): a
  /// declaration's parameters, before anything was abstracted over them
  /// (`rfl`'s `{α}` in a theorem's statement is the theorem's `α`). Called
  /// so by [_solveForDeclaration].
  void _solveByAssignmentTypes({Set<int> params = const {}}) {
    while (true) {
      final before = _meta.assignmentCount;
      for (final id in _meta.typed.toList()) {
        if (!_meta.isAssigned(id)) continue;
        IrTerm assignedType() =>
            _meta.instantiateLevels(_meta.instantiate(_meta.typeOf(id)!));
        final type = assignedType();
        // Or a level variable (since 0.142.0): `Cardinal.mk`'s `u`, its `{α:
        // Type(?u)}` solved as `β: Type(v)`.
        if (!containsMVar(type) && !hasLevelVariable(type)) continue;
        final value = _meta.instantiateLevels(_meta.instantiate(IrMVar(id)));
        final readType = _shallowType(value);
        if (readType == null) continue;
        final valueType = _meta.instantiate(readType);
        final mark = _meta.assignmentCount;
        // A solution at a constant's flexible levels ([_shallowType]) would
        // be a stored term the declaration is then rejected for; one
        // mentioning a local, a variable the terms [_finish] is given were
        // abstracted over before it was solved: undone, the hole stays.
        final solved = _unifier.unify(type, valueType) ? assignedType() : null;
        if (solved == null ||
            hasFlexibleLevel(solved) ||
            _mentionsLocalOutside(solved, params)) {
          _meta.rollback(mark);
        } else if (_meta.assignmentCount > mark &&
            solved == type &&
            _meta.instantiate(valueType) == valueType &&
            _meta.instantiateLevels(_meta.instantiate(IrMVar(id))) == value) {
          // Only level variables made for this very look at the value's type
          // ([MetaContext.atUse]) were solved (since 0.148.0). Each round makes
          // new ones, so counting them as progress would never end
          // (`SimplexCategory.toCat_obj`).
          _meta.rollback(mark);
        }
      }
      if (_meta.assignmentCount == before) return;
    }
  }

  /// Whether [term] mentions a local other than [params]. For
  /// [_solveByAssignmentTypes].
  static bool _mentionsLocalOutside(IrTerm term, Set<int> params) {
    var found = false;
    visitTerm(term, (t, _) {
      if (t is IrFVar && !params.contains(t.id)) found = true;
    });
    return found;
  }

  /// [_solveByAssignmentTypes] for a declaration whose [params] are about
  /// to be abstracted (its context's types and its statement, still over
  /// those locals), so solutions may mention them (since 0.71.0). Every
  /// metavariable of the declaration is in terms not yet abstracted: an
  /// inner binder's terms were, but its own locals are not [params]. Used
  /// by [_elabTheorem], [_elabAxiom] and [_elabLaw], after
  /// [_defaultLiterals].
  void _solveForDeclaration(List<_Local> params) =>
      _solveByAssignmentTypes(params: {for (final l in params) l.fvar.id});

  /// The type of [t] when it is cheap to tell: a local's, a constant's (at
  /// flexible levels, as at a use), a sort's, or an application of one of
  /// these (its function's Π at the argument); null otherwise. For
  /// [_solveByAssignmentTypes], and (since 0.91.0) the unifier's
  /// `typeOfTerm`, which tells a `Set`'s `∪`, `∩`, `\` by it.
  IrTerm? _shallowType(IrTerm t) {
    switch (t) {
      case IrFVar(:final id):
        return _localTypesCache[id];
      case IrConst(:final ref, :final levels):
        final type = env[ref]?.type;
        if (type == null) return null;
        return levels.isEmpty
            ? _meta.atUse(type)
            : substituteLevels(type, _levelParamsOf(ref), levels);
      case IrSort(:final level):
        return IrSort(level.succ());
      case IrApp(:final fn, :final arg):
        final f = _shallowType(fn);
        if (f == null) return null;
        final pi = _unifier.whnf(_meta.instantiate(f));
        return pi is IrPi ? instantiate(pi.body, arg) : null;
      default:
        return null;
    }
  }

  /// Instantiates solved metavariables; any left unsolved become `_` for
  /// Lean to infer, with one PL3900 info per declaration.
  IrTerm _finish(IrTerm term, SourceSpan? span) {
    var t = _meta.instantiate(term);
    if (!containsMVar(t) && !hasLevelVariable(t)) return t;
    _solveByAssignmentTypes();
    // The levels solved too (since 0.142.0): a constant's, stated by the
    // types the terms were given ([MetaContext.instantiateLevels]).
    t = _meta.instantiateLevels(_meta.instantiate(term));
    if (!containsMVar(t)) return t;
    if (!_deferredReported) {
      _deferredReported = true;
      sink.add(
        Diagnostic(
          TypeCodes.deferredToLean,
          span ?? _declSpan,
          'some types in this declaration could not be determined here and '
          'are left for Lean to infer',
        ),
      );
    }
    return transformTerm(t, (x, _) => x is IrMVar ? const IrHole() : null);
  }

  // =====================================================================
  // Name resolution (`doc/semantic_model.md` §4)
  // =====================================================================

  _Resolved _resolveName(String name, SourceSpan span) {
    final local = _lookupLocal(name);
    if (local != null) return _ResolvedLocal(local);
    if (name == _currentName) {
      if (_selfRef != null) {
        _usedSelf = true;
        return _ResolvedSelf(_selfRef!, _selfType!);
      }
      // An extern's (since 0.88.0): only a `match` unfolding may recurse.
      if (_elaboratingExtern) {
        _fail(
          TypeCodes.recursionNeedsType,
          span,
          "'$name' refers to itself: an extern's unfolding may mention it "
          'only as a `match`, whose arms the checker unfolds where it reduces',
          hints: ['write `unfolds to match n: 0 ↦ …; k + 1 ↦ …`'],
        );
      }
      _fail(
        TypeCodes.recursionNeedsType,
        span,
        "'$name' refers to itself, so its result type must be declared",
        hints: ['write `definition $name(…) → Type: …`'],
      );
    }
    final own = _own[name];
    if (own != null) return _const(own, span);
    final candidates = <ConstRef>{
      for (final m in module.imports) ?env.exportsOf(m)[name],
    };
    if (candidates.length > 1) {
      final list = candidates.map((r) => r.qualified).toList()..sort();
      _fail(
        SemanticCodes.ambiguousName,
        span,
        "'$name' is ambiguous: it is declared in ${list.join(' and ')}",
        hints: ['qualify it, e.g. `${list.first}`'],
      );
    }
    if (candidates.length == 1) return _const(candidates.single, span);
    final sort = Prelude.sorts[name];
    if (sort != null) return _ResolvedSort(sort);
    final std = Prelude.lookup(name);
    // A prelude constant's universe (a class's `Type u → Type u`) is
    // flexible at each use, like any used constant's: rigid, it would clash
    // with a declaration's own `u` (or with its `Type`).
    if (std != null) return _ResolvedConst(std.ref, flexibleLevels(std.type));
    _fail(
      SemanticCodes.unknownName,
      span,
      "unknown name '$name'",
      hints: [
        if (_allNames.contains(name))
          "'$name' is declared later in this module; declarations must "
              'come before their uses',
      ],
    );
  }

  _Resolved _const(ConstRef ref, SourceSpan span) {
    if (env.isPoisoned(ref)) throw const _ElabError();
    // Its universe variables flexible at this use (since 0.52.0): Lean
    // instantiates them, and the declaration may name its own alike.
    return _ResolvedConst(ref, _meta.atUse(env[ref]!.type));
  }

  /// Resolves a dotted chain `A.B.name` as a qualified constant, if its
  /// prefix names this module or an imported one, or (since 0.127.0) the
  /// chain is a prelude constructor's name, `List.cons` or `List.nil`.
  _Resolved? _resolveQualified(FieldAccessExpr e) {
    final parts = <String>[];
    Expr cur = e;
    while (cur is FieldAccessExpr) {
      parts.insert(0, cur.field.name);
      cur = cur.target;
    }
    if (cur is! NameExpr || _lookupLocal(cur.name) != null) return null;
    parts.insert(0, cur.name);
    // `MyMonoid.op`: a class field, of this module or an imported one.
    final joined = parts.join('.');
    final field =
        _own[joined] ??
        [for (final m in module.imports) ?env.exportsOf(m)[joined]].firstOrNull;
    if (field != null && env[field]?.kind == ConstKind.classField) {
      return _const(field, e.span);
    }
    final moduleName = parts.sublist(0, parts.length - 1).join('.');
    if (moduleName != _moduleName && !module.imports.contains(moduleName)) {
      // `List.cons(a, List.nil)`, as the import prints the prelude's list
      // constructors: before 0.127.0 read as a field `cons` of the type
      // `List`. Not where the module or an import declares a `List` of its
      // own, which the chain then starts from.
      final std = Prelude.lookup(joined);
      final first = parts.first;
      final shadowed =
          _own.containsKey(first) ||
          module.imports.any((m) => env.exportsOf(m).containsKey(first));
      if (std != null &&
          !shadowed &&
          Prelude.inductiveConstructors.containsKey(std.ref)) {
        return _ResolvedConst(std.ref, flexibleLevels(std.type));
      }
      return null;
    }
    final name = parts.last;
    final ref = moduleName == _moduleName
        ? _own[name]
        : env.exportsOf(moduleName)[name];
    if (ref == null) {
      _fail(
        SemanticCodes.unknownName,
        e.field.span,
        "module '$moduleName' has no declaration '$name'",
      );
    }
    return _const(ref, e.span);
  }

  // =====================================================================
  // Expressions
  // =====================================================================

  /// Elaborates [e], checking it against [expected] (with numeric coercion)
  /// when given.
  _Typed _elab(Expr e, {IrTerm? expected}) {
    if (expected != null) {
      if (_proofLeftToLean(e, expected) case final t?) return t;
      if (_implicitLambda(e, expected) case final t?) return t;
    }
    final t = _elabCore(e, expected);
    return expected == null ? t : _coerceTo(t, expected, e);
  }

  /// `_` in an extern's unfolding (since 0.148.0), where a proof of [expected]
  /// is due: a hole, at any type a proof may have; null when [e] is no such
  /// `_`. `Over.post` unfolds to `FunctorMk(…, …, _, _)`: which proofs of the
  /// two laws Mathlib gave does not matter, two proofs of one proposition
  /// being equal, and Lean's check of the unfolding finds them.
  ///
  /// Refused where no proposition is expected: a hole is compatible with
  /// every term, so data left out would make the unfolding claim nothing. Used
  /// by [_elab], before [_implicitLambda], which would put `∀ {x}: …`'s `_`
  /// under a λ.
  _Typed? _proofLeftToLean(Expr e, IrTerm expected) {
    if (!_elaboratingExtern || e is! NameExpr || e.name != '_') return null;
    final type = _meta.instantiate(expected);
    final sort = _shallowType(type);
    final isProposition =
        _unifier.isPropositionForm(type) ||
        sort != null &&
            switch (_unifier.whnf(_meta.instantiate(sort))) {
              IrSort(:final isProp) => isProp,
              _ => false,
            };
    if (!isProposition) {
      _fail(
        TypeCodes.expectedProposition,
        e.span,
        "'_' in an unfolding stands for a proof, but ${_pp(type)} is expected "
        'here, which is not known to be a proposition',
      );
    }
    return (term: IrHole(span: e.span), type: type);
  }

  /// [e] against an [expected] type whose leading binder is implicit
  /// (`∀ {a, b: Prop}: (a ↔ b) → a = b`, or `{x: α} → β`; not `⦃x⦄`):
  /// under a λ over that binder, [e] against the rest, as Lean's
  /// elaborator introduces implicit λs (since 0.79.0: `Iff.eq`'s value,
  /// `propext`, is `λ {a} {b} ↦ propext`, equal to it by η). A written λ
  /// too (its binders are explicit: Lean's `fun a => a` against `{α} →
  /// α → α`). Used by [_elab].
  ///
  /// Null — [e] then meets [expected] directly — when the expected type
  /// has no such binder; when [e] is a λ that writes it (`λ {x: α} ↦ b`);
  /// when [e] is a local whose own type, a proposition (unfolded),
  /// starts with one, which needs no λ (`h: ∀ {x}: P(x)` given as `h`, or
  /// `h: Foo` with `Foo` such a `∀`); or when the term under the λ leaves
  /// a metavariable unsolved, which a later step could solve with the λ's
  /// variable outside it (the attempt is rolled back).
  ///
  /// The λ's variable is no name the term can use: Lean's is inaccessible,
  /// so `n` in `λ {n} ↦ n + 1` against `{n: ℕ} → ℕ` stays the outer `n`.
  _Typed? _implicitLambda(Expr e, IrTerm expected) {
    final x = _unifier.whnf(_meta.instantiate(expected));
    final IrBinder binder;
    final IrTerm body;
    switch (x) {
      case IrPi(binder: final b, body: final rest) ||
              IrQuant(
                kind: IrQuantKind.forall,
                binder: final b,
                bound: null,
                body: final rest,
              )
          // Not a strict-implicit one: Lean introduces no λ for `⦃x⦄`.
          when b.info == BinderInfo.implicit:
        binder = b;
        body = rest;
      default:
        return null;
    }
    if (e case NameExpr(:final name)) {
      final local = _lookupLocal(name);
      // Not one whose type is a function's as it is (since 0.144.0, `map: {X,
      // Y: C} → …`, a structure's field given to its constructor): used by
      // name, its implicit arguments are filled, so it needs the λ.
      if (local != null &&
          _unifier.whnf(_meta.instantiate(local.type)) is! IrPi &&
          _leadsWithImplicit(local.type)) {
        return null;
      }
    }
    // `λ {x: α} ↦ b` binds it itself (since 0.144.0).
    if (e case LambdaExpr(:final binders) when binders.first.implicit) {
      return null;
    }
    // `@h` is `h` itself, whose type has the binder (since 0.152.0), as Lean's
    // introduces no λ for one. So is `@h(a)`, with nothing after `a` filled in.
    if (e is AllArgumentsExpr) return null;
    if (e case CallExpr(callee: AllArgumentsExpr())) return null;
    final mark = _meta.assignmentCount;
    final result = _scoped(() {
      // `_`: never in scope, so no name of the term resolves to it.
      final local = _push('_', binder.type, ContextKind.variable)
        ..implicit = true;
      final inner = _elab(e, expected: instantiate(body, local.fvar));
      final term = _meta.instantiate(inner.term);
      if (_hasUnsolvedMVar(term)) return null;
      return (
        term: IrLam(
          IrBinder(binder.name, binder.type, info: binder.info),
          _abstractOne(term, local.fvar.id),
          span: e.span,
        ),
        type: x,
      );
    });
    if (result == null) _meta.rollback(mark);
    return result;
  }

  /// The call [term], of [type], as the function of strict-implicit binders
  /// that [expected] is (since 0.144.0), or null where it is none: `p(F)` of
  /// type `{X, Y: C} → …` where `∀ ⦃X, Y⦄: …` is expected is `λ ⦃X⦄ ↦ λ ⦃Y⦄ ↦
  /// p(F){X}{Y}`, the call itself by η. Filled by metavariables, as a call's
  /// trailing implicit arguments are elsewhere, it would be of another type
  /// (`NatTrans.mk`'s `naturality` given as a proof constant). The generated
  /// Lean writes the λ, which Lean's elaborator does not introduce. As many
  /// binders as both lead with. For [_elabCall].
  _Typed? _asStrictImplicit(IrTerm term, IrTerm type, IrTerm expected) {
    IrBinder? leading(IrTerm t, BinderInfo info) => switch (t) {
      IrPi(:final binder) ||
      IrQuant(
        kind: IrQuantKind.forall,
        bound: null,
        :final binder,
      ) when binder.info == info => binder,
      _ => null,
    };
    IrTerm bodyOf(IrTerm t) => t is IrPi ? t.body : (t as IrQuant).body;

    final binders = <IrBinder>[];
    var own = _unifier.whnf(_meta.instantiate(type));
    var want = _unifier.whnf(_meta.instantiate(expected));
    while (leading(want, BinderInfo.strictImplicit) != null) {
      final binder = leading(own, BinderInfo.implicit);
      if (binder == null) break;
      binders.add(
        IrBinder(binder.name, binder.type, info: BinderInfo.strictImplicit),
      );
      own = bodyOf(own);
      want = bodyOf(want);
    }
    if (binders.isEmpty) return null;
    var body = shiftLooseBVars(term, binders.length);
    for (final (i, binder) in binders.indexed) {
      body = IrApp.indexed(body, IrBVar(binders.length - 1 - i, binder.name));
    }
    var bodyType = own;
    for (final binder in binders.reversed) {
      body = IrLam(binder, body, span: term.span);
      bodyType = IrPi(binder, bodyType);
    }
    return (term: body, type: bodyType);
  }

  /// Whether [type], unfolded where it needs to be, starts with an
  /// implicit binder (`∀ {x}:` or `{x} →`). For [_implicitLambda].
  bool _leadsWithImplicit(IrTerm type) {
    var t = _unifier.whnf(_meta.instantiate(type));
    if (t is! IrPi && t is! IrQuant) t = _unifier.whnfUnfolded(t);
    return switch (t) {
      IrPi(:final binder) ||
      IrQuant(
        kind: IrQuantKind.forall,
        bound: null,
        :final binder,
      ) => binder.info == BinderInfo.implicit,
      _ => false,
    };
  }

  /// Whether [t] holds a metavariable not yet assigned. For
  /// [_implicitLambda].
  bool _hasUnsolvedMVar(IrTerm t) {
    var found = false;
    visitTerm(t, (x, _) {
      if (x is IrMVar && !_meta.isAssigned(x.id)) found = true;
    });
    return found;
  }

  _Typed _coerceTo(_Typed t, IrTerm expected, Expr source) {
    if (_unifier.unify(t.type, expected)) {
      return (term: t.term, type: expected);
    }
    final from = _numericRank(t.type);
    final to = _numericRank(expected);
    if (from != null && to != null && from < to) {
      final target = _meta.instantiate(expected);
      return (term: IrCoe(t.term, target, span: source.span), type: target);
    }
    // A declared coercion from the value's type, possibly followed by the
    // number tower (a coercion into ℤ also reaches ℝ).
    final have = _meta.instantiate(t.type);
    final goal = _meta.instantiate(expected);
    for (final c in _visibleCoercions) {
      if (c.source != have) continue;
      final applied = IrApp(IrConst(c.function), t.term, span: source.span);
      if (c.target == goal) return (term: applied, type: goal);
      final mid = _numericRank(c.target);
      final end = _numericRank(goal);
      if (mid != null && end != null && mid < end) {
        return (term: IrCoe(applied, goal, span: source.span), type: goal);
      }
    }
    final want = _unifier.whnf(_meta.instantiate(expected));
    if (want is IrSort && want.isProp) {
      // Clearer than "Prop is expected" for the most common case: a
      // statement or hypothesis that is not a proposition at all.
      _fail(
        TypeCodes.expectedProposition,
        source.span,
        "expected a proposition, but '${source.span.text}' has type "
        '${_pp(t.type)}',
      );
    }
    final has = _pp(t.type);
    final wanted = _pp(expected);
    // Printed alike, the two differ in what no form prints: an implicit or
    // instance argument (since 0.129.0: `IsTop(a)` at two orders of one
    // type), or, equal otherwise, the type an order relation compares at
    // (since 0.115.0, [IrBinary.at], which `==` leaves out).
    final alike = has == wanted;
    final sameTerms =
        alike && _meta.instantiate(t.type) == _meta.instantiate(expected);
    // A number where a cast exists but is not written ([_elabAscribed]).
    final castFrom = _integerCastSource(t.type);
    final castable =
        castFrom != null && _hasNumberCast(expected, fromInteger: castFrom);
    final written = source.span.text;
    final operand = switch (source) {
      NameExpr() => written,
      _ => '($written: $has)',
    };
    _fail(
      TypeCodes.typeMismatch,
      source.span,
      "type mismatch: '${source.span.text}' has type $has, "
      'but $wanted is expected'
      '${!alike
          ? ''
          : sameTerms
          ? ': its order relations compare at another type, '
                'whose order the order dual reverses'
          : ': the two differ in an implicit or instance argument, '
                'which is not printed'}',
      hints: [
        if (castable)
          'write ($operand: $wanted) to cast it'
        else if (sameTerms)
          'convert the arguments with toDual or ofDual'
        else if (alike)
          'state the instance in braces, as in f{i}(a), to see which is used',
      ],
    );
  }

  /// `(inner: type)`: [inner] against [type], as [_elab]; and since 0.136.0
  /// a number of ℕ or ℤ at a type off the number tower with a cast from it
  /// ([_hasNumberCast]), `(n: R)` at a ring, is Lean's `↑n` there.
  ///
  /// Only as ascribed: elsewhere a `ℕ` where an `R` is expected stays a
  /// mismatch, so a cast into a ring is always visible. And not of
  /// arithmetic, which Lean casts at its leaves (`(n - 1 : R)` is `↑n - 1`):
  /// `((n - 1: ℕ): R)` and `(n: R) - 1` say which is meant.
  _Typed _elabAscribed(Expr inner, IrTerm type) {
    if (_isArithmetic(inner) || _numericRank(type) != null) {
      return _elab(inner, expected: type);
    }
    if (_implicitLambda(inner, type) case final t?) return t;
    final t = _elabCore(inner, type);
    final fromInteger = _integerCastSource(t.type);
    final have = _meta.instantiate(t.type);
    final goal = _meta.instantiate(type);
    // A `coercion f` between the two is the user's own choice, before Lean's
    // cast, as where no type is ascribed ([_coerceTo]).
    final declared = _visibleCoercions.any(
      (c) => c.source == have && c.target == goal,
    );
    if (fromInteger != null &&
        !declared &&
        !_unifier.unify(t.type, type) &&
        _hasNumberCast(type, fromInteger: fromInteger)) {
      final target = _meta.instantiate(type);
      return (term: IrCoe(t.term, target, span: inner.span), type: target);
    }
    return _coerceTo(t, type, inner);
  }

  /// Whether a number of [type] is cast by `Int.cast` (ℤ, true) or by
  /// `Nat.cast` (ℕ, false); null at any other type. For [_elabAscribed] and
  /// [_coerceTo]'s hint.
  bool? _integerCastSource(IrTerm type) => switch (_numericRank(type)) {
    0 => false,
    1 => true,
    _ => null,
  };

  /// Whether Lean's instance search finds a cast from ℤ ([fromInteger]),
  /// else from ℕ, to [type] ([NumberCasts], since 0.136.0). Decides only:
  /// the assignments it makes are undone. For [_elabAscribed] and
  /// [_coerceTo]'s hint.
  bool _hasNumberCast(IrTerm type, {required bool fromInteger}) {
    final mark = _meta.assignmentCount;
    final found = _findNumberCast(type, fromInteger: fromInteger, depth: 0);
    _meta.rollback(mark);
    return found;
  }

  /// [_hasNumberCast]'s search, through at most a few nested types (a bound,
  /// as instance search has). With [needsZero], a matrix's entries, [type]
  /// must have a zero too, which a bare `NatCast` does not give; with
  /// [needsRing], a polynomial's coefficients cast from ℤ, a `Ring`.
  bool _findNumberCast(
    IrTerm type, {
    required bool fromInteger,
    required int depth,
    bool needsZero = false,
    bool needsRing = false,
  }) {
    if (depth > 4) return false;
    bool found(IrTerm entry, {bool? zero, bool? ring}) => _findNumberCast(
      entry,
      fromInteger: fromInteger,
      depth: depth + 1,
      needsZero: zero ?? needsZero,
      needsRing: ring ?? needsRing,
    );
    final t = _unifier.whnf(_meta.instantiate(type));
    final (head, args) = appSpine(t);
    // A type not known yet would unify with any instance's.
    if (head is IrMVar) return false;
    // A number type, below another (`ι → ℝ`): any at least the source's.
    if (_numericRank(t) case final rank?) return rank >= (fromInteger ? 1 : 0);
    final classes = needsRing
        ? NumberCasts.ringClasses
        : NumberCasts.classes(fromInteger: fromInteger);
    if (_hasLocalInstance(t, classes)) {
      return !needsZero || _hasLocalInstance(t, NumberCasts.zeroClasses);
    }
    // `Pi.instNatCast`: the codomain at a fresh variable, as in
    // [_findSDiffInstance].
    if (t is IrPi) {
      return found(instantiate(t.body, IrFVar(_nextFVarId++, t.binder.name)));
    }
    if (head is! IrConst) return false;
    // `Matrix.instNatCastOfZero`: a square matrix's, by its entries, with
    // decidable equality of its indices.
    if (head.ref == Prelude.matrix.ref) {
      return args.length == 3 &&
          _unifier.unifyReducible(args[0], args[1]) &&
          _hasDecidableEquality(args[0]) &&
          found(args[2], zero: true);
    }
    final lean = env.leanName(head.ref);
    if (NumberCasts.isCastWrapper(lean, fromInteger: fromInteger)) {
      return args.length == 1 && found(args.single);
    }
    // A polynomial's coefficients are a semiring by its own argument, which
    // for a cast from ℤ must be their ring's.
    if (NumberCasts.algebra(lean) case (
      :final coefficients,
      :final arguments,
    )) {
      if (args.length != arguments) return false;
      if (NumberCasts.exponents(lean) case final classes?
          when !_hasLocalInstance(args[1], classes)) {
        return false;
      }
      return !fromInteger ||
          found(args[coefficients], ring: true) &&
              _isRingsSemiring(args.last, args[coefficients]);
    }
    // A quaternion's, from ℕ too, by the ring its parts are of.
    if (NumberCasts.isOverRing(lean)) {
      return args.isNotEmpty &&
          _findNumberCast(
            args[0],
            fromInteger: true,
            depth: depth + 1,
            needsRing: true,
          );
    }
    return NumberCasts.isCastType(lean, fromInteger: fromInteger);
  }

  /// Whether [semiring], the instance a polynomial over [coefficients] is at,
  /// is a ring's (since 0.138.0): stated, each instance in scope it uses is
  /// one; left to search, no semiring that is no ring is in scope beside
  /// one, which search might take. With `[Semiring R] [Ring R]`, the cast
  /// from ℤ is at the second's polynomials, and Lean refuses it at the
  /// first's. For [_findNumberCast].
  bool _isRingsSemiring(IrTerm semiring, IrTerm coefficients) {
    final instance = _meta.instantiate(semiring);
    if (instance is IrHole || instance is IrMVar) {
      return !_hasLocalInstance(coefficients, NumberCasts.semiringOnlyClasses);
    }
    final used = <int>{};
    visitTerm(instance, (x, _) {
      if (x is IrFVar) used.add(x.id);
    });
    return _locals
        .where((l) => used.contains(l.fvar.id) && _isClassApp(l.type))
        .every((l) {
          final (head, _) = appSpine(_unifier.whnf(_meta.instantiate(l.type)));
          return head is IrConst &&
              NumberCasts.ringClasses.contains(env.leanName(head.ref));
        });
  }

  /// Whether Lean's instance search finds `DecidableEq(type)`: an instance in
  /// scope that gives it, ℕ, ℤ or ℚ (not ℝ or ℂ), `Fin(n)` or `Bool`, or a
  /// pair of such types. For [_findNumberCast]'s matrices, which undo what it
  /// assigns.
  bool _hasDecidableEquality(IrTerm type) {
    final t = _unifier.whnf(_meta.instantiate(type));
    if (_numericRank(t) case final rank?) return rank <= 2;
    if (t case IrBinary(op: IrBinaryOp.prod, :final left, :final right)) {
      return _hasDecidableEquality(left) && _hasDecidableEquality(right);
    }
    final (head, _) = appSpine(t);
    if (head is IrMVar) return false;
    return head is IrConst &&
            NumberCasts.decidableTypes.contains(env.leanName(head.ref)) ||
        _hasLocalInstance(t, NumberCasts.decidableClasses);
  }

  /// Whether an instance at [type] of one of the [classes] (Lean names of
  /// classes over one type) is in scope, or a family of them (`[∀ i, SDiff
  /// (π i)]`) at an instance of its argument. However it is bound: Lean
  /// takes any local of a class type as an instance. For
  /// [_findSDiffInstance], [_findNumberCast] and [_hasDecidableEquality],
  /// whose callers undo what it assigns.
  bool _hasLocalInstance(IrTerm type, Set<String> classes) {
    for (final l in _locals.reversed) {
      // A family's binders become fresh metavariables, solved by unifying
      // its class argument with [type].
      final arguments = <IrMVar>[];
      var instance = _unifier.whnf(_meta.instantiate(l.type));
      while (instance is IrPi) {
        final argument = _meta.fresh();
        // An instance argument is searched for in turn, which Lean does.
        if (instance.binder.info != BinderInfo.instance) {
          arguments.add(argument);
        }
        instance = _unifier.whnf(instantiate(instance.body, argument));
      }
      final (head, args) = appSpine(instance);
      if (head is! IrConst || args.length != 1) continue;
      // An extern that is no class gives none, whatever its Lean name.
      if (!(env.extern(head.ref)?.isClass ?? true)) continue;
      if (!classes.contains(env.leanName(head.ref))) continue;
      final mark = _meta.assignmentCount;
      // One whose argument the type does not tell (`mk: ℕ → Ring(R)`) is no
      // instance: Lean's search cannot choose it.
      if (_unifier.unifyReducible(args.single, type) &&
          arguments.every((a) => _meta.isAssigned(a.id))) {
        return true;
      }
      _meta.rollback(mark);
    }
    return false;
  }

  int? _numericRank(IrTerm type) {
    final t = _unifier.whnf(_meta.instantiate(type));
    return t is IrConst ? Prelude.byRef(t.ref)?.numericRank : null;
  }

  /// Elaborates [e] as a type; returns the type and the sort it lives in.
  ({IrTerm term, IrSort sort}) _elabType(Expr e) {
    final t = _elabCore(e, null);
    var ty = _unifier.whnf(_meta.instantiate(t.type));
    if (ty is IrMVar) {
      _unifier.unify(ty, IrSort.type);
      ty = IrSort.type;
    }
    if (ty is! IrSort) {
      _fail(
        TypeCodes.notAType,
        e.span,
        "expected a type, but '${e.span.text}' has type ${_pp(t.type)}",
      );
    }
    return (term: t.term, sort: ty);
  }

  void _expectProp(_Typed t, Expr source) {
    final ty = _unifier.whnf(_meta.instantiate(t.type));
    if (ty is IrSort && ty.isProp) return;
    if (ty is IrMVar && _unifier.unify(ty, IrSort.prop)) return;
    _fail(
      TypeCodes.expectedProposition,
      source.span,
      "expected a proposition, but '${source.span.text}' has type ${_pp(t.type)}",
    );
  }

  _Typed _prop(IrTerm term) => (term: term, type: IrSort.prop);

  _Typed _elabCore(Expr e, IrTerm? expected) {
    final s = e.span;
    switch (e) {
      // In a pattern every `_` is a hole, even under a binder named `_`
      // (`∃ _ ∈ ℕ, _ > 0`: the second is no reference to the first).
      case NameExpr(:final name) when patternHoles && name == '_':
        final type = _meta.fresh();
        return (term: _meta.fresh(), type: type);
      case NameExpr(:final name):
        return _instantiateImplicits(_resolvedTerm(_resolveName(name, s), s));
      case AllArgumentsExpr():
        return _resolvedTerm(_localWithAllArguments(e), s);
      case CallExpr(callee: final AllArgumentsExpr callee, :final args):
        return _elabAllArguments(callee, args, s);
      case UniverseLevelsExpr():
        return _instantiateImplicits(_resolvedTerm(_resolveAtLevels(e), s));
      case NatLiteral(:final value):
        final type = _meta.fresh(MVarOrigin.numeral);
        return (term: IrNatLit(value, type, span: s), type: type);
      case DecimalLiteral(:final text):
        final type = _meta.fresh(MVarOrigin.decimal);
        return (term: IrDecLit(text, type, span: s), type: type);
      case StringLiteral(:final value):
        return (term: IrStrLit(value, span: s), type: Prelude.string.term);
      case BoolLiteral(:final value):
        return _prop(IrBoolProp(value, span: s));
      case DurationLiteral():
        _fail(
          SemanticCodes.unsupportedConstruct,
          s,
          'a duration is only meaningful as a strategy argument',
        );
      case ListExpr():
        _fail(
          SemanticCodes.unsupportedConstruct,
          s,
          'a list `[…]` is only meaningful as a strategy argument',
          hints: ['for a finite set, write `{a, b}`'],
        );
      // Arithmetic is a `binop%` tree, at the expected type when it is a
      // larger number type (see `_elabArithmetic`).
      case BinaryExpr(:final op)
          when _arithmeticOps.containsKey(op) || op == BinaryOperator.pow:
        return _elabArithmetic(e, expected);
      case BinaryExpr():
        return _elabBinary(e);
      // Notation for prelude constants, referenced directly so a module's
      // own `ModEq` or `factorial` never captures it.
      case CongruenceExpr(:final left, :final right, :final modulus):
        return _elabCall(_stdConst('ModEq', s), [modulus, left, right], s);
      case FactorialExpr(:final operand):
        return _elabCall(_stdConst('factorial', s), [operand], s);
      case RelationChainExpr(:final operands, :final ops):
        // `a < b ≤ c` means `a < b ∧ b ≤ c` (right-nested, as `∧` is), so it
        // has the same meaning and hash as that spelled-out conjunction.
        Expr conj = BinaryExpr(
          s,
          ops.last,
          operands[ops.length - 1],
          operands[ops.length],
        );
        for (var i = ops.length - 2; i >= 0; i--) {
          conj = BinaryExpr(
            s,
            BinaryOperator.and,
            BinaryExpr(s, ops[i], operands[i], operands[i + 1]),
            conj,
          );
        }
        return _elab(conj, expected: expected);
      case UnaryExpr(op: UnaryOperator.not, :final operand):
        final p = _elab(operand, expected: IrSort.prop);
        _expectProp(p, operand);
        return _prop(IrUnary(IrUnaryOp.not, p.term, span: s));
      case UnaryExpr(op: UnaryOperator.neg):
        return _elabArithmetic(e, expected);
      case AbsExpr(:final operand):
        final x = _elab(operand, expected: expected);
        // Mathlib's `|·|` needs an additive group: none on ℕ (Lean fails to
        // synthesize `AddGroup ℕ`). Inside a larger tree `|n - m|` is a leaf,
        // its body truncated subtraction: an error here, not a later one in
        // Lean.
        if (_numericRank(x.type) == 0) {
          _fail(
            TypeCodes.typeMismatch,
            s,
            "'|·|' needs a type with negation, but '${operand.span.text}' "
            'has type ${_pp(x.type)}',
            hints: [
              'ascribe the operand to ℤ or ℝ: `|(${operand.span.text} : ℤ)|`',
            ],
          );
        }
        return (term: IrUnary(IrUnaryOp.abs, x.term, span: s), type: x.type);
      // `Type(u)` / `Sort(u)`: a sort at a universe level (`Type(u)` is
      // `Sort(u + 1)`, as in Lean).
      case CallExpr(callee: NameExpr(:final name), :final args)
          when (name == 'Type' || name == 'Sort') &&
              args.length == 1 &&
              _lookupLocal(name) == null &&
              !_own.containsKey(name):
        final level = _level(args.single);
        final sortLevel = name == 'Type' ? level.succ() : level;
        return (term: IrSort(sortLevel), type: IrSort(sortLevel.succ()));
      // The instances a call's callee or its trailing braces give are
      // elaborated after its arguments (since 0.92.0, [_flushInstances]).
      // A failed call drops the instances it postponed: a caught failure
      // (a structured proof's step) must leave none for the next.
      case CallExpr(:final callee, :final args):
        final mark = _postponedInstances.length;
        try {
          final fn = _elabCallee(callee);
          final call = _elabCall(
            fn,
            args,
            s,
            expected: expected,
            postponedFrom: mark,
          );
          _flushInstances(mark);
          return call;
        } finally {
          if (_postponedInstances.length > mark) {
            _postponedInstances.removeRange(mark, _postponedInstances.length);
          }
        }
      case InstanceArgsExpr():
        final mark = _postponedInstances.length;
        try {
          final given = _elabInstanceArgs(
            e,
            expected: expected,
            postponedFrom: mark,
          );
          _flushInstances(mark);
          return given;
        } finally {
          if (_postponedInstances.length > mark) {
            _postponedInstances.removeRange(mark, _postponedInstances.length);
          }
        }
      case FieldAccessExpr():
        final qualified = _resolveQualified(e);
        if (qualified != null) {
          return _instantiateImplicits(_resolvedTerm(qualified, s));
        }
        return _elabProjection(e);
      case IndexExpr(:final target, :final index):
        // `a[i]` for a sequence `a: ℕ → α` (any function, in fact) is the
        // application `a(i)`: same IR, so the same meaning and hash.
        final f = _elab(target);
        final ft = _unifier.whnf(_meta.instantiate(f.type));
        if (ft is! IrPi) {
          _fail(
            SemanticCodes.unsupportedConstruct,
            s,
            "'${target.span.text}' has type ${_pp(f.type)}; `a[i]` indexes "
            'a sequence (a function such as ℕ → ℝ)',
            hints: ['write the sequence as a function: `a: ℕ → ℝ`'],
          );
        }
        return _elabCall(f, [index], s);
      case TupleExpr(:final elements):
        final items = [for (final x in elements) _elab(x)];
        var type = items.last.type;
        for (var i = items.length - 2; i >= 0; i--) {
          type = IrBinary(IrBinaryOp.prod, items[i].type, type);
        }
        return (
          term: IrTuple([for (final i in items) i.term], span: s),
          type: type,
        );
      case SetLiteralExpr(:final elements):
        final element =
            (expected == null
                ? null
                : _setElement(_meta.instantiate(expected))) ??
            _meta.fresh();
        final items = [for (final x in elements) _elab(x, expected: element)];
        return (
          term: IrSetLit(element, [for (final i in items) i.term], span: s),
          type: _setOf(element),
        );
      case SetBuilderExpr(:final binder, :final predicate):
        return _elabSetBuilder(binder, predicate, s);
      case SetImageExpr(:final value, :final binder):
        return _elabSetImage(value, binder, s);
      case QuantifierExpr(:final quantifier, :final binders, :final body):
        return _elabQuantifier(quantifier, binders, body, s);
      case BigOperatorExpr(:final op, :final binder, :final body):
        return _elabBigOperator(op, binder, body, expected, s);
      case LambdaExpr(:final binders, :final body):
        return _elabLambda(binders, body, expected, s);
      case LetExpr(:final name, :final type, :final value, :final body):
        // Zeta: elaborate the body with `name` bound, then substitute the
        // value — the same meaning (and hash) as writing it inline.
        final declared = type == null ? null : _elabType(type).term;
        final v = _elab(value, expected: declared);
        if (declared != null && !_unifier.unify(v.type, declared)) {
          _fail(
            TypeCodes.typeMismatch,
            value.span,
            "'${value.span.text}' has type ${_pp(v.type)}, but the let "
            'declares ${_pp(declared)}',
          );
        }
        return _scoped(() {
          final local = _push(
            name.name,
            declared ?? v.type,
            ContextKind.variable,
            span: name.span,
          );
          final b = _elab(body, expected: expected);
          return (
            term: instantiate(_abstractOne(b.term, local.fvar.id), v.term),
            type: instantiate(
              _abstractOne(_meta.instantiate(b.type), local.fvar.id),
              v.term,
            ),
          );
        });
      case IfExpr(:final condition, :final thenBranch, :final elseBranch):
        final c = _elab(condition, expected: IrSort.prop);
        _expectProp(c, condition);
        final t = _elab(thenBranch, expected: expected);
        final f = _elab(elseBranch, expected: t.type);
        return (term: IrIte(c.term, t.term, f.term, span: s), type: t.type);
      case MatchExpr():
        return _elabMatch(e, expected);
      case AscriptionExpr(expr: final inner, :final type):
        return _elabAscribed(inner, _elabType(type).term);
      case DependentTypeExpr(:final kind, :final binder, :final body):
        return _scoped(() {
          final locals = _pushBinder(binder, hypothesesForSets: false);
          final b = _elabType(body);
          var result = b.term;
          var level = b.sort.level;
          for (final l in locals.reversed) {
            final sort = _sortOf(l.type);
            // `{x: α} → β`, `⦃x: α⦄ → β` (since 0.79.0): Lean's binder
            // information, as a `∀`'s; `[i: C] → β` (since 0.109.0) an
            // instance binder, as written (a class-typed `(i: C) → β`
            // stays explicit, as Lean's does).
            final ib = IrBinder(
              l.name,
              l.type,
              info: l.strict
                  ? BinderInfo.strictImplicit
                  : l.implicit
                  ? BinderInfo.implicit
                  : binder.instance
                  ? BinderInfo.instance
                  : BinderInfo.explicit,
            );
            final closed = _abstractOne(result, l.fvar.id);
            result = kind == DependentKind.pi
                ? IrPi(ib, closed, span: s)
                : IrSigma(ib, closed, span: s);
            level = kind == DependentKind.pi && b.sort.isProp
                ? IrLevel.zero
                : IrLevel.max(level, sort.level);
          }
          return (term: result, type: IrSort(level));
        });
      case ErrorExpr():
        throw StateError('ErrorExpr reached elaboration');
    }
  }

  /// The sort of a type already elaborated (best effort: `Type` if unknown).
  IrSort _sortOf(IrTerm type) {
    final t = _unifier.whnf(_meta.instantiate(type));
    if (t is IrSort) return IrSort(t.level.succ());
    // A local type (`α: Type(u)`, since 0.73.0): its own type, not `Type`.
    // `(a: α) → Decidable(…)` is then at `Sort(max(u + 1, 1))`, as Lean
    // has `DecidableRel`'s, not at `Type`.
    if (t is IrFVar) {
      final local = _localType(t.id);
      final sort = local == null
          ? null
          : _unifier.whnf(_meta.instantiate(local));
      if (sort is IrSort) return sort;
    }
    if (t is IrConst) {
      final info = env[t.ref];
      final ty = info == null ? null : _unifier.whnf(info.type);
      if (ty is IrSort) return ty;
    }
    final (head, args) = appSpine(t);
    if (head is IrConst) {
      var ty = env[head.ref]?.type;
      while (ty is IrPi) {
        ty = ty.body;
      }
      if (ty is IrSort) return ty;
    }
    // A member of a local family of types (`α(i)`, since 0.154.0): the sort its
    // family gives, where that is a function type or, as Lean's `TypeVec n`, a
    // definition of one.
    if (head is IrFVar && args.isNotEmpty) {
      IrTerm? family = _localType(head.id);
      for (final a in args) {
        if (family == null) break;
        final pi = _unifier.whnfUnfolded(_meta.instantiate(family));
        family = pi is IrPi ? instantiate(pi.body, a) : null;
      }
      final sort = family == null
          ? null
          : _unifier.whnfUnfolded(_meta.instantiate(family));
      if (sort is IrSort) return sort;
    }
    if (t is IrBinary && t.op.opClass == IrOpClass.relation) {
      return IrSort.prop;
    }
    return IrSort.type;
  }

  _Typed _resolvedTerm(_Resolved r, SourceSpan span) => switch (r) {
    _ResolvedLocal(:final local) => (
      term: IrFVar(local.fvar.id, local.name, span: span),
      type: local.type,
    ),
    _ResolvedConst(:final ref, :final type, :final levels) => (
      term: IrConst(ref, levels: levels, span: span),
      type: type,
    ),
    _ResolvedSelf(:final ref, :final type) => (
      term: IrConst(ref, span: span),
      type: type,
    ),
    _ResolvedSort(:final sort) => (term: sort, type: IrSort(sort.level.succ())),
  };

  /// Applies leading implicit (`{α}`) and instance (`[inst]`) arguments of
  /// [t], as Lean does when a constant is used.
  ///
  /// A strict-implicit one (`⦃x⦄`, since 0.77.0) only when [beforeArgument]
  /// (an explicit argument follows: `h(a)`), as Lean inserts it; a bare
  /// `h` keeps it.
  ///
  /// With [beforeArgument], a proposition is read as the function it is
  /// (since 0.79.0, [propositionAsFunction]): `h: ∀ ⦃x, y⦄: P(x) →
  /// …` applied to `hx` fills `x` and `y`, then takes `hx`, as in Lean. A
  /// bare `h` stays the proposition. So is an inclusion or a negation (since
  /// 0.140.0, [relationAsFunction]): `h: s ⊆ t` applied to `hx: x ∈ s`.
  _Typed _instantiateImplicits(_Typed t, {bool beforeArgument = false}) {
    IrTerm asFunction(IrTerm type) => beforeArgument
        ? propositionAsFunction(type) ??
              relationAsFunction(type, leanNameOf: env.leanName) ??
              type
        : type;

    var term = t.term;
    var type = asFunction(_unifier.whnf(_meta.instantiate(t.type)));
    while (type is IrPi &&
        type.binder.info != BinderInfo.explicit &&
        (beforeArgument || type.binder.info != BinderInfo.strictImplicit)) {
      // An implicit argument's metavariable knows its type (since 0.69.0,
      // for the unifier's constant approximation).
      final arg =
          type.binder.info == BinderInfo.implicit ||
              type.binder.info == BinderInfo.strictImplicit
          ? _meta.fresh(MVarOrigin.general, type.binder.type)
          : const IrHole();
      term = IrApp.indexed(term, arg, span: term.span);
      type = asFunction(_unifier.whnf(instantiate(type.body, arg)));
    }
    return (term: term, type: type);
  }

  /// The variable or hypothesis `@h` names (since 0.152.0); `PL2017` for a
  /// constant, whose implicit arguments are given by name (`f{x := a}`): its
  /// parameters need not be those of the Lean constant it stands for, so
  /// `@f(…)` could not be generated by position. For [_elabCore].
  _ResolvedLocal _localWithAllArguments(AllArgumentsExpr e) {
    final AllArgumentsExpr(target: NameExpr(:name, :span)) = e;
    if (_resolveName(name, span) case final _ResolvedLocal local) return local;
    _fail(
      SemanticCodes.unsupportedConstruct,
      e.span,
      "'@' takes a variable or a hypothesis, but '$name' is a constant",
      hints: ['give its implicit arguments by name: `$name{x := a}`'],
    );
  }

  /// `@h(a, b)` (since 0.152.0): the variable or hypothesis [callee] applied
  /// to [args], one to each parameter by position, implicit and instance ones
  /// too (`_` for one search finds), and with nothing after them filled in. A
  /// proposition is read as the function it is, as in any call
  /// ([_instantiateImplicits]). For [_elabCore].
  _Typed _elabAllArguments(
    AllArgumentsExpr callee,
    List<Expr> args,
    SourceSpan span,
  ) {
    var (:term, :type) = _resolvedTerm(
      _localWithAllArguments(callee),
      callee.span,
    );
    for (final (i, a) in args.indexed) {
      var head = _unifier.whnf(_meta.instantiate(type));
      IrTerm? asFunction() =>
          propositionAsFunction(head) ??
          relationAsFunction(head, leanNameOf: env.leanName);
      // One that unfolds to a function's too, as in any call: `P:
      // MorphismProperty(C)`, which is `∀ ⦃X Y : C⦄, (X ⟶ Y) → Prop`.
      if (head is! IrPi && asFunction() == null) {
        head = _unifier.whnfUnfolded(head);
      }
      final function = asFunction() ?? head;
      if (function is! IrPi) {
        _fail(
          TypeCodes.tooManyArguments,
          a.span,
          "too many arguments: '${callee.span.text}' takes $i, given "
          '${args.length}',
        );
      }
      // `_` for an instance leaves it to search, as a call without `@` does.
      final isSearched =
          function.binder.info == BinderInfo.instance &&
          a is NameExpr &&
          a.name == '_' &&
          _lookupLocal('_') == null;
      final arg = isSearched
          ? IrHole(span: a.span)
          : _elab(a, expected: function.binder.type).term;
      term = IrApp.indexed(term, arg, span: span);
      type = instantiateBeta(function.body, arg);
    }
    _pendingOrderChecks.add((type: type, span: span));
    return (term: term, type: type);
  }

  /// A call's callee. One at instances (`f{i}`) is elaborated here, not
  /// through [_elabCore], whose `f{i}` case elaborates the postponed
  /// instances at once: those of a callee wait for the call's arguments
  /// ([_flushInstances]).
  _Typed _elabCallee(Expr callee) => switch (callee) {
    NameExpr() ||
    FieldAccessExpr() ||
    UniverseLevelsExpr() => _elabCore(callee, null),
    // Its postponed instances are the call's: they start where the call
    // took its mark, which is where this one's start (nothing is added
    // between them).
    InstanceArgsExpr() => _elabInstanceArgs(callee),
    _ => _elab(callee),
  };

  /// The instances `f{i}` gave, not elaborated yet, each with its
  /// parameter's type and the metavariable standing for it in the call
  /// (since 0.92.0). [_giveInstances] adds them; [_flushInstances]
  /// elaborates those of a call once its arguments are, as Lean's
  /// elaborator synthesizes instance arguments last: an instance's type
  /// would otherwise fix the call's implicit arguments before the
  /// arguments do (`Monotone{SubtypePreorder(p)}(f)` fixed `α` as
  /// `Subtype(p)`, where Lean has `f`'s domain, `SetElem(s)`). Cleared by
  /// [_begin], as a failed declaration may leave some.
  final List<({Expr instance, IrTerm type, IrMVar slot})> _postponedInstances =
      [];

  /// Each call's result type, with the call's span (since 0.115.0): its
  /// order relations, substituted into, keep their parameters' types
  /// ([IrBinary.at]), which [_checkOrderRelations] compares with the types
  /// Lean would read them at, once the declaration's types are solved.
  /// [_elabCall] adds them; the check empties it, and so does [_begin], as
  /// a failed declaration may leave some.
  final List<({IrTerm type, SourceSpan span})> _pendingOrderChecks = [];

  /// The Lean structures of bundled maps whose `DFunLike` instance is fixed
  /// by their first two parameters, a domain `A` and a codomain `B`:
  /// `FunLike (α ≃ β) α β`, `FunLike (α →o β) α β`, and the relation maps
  /// (`r →r s`, `r ↪r s`, `r ≃r s`, whose first two parameters are `α`
  /// and `β`), with Mathlib's abbreviations of the last two at `≤`
  /// (`OrderEmbedding`, `OrderIso`) and `α ↪ β`. Each with the number of
  /// Lean's parameters (`OrderHom α β [Preorder α] [Preorder β]`, `RelIso
  /// {α β} (r s)`): an extern stating fewer or others (`RelHom(r, s)`, its
  /// implicit `α`, `β` left out) is not read by position. For
  /// [_giveBundledCoercionOutputs].
  static const _bundledMaps = {
    'Equiv': 2,
    'OrderHom': 4,
    'RelHom': 4,
    'RelEmbedding': 4,
    'RelIso': 4,
    'OrderEmbedding': 4,
    'OrderIso': 4,
    'Function.Embedding': 2,
  };

  /// Gives `DFunLike.coe`'s outputs at a bundled map (since 0.97.0 for
  /// `Equiv`, since 0.98.0 for every one of [_bundledMaps]): when [term]
  /// is the coercion (`DFunLike.coe {F} {α} {β} [inst] e`, told by Lean
  /// name), applied to `e` at least, and `F` is now known as `C(A, B, …)`
  /// of [_bundledMaps], its unassigned `α` is `A` and `β` is `λ _: A ↦ B`,
  /// as `C`'s `DFunLike` instance makes them (both are `outParam`s, which
  /// Lean's search fills from `F`). ProofLang's checker searches no
  /// instance, so without this an over-applied coercion's family was
  /// solved from its arguments instead (`⇑(piCongr h₁ h₂) f (h₁ a)`'s `β →
  /// Z(h₁ a)`, where Lean has `(b: β) → Z(b)`), and a coercion of an
  /// `OrderHom` left its family unsolved (`OrderHom.const_coe_coe`). True
  /// when it solved one. For [_elabCall], at each argument.
  bool _giveBundledCoercionOutputs(IrTerm term) {
    final (head, args) = appSpine(term);
    if (head is! IrConst ||
        env.leanName(head.ref) != 'DFunLike.coe' ||
        args.length < 5) {
      return false;
    }
    final (f, fArgs) = appSpine(_unifier.whnf(_meta.instantiate(args[0])));
    // `F`'s domain and codomain by position: only at Lean's own binders
    // (`F` is a type, applied to every parameter of its extern).
    if (f is! IrConst || _bundledMaps[env.leanName(f.ref)] != fArgs.length) {
      return false;
    }
    // Both meet whatever is known on either side (since 0.98.0; only an
    // unsolved family in 0.97.0): a family the source states (`λ _ ↦ β`)
    // solves `F`'s own arguments in turn (`⇑(OrderHom.apply x)`'s `F :=
    // OrderHom(OrderHom(α, ?β), ?β)` gets its `?β`). True only when this
    // assigned something; a failure assigns nothing.
    final mark = _meta.assignmentCount;
    if (_unifier.unify(args[1], fArgs[0]) &&
        _unifier.unify(
          args[2],
          IrLam(IrBinder('x', fArgs[0]), shiftLooseBVars(fArgs[1], 1)),
        )) {
      return _meta.assignmentCount > mark;
    }
    _meta.rollback(mark);
    return false;
  }

  /// Makes the codomain [dependent] that [_elabCall] invented for a family
  /// applied (`(x: ?A(f)) → ?C(f, x)`, since 0.97.0) independent of its
  /// argument when [argument] is no local variable (`3`, a postponed λ's
  /// slot): `?C(f, 3) =?= ℕ` is no pattern, which the unifier cannot solve,
  /// while Lean's family is then constant in it. `?C := λ a₁ … aₙ x ↦
  /// ?D(a₁, …, aₙ)`, where `n` is [dependent]'s `over`; it still depends on
  /// the type's own arguments. A local variable's (`y`, `x`) stays, for the
  /// pattern the result's type solves. Nothing for a call that invented no
  /// codomain ([dependent] null) or whose codomain is solved already.
  void _dropCodomainDependency(
    ({IrMVar codomain, int over})? dependent,
    IrTerm argument,
  ) {
    if (dependent == null) return;
    if (_meta.isAssigned(dependent.codomain.id)) return;
    if (_meta.instantiate(argument) is IrFVar) return;
    // `?D(a₁, …, aₙ)` under the n + 1 binders: `aₖ` is bound variable
    // `n - k + 1`, `x` (unused) is 0.
    IrTerm body = mkApps(_meta.fresh(), [
      for (var k = dependent.over; k >= 1; k--) IrBVar(k, 'a$k'),
    ]);
    for (var k = 0; k <= dependent.over; k++) {
      body = IrLam(IrBinder(k == 0 ? 'x' : 'a', _meta.fresh()), body);
    }
    _meta.assign(dependent.codomain.id, body);
  }

  /// Elaborates the postponed instances from [mark] on (those given since
  /// the call that took [mark] began), each at its parameter's type, and
  /// solves its metavariable by it; `PL3001` when it is not of that type,
  /// as when it was elaborated in place. For [_elabCore]'s calls.
  void _flushInstances(int mark) {
    while (_postponedInstances.length > mark) {
      _givePostponed(_postponedInstances.removeAt(mark));
    }
  }

  /// Elaborates every postponed instance that is ready ([_isReady]), as
  /// Lean synthesizes an instance as soon as its inputs are known: before
  /// and after each argument of a call ([_elabCall]). `DFunLikeCoe{i}(e,
  /// x)`'s instance is then given once `e` fixes its `F`, before `x`, so
  /// the coercion's domain is the instance's (`SetElem(s)`), not `x`'s
  /// type unfolded; `Monotone{SubtypePreorder(p)}(f)`'s waits for `f`.
  ///
  /// Only the call's own, from [from] on: an inner call (in a λ that is an
  /// argument) never gives an outer call's instance, which would then be
  /// elaborated under the inner binders. Also, ready or not, one whose
  /// metavariable [next] (the next argument's expected type) mentions: the
  /// argument would otherwise solve it by unification, and the term carry
  /// the argument's instance where the user stated another (`le_trans{i}(h1,
  /// h2)`, `h1` at an instance equal to `i` only by unfolding).
  void _flushReadyInstances(int from, {IrTerm? next}) {
    final mentioned = next == null ? null : _meta.instantiate(next);
    bool mentions(IrMVar slot) {
      if (mentioned == null) return false;
      var found = false;
      visitTerm(mentioned, (t, _) {
        if (t is IrMVar && t.id == slot.id) found = true;
      });
      return found;
    }

    for (var i = from; i < _postponedInstances.length;) {
      final p = _postponedInstances[i];
      if (_isReady(p.type) || mentions(p.slot)) {
        _givePostponed(_postponedInstances.removeAt(i));
      } else {
        i++;
      }
    }
  }

  /// Whether a postponed instance of [type] (`C(a, …)`) is ready: its
  /// class's first argument has no unsolved metavariable. Lean synthesizes
  /// once the class's inputs are known, its output parameters (`outParam`,
  /// which ProofLang does not record) excepted; outputs conventionally
  /// come after the inputs (`DFunLike(F, α, β)`'s `α`, `β`), so the first
  /// argument stands for the inputs. An approximation: a class whose first
  /// parameter is an output (`Membership(α, γ)`'s `α`) waits for it, as
  /// every stated instance did before 0.92.0 its call. For
  /// [_flushReadyInstances].
  ///
  /// Since 0.95.0 exactly, for a class whose parameters' types mark its
  /// outputs (an `extern class` with `α: outParam(Sort(v))`, as an import
  /// writes Lean's): ready once every argument that is no output is solved,
  /// as Lean's rule is. A class with no mark (a prelude class, or an
  /// `extern class` written without them) keeps the first-argument
  /// approximation: no mark is no evidence that it has no outputs.
  bool _isReady(IrTerm type) {
    final (head, args) = appSpine(_unifier.whnf(_meta.instantiate(type)));
    if (args.isEmpty) return false;
    bool solved(IrTerm a) => !containsMVar(_meta.instantiate(a));
    if (head is IrConst && !head.ref.isStd) {
      if (env[head.ref]?.type case final classType?) {
        final inputs = <IrTerm>[];
        var marked = false;
        var t = classType;
        for (final a in args) {
          if (t is! IrPi) break;
          if (_isOutParam(t.binder.type)) {
            marked = true;
          } else {
            inputs.add(a);
          }
          t = t.body;
        }
        if (marked) return inputs.every(solved);
      }
    }
    return solved(args.first);
  }

  /// Whether [type] is `outParam(T)`: a class parameter's mark as an
  /// output (since 0.95.0). For [_isReady].
  static bool _isOutParam(IrTerm type) {
    final (head, _) = appSpine(type);
    return head is IrConst && head.ref == Prelude.outParam.ref;
  }

  /// [p]'s instance elaborated at its parameter's type, its metavariable
  /// solved by it. For [_flushInstances] and [_flushReadyInstances].
  void _givePostponed(({Expr instance, IrTerm type, IrMVar slot}) p) {
    final given = _elab(p.instance, expected: _meta.instantiate(p.type));
    if (!_unifier.unify(p.slot, given.term)) {
      _fail(
        TypeCodes.typeMismatch,
        p.instance.span,
        "instance '${p.instance.span.text}' does not fit its parameter, "
        '${_pp(p.type)}',
      );
    }
  }

  /// `f{i₁, …}` (since 0.75.0, `doc/language_spec.md` §5.3): the constant
  /// `f` with its leading instance parameters given, in order, by the
  /// instances (each checked against its parameter's type); its implicit
  /// ones are metavariables, as at any use. The rest of its leading
  /// implicit and instance parameters are then filled as at any use
  /// ([_instantiateImplicits]).
  ///
  /// The callee must be a constant whose parameters are Lean's, since the
  /// Lean generated passes every argument by position (`@f _ i a b`): one
  /// of this module or an imported one (an extern imported from Lean, or a
  /// definition), or an operator's form at an instance
  /// ([Prelude.instanceForms]: `le`, `lt`, `max`, `min`). Not a local (it
  /// has no instance parameters to give), nor another prelude constant,
  /// whose parameters need not be its Lean constant's.
  ///
  /// After a call (since 0.80.0), `f(a){i}`: the call, its trailing
  /// instance parameters left open, then the instances fill those after
  /// its arguments, in order (Lean's `DecidableLE (α) [LE α]`).
  ///
  /// With [expected], a call's arguments are elaborated after it is
  /// propagated past the braces' instances ([_propagateExpectedType]), as
  /// for a call without braces.
  ///
  /// [postponedFrom] is where this call's postponed instances start in
  /// [_postponedInstances] (since 0.92.0, [_elabCall]'s): by default,
  /// those it gives itself.
  _Typed _elabInstanceArgs(
    InstanceArgsExpr e, {
    IrTerm? expected,
    int? postponedFrom,
  }) {
    final from = postponedFrom ?? _postponedInstances.length;
    final target = e.target;
    if (target case CallExpr(:final callee, :final args)
        when callee is NameExpr ||
            callee is FieldAccessExpr ||
            callee is UniverseLevelsExpr ||
            callee is InstanceArgsExpr) {
      // The constant itself (no operator form: those take no instance
      // after their arguments), or one already at instances, `f{i}(a){j}`.
      // `le(a, b){i}`: an operator's name takes braces before its
      // arguments only (`le{i}(a, b)`), unless a local or declaration
      // takes the name.
      if (callee case NameExpr(:final name)
          when Prelude.instanceForms.containsKey(name) &&
              _lookupLocal(name) == null &&
              !_own.containsKey(name) &&
              module.imports.every((m) => env.exportsOf(m)[name] == null)) {
        _fail(
          SemanticCodes.unsupportedConstruct,
          target.span,
          "'${target.span.text}' takes no instance after its arguments: "
          'an operator takes it before them',
          hints: ['write `$name{i}(…)`'],
        );
      }
      final _Typed fn;
      if (callee is InstanceArgsExpr) {
        fn = _elabInstanceArgs(callee, postponedFrom: from);
      } else {
        fn = _instantiateImplicits(_instanceCallee(callee, forms: false));
      }
      final call = _elabCall(
        fn,
        args,
        target.span,
        expected: expected,
        fillTrailing: false,
        postponedFrom: from,
      );
      return _giveInstances(call, e, target.span.text, expected: expected);
    }
    return _giveInstances(
      _instanceCallee(target, forms: true),
      e,
      target.span.text,
      expected: expected,
    );
  }

  /// The constant [target] names, and its type, for explicit instances
  /// ([_elabInstanceArgs]): one whose parameters are Lean's (a constant of
  /// this module or an import, or with [forms] an operator's form at an
  /// instance, [Prelude.instanceForms], or since 0.130.0 a prelude function
  /// of [Prelude.takesInstance]); `PL2017` for anything else.
  _Typed _instanceCallee(Expr target, {required bool forms}) {
    // An operator's name means its form at an instance, unless a local, a
    // declaration of this module or one an import exports takes it: the
    // order of [_resolveName], where these come before the prelude.
    final form =
        forms &&
            target is NameExpr &&
            _lookupLocal(target.name) == null &&
            !_own.containsKey(target.name) &&
            target.name != _currentName &&
            module.imports.every((m) => env.exportsOf(m)[target.name] == null)
        ? Prelude.instanceForms[target.name]
        : null;
    final qualified = target is FieldAccessExpr
        ? _resolveQualified(target)
        : null;
    final _Resolved resolved;
    if (form != null) {
      resolved = _ResolvedConst(form.ref, flexibleLevels(form.type));
    } else if (target is NameExpr) {
      resolved = _resolveName(target.name, target.span);
    } else if (qualified != null) {
      resolved = qualified;
    } else if (target is UniverseLevelsExpr) {
      resolved = _resolveAtLevels(target);
    } else {
      _fail(
        SemanticCodes.unsupportedConstruct,
        target.span,
        "'${target.span.text}' takes no explicit instance: braces follow "
        'the name of a constant (`max{i}(a, b)`) or a call of one',
      );
    }
    return switch (resolved) {
      _ResolvedConst(:final ref) || _ResolvedSelf(:final ref)
          when !ref.isStd || Prelude.takesInstance(ref) =>
        _resolvedTerm(resolved, target.span),
      _ => _fail(
        SemanticCodes.unsupportedConstruct,
        target.span,
        "'${target.span.text}' takes no explicit instance: only a "
        "constant declared in ProofLang or imported from Lean does, the "
        "operators' forms `le`, `lt`, `max` and `min`, and `atTop`, `nhds`, "
        '`Continuous` and `ContinuousAt`',
      ),
    };
  }

  /// [fn] (a constant, or its call) with the instances [e] gives filling
  /// its next instance parameters, in order (its implicit ones before them
  /// metavariables), then its leading implicit and instance parameters
  /// left as at any use ([_instantiateImplicits]). `PL3003` when more are
  /// given than there are before its next explicit parameter. [text] is
  /// the callee as written, for that message. For [_elabInstanceArgs].
  ///
  /// Since 0.82.0 [e] may also give implicit (or instance) parameters by
  /// name, `EqRec{motive := m}`: the walk goes on past the instances to
  /// each named one, the parameters before it filled as at any use (an
  /// implicit a metavariable, an instance left to search). A name that is
  /// no such parameter before the next explicit one is `PL2017`, as is a
  /// name given twice.
  ///
  /// [expected] (since 0.106.0) is the type the call must have, which
  /// [_refuseDualOrderArgument] reads for a named argument at the order
  /// dual of its parameter's type.
  _Typed _giveInstances(
    _Typed fn,
    InstanceArgsExpr e,
    String text, {
    IrTerm? expected,
  }) {
    var term = fn.term;
    var rest = _unifier.whnf(_meta.instantiate(fn.type));
    var given = 0;
    // The named arguments not placed yet, by parameter name.
    final pending = <String, NamedArgument>{};
    for (final n in e.named) {
      if (pending.containsKey(n.name.name)) {
        _fail(
          SemanticCodes.unsupportedConstruct,
          n.span,
          "'${n.name.name}' is given twice in '$text{…}'",
        );
      }
      pending[n.name.name] = n;
    }
    while ((given < e.instances.length || pending.isNotEmpty) &&
        rest is IrPi &&
        rest.binder.info != BinderInfo.explicit) {
      final IrTerm arg;
      final named = pending.remove(rest.binder.name);
      if (named != null) {
        arg = _elab(named.value, expected: rest.binder.type).term;
      } else if (rest.binder.info != BinderInfo.instance) {
        // Only an instance parameter takes a given instance; an implicit
        // one, strict too (since 0.77.0), is a metavariable.
        arg = _meta.fresh(MVarOrigin.general, rest.binder.type);
      } else if (given < e.instances.length) {
        // Postponed (since 0.92.0): a metavariable now, the instance
        // elaborated once the call's arguments are ([_flushInstances]).
        final slot = _meta.fresh(MVarOrigin.general, rest.binder.type);
        _postponedInstances.add((
          instance: e.instances[given],
          type: rest.binder.type,
          slot: slot,
        ));
        arg = slot;
        given++;
      } else {
        // Past the given instances, on the way to a named parameter: this
        // one is left to instance search, as at any use.
        arg = const IrHole();
      }
      term = IrApp.indexed(term, arg, span: e.span);
      // β-reduced where the parameter is applied (since 0.104.0), as an
      // explicit argument's is: a named family (`π := λ x ↦ β`) in a later
      // type's `π(j)` reads `β`, as Lean's term has it (`OrderHom.apply`'s
      // `Pi.evalOrderHom (π := fun _ => β)`).
      rest = _unifier.whnf(_meta.instantiate(instantiateBeta(rest.body, arg)));
    }
    if (given < e.instances.length) {
      _fail(
        TypeCodes.tooManyArguments,
        e.instances[given].span,
        "too many instances: '$text' has $given instance parameter(s) "
        'before its next explicit one, given ${e.instances.length}',
      );
    }
    if (pending.isNotEmpty) {
      final n = pending.values.first;
      _fail(
        SemanticCodes.unsupportedConstruct,
        n.span,
        "'$text' has no implicit parameter named '${n.name.name}' before "
        'its next explicit one',
      );
    }
    // Its order relations, a named argument substituted in, are read with
    // a call's ([_checkOrderRelations], since 0.115.0): this type is the
    // whole result where no explicit argument follows (`f{x := a}`), or
    // the one after them (`f(b){x := a}`).
    _pendingOrderChecks.add((type: rest, span: e.span));
    return _instantiateImplicits((term: term, type: rest));
  }

  /// [fn] applied to [args]. With [expected], the type the call must have,
  /// propagated first where an argument alone would solve an implicit
  /// ambiguously ([_propagateExpectedType]).
  ///
  /// Without [fillTrailing] (since 0.80.0: `f(a){i}`, whose braces give
  /// them), the implicit and instance parameters after the arguments are
  /// left open.
  ///
  /// [postponedFrom] is where the call's own postponed instances start
  /// (since 0.92.0, [_flushReadyInstances]); by default, the call has
  /// none (a call the elaborator builds itself).
  _Typed _elabCall(
    _Typed fn,
    List<Expr> args,
    SourceSpan span, {
    IrTerm? expected,
    bool fillTrailing = true,
    int? postponedFrom,
  }) {
    final from = postponedFrom ?? _postponedInstances.length;
    // λ arguments postponed until the expected type is known (since
    // 0.94.0, [_outrunsExpectedType]), each with its parameter's type and
    // the metavariable standing for it in the call.
    final postponedLambdas = <({Expr lambda, IrTerm type, IrMVar slot})>[];
    var term = fn.term;
    var type = fn.type;
    for (var i = 0; i < args.length; i++) {
      final t = _instantiateImplicits((
        term: term,
        type: type,
      ), beforeArgument: true);
      term = t.term;
      type = _unifier.whnf(_meta.instantiate(t.type));
      if (i == 0 && expected != null) {
        _propagateExpectedType(
          type,
          args.length,
          expected,
          pastTrailing: !fillTrailing,
        );
      }
      // A type not known yet (an unassigned metavariable, or one applied:
      // `default`'s `?α`, a coercion's `?β f`) applied to an argument is a
      // function's (since 0.69.0): `?A → ?B`, as Lean's elaborator makes
      // it, both solved by the argument and the expected type. Only for a
      // constant's application (an implicit result type): a numeral's type
      // is a metavariable too, and `2(x + 1)` stays an error.
      // Dependent (since 0.97.0): for `?M(a₁, …, aₙ)`, `(x: ?A(a₁, …, aₙ))
      // → ?C(a₁, …, aₙ, x)`, so the codomain may depend on the argument and
      // on what the type itself depends on, and the result meets its type
      // as a pattern over the arguments: `Equiv.piComm_apply`'s coercion
      // `⇑(piComm φ) f y x : φ(x, y)` solves `?C(f, y, x) =?= φ(x, y)`, so
      // the family is `λ f ↦ (b: β) → (a: α) → φ(a, b)`, the one Lean's
      // instance gives. `?A → ?B` took the arguments' own names into the
      // family (`β → α → φ(x, y)`). A codomain that does not depend on them
      // is still a pattern's solution (`?C(x) =?= C`, `λ _ ↦ C`). When the
      // type's arguments are no pattern's (`?β(e(x))`), only `x`.
      // Only for a family applied (`?β f`); a bare `?α` (`default`'s) is
      // `?A → ?B`, as Lean makes it: no instance gives its family.
      // The codomain's metavariable and how many of the type's arguments
      // it takes, for the argument's check below ([_dropCodomainDependency]).
      ({IrMVar codomain, int over})? dependent;
      // First, a coercion of a bundled map takes its family from the map's
      // instance, as Lean's does ([_giveBundledCoercionOutputs]): before
      // each argument once `F` is known (since 0.98.0; only before an
      // over-application in 0.97.0), so the coercion's argument meets the
      // instance's domain, not the other way round.
      if (_giveBundledCoercionOutputs(term)) {
        type = _unifier.whnf(_meta.instantiate(type));
      }
      if (appSpine(type) case (IrMVar(:final id), final typeArgs)
          when type is! IrPi &&
              !_meta.isAssigned(id) &&
              appSpine(term).$1 is IrConst) {
        IrTerm function(List<IrTerm> over, IrMVar codomain) {
          // Under the new binder, the type's arguments shift by one.
          final shifted = [for (final a in over) shiftLooseBVars(a, 1)];
          return IrPi(
            IrBinder('x', mkApps(_meta.fresh(), over)),
            mkApps(codomain, [...shifted, const IrBVar(0, 'x')]),
          );
        }

        final codomain = _meta.fresh();
        // Over the type's arguments only when they are a pattern's (distinct
        // local or bound variables): otherwise the unifier's constant
        // approximation would still solve `?β(g(x))` as `λ _ ↦ (x: ?A(g(x)))
        // → ?C(g(x), x)`, whose untyped `?A`, `?C` no pattern nor
        // approximation solves at `g(x)` (`Pick(g(x), y)`: "'y' has type γ,
        // but ?A(g(x)) is expected").
        final overPattern =
            typeArgs.isNotEmpty &&
            typeArgs.every((a) => a is IrFVar || a is IrBVar) &&
            typeArgs.toSet().length == typeArgs.length;
        if (overPattern && _unifier.unify(type, function(typeArgs, codomain))) {
          dependent = (codomain: codomain, over: typeArgs.length);
          type = _unifier.whnf(_meta.instantiate(type));
        } else if (typeArgs.isNotEmpty &&
            _unifier.unify(type, function(const [], codomain))) {
          dependent = (codomain: codomain, over: 0);
          type = _unifier.whnf(_meta.instantiate(type));
        } else if (_unifier.unify(
          type,
          IrPi(IrBinder('x', _meta.fresh()), _meta.fresh()),
        )) {
          type = _unifier.whnf(_meta.instantiate(type));
        }
      }
      // A type that unfolds to a function's (since 0.73.0): a hypothesis
      // `h: Surjective(f)` (`∀ b, ∃ a, f(a) = b`) applied to `y`, or `H:
      // DecidableRel(r)` to two arguments, as Lean's elaborator unfolds it.
      // Its own leading implicit and instance binders are then inserted
      // before the argument is bound, as Lean's `h b` inserts `?y` for an
      // unfolded `{y} → …`. Or to an inclusion or a negation (since 0.140.0).
      if (type is! IrPi) {
        final unfolded = _unifier.whnfUnfolded(type);
        if (unfolded is IrPi
                ? unfolded
                : relationAsFunction(unfolded, leanNameOf: env.leanName)
            case final IrPi function) {
          final t = _instantiateImplicits((
            term: term,
            type: function,
          ), beforeArgument: true);
          term = t.term;
          type = _unifier.whnf(_meta.instantiate(t.type));
        }
      }
      if (type is! IrPi) {
        if (i == 0) {
          _fail(
            TypeCodes.notAFunction,
            span,
            "'${_calleeText(span, args)}' has type ${_pp(type)}, so it cannot "
            'be applied to arguments',
          );
        }
        _fail(
          TypeCodes.tooManyArguments,
          args[i].span,
          'too many arguments: expected $i, given ${args.length}',
        );
      }
      // Stated instances whose inputs are known are given before the
      // argument and after it (since 0.92.0), as Lean synthesizes them.
      _flushReadyInstances(from, next: type.binder.type);
      // A λ with more binders than its expected type knows (since 0.94.0):
      // a metavariable now, elaborated after the call's result meets the
      // expected type, as Lean postpones a `fun` it cannot type yet.
      if (expected != null && _outrunsExpectedType(args[i], type.binder.type)) {
        final slot = _meta.fresh(MVarOrigin.general, type.binder.type);
        postponedLambdas.add((
          lambda: args[i],
          type: type.binder.type,
          slot: slot,
        ));
        term = IrApp.indexed(term, slot, span: span);
        _dropCodomainDependency(dependent, slot);
        type = instantiate(type.body, slot);
        _flushReadyInstances(from);
        continue;
      }
      final arg = _elab(args[i], expected: type.binder.type);
      _dropCodomainDependency(dependent, arg.term);
      term = IrApp.indexed(term, arg.term, span: span);
      // β-reduced where the parameter is applied (since 0.97.0), as
      // Lean's `instantiateForall`: a family argument (`P := λ x ↦ π(e(x))`)
      // in a later parameter's `P(a)` reads `π(e(a))`.
      type = instantiateBeta(type.body, arg.term);
      _flushReadyInstances(from);
    }
    // And after the last argument (since 0.98.0): a coercion applied to
    // its map alone (`⇑(OrderHom.apply x)`, a function) knows `F` only now.
    _giveBundledCoercionOutputs(term);
    if (postponedLambdas.isNotEmpty) {
      // The call's stated instances first (as the call would give them
      // after its arguments), so the expected type cannot fill their slots
      // with its own instances; then the call's type meets the expected
      // one (a failure assigns nothing: the λs then decide, as before);
      // then each λ is elaborated at its parameter's type, now known, and
      // stands for its slot. Not where trailing implicit or instance
      // parameters remain (the call's type is not this one yet): the λs
      // are then only reordered.
      _flushInstances(from);
      final result = _unifier.whnf(_meta.instantiate(type));
      if (result is! IrPi || result.binder.info == BinderInfo.explicit) {
        _unifier.unify(result, expected!);
      }
      for (final p in postponedLambdas) {
        // Another argument may have solved the slot meanwhile (a premise
        // over the λ): the λ must then be that solution.
        final solvedByOthers = _meta.isAssigned(p.slot.id);
        final arg = _elab(p.lambda, expected: _meta.instantiate(p.type));
        if (!_unifier.unify(p.slot, arg.term)) {
          _fail(
            TypeCodes.typeMismatch,
            p.lambda.span,
            solvedByOthers
                ? "'${p.lambda.span.text}' is not what the other arguments "
                      'fix it to, ${_pp(p.slot)}'
                : "'${p.lambda.span.text}' does not have its parameter's "
                      'type, ${_pp(p.type)}',
          );
        }
      }
    }
    // Implicit and instance arguments after the explicit ones (since 0.57.0:
    // `DecidableLE(α)`, `DecidableLE (α) [LE α]`) are filled, as Lean fills
    // them: an implicit by unification (a metavariable), an instance by
    // Lean's instance search (a hole). Not a strict-implicit one (`⦃x⦄`,
    // since 0.77.0): no explicit argument follows it. Nor where the expected
    // type binds it (since 0.144.0, [_asStrictImplicit]).
    if (expected != null && fillTrailing && args.isNotEmpty) {
      if (_asStrictImplicit(term, type, expected) case final function?) {
        _pendingOrderChecks.add((type: function.type, span: span));
        return function;
      }
    }
    var rest = _unifier.whnf(_meta.instantiate(type));
    while (fillTrailing &&
        args.isNotEmpty &&
        rest is IrPi &&
        rest.binder.info != BinderInfo.explicit &&
        rest.binder.info != BinderInfo.strictImplicit) {
      final arg = rest.binder.info == BinderInfo.implicit
          ? _meta.fresh(MVarOrigin.general, rest.binder.type)
          : const IrHole();
      term = IrApp.indexed(term, arg, span: span);
      type = instantiate(rest.body, arg);
      rest = _unifier.whnf(_meta.instantiate(type));
    }
    // Its order relations, substituted into, are read once the
    // declaration's types are solved ([_checkOrderRelations]).
    _pendingOrderChecks.add((type: type, span: span));
    return (term: term, type: type);
  }

  /// Unifies the result type of a call with the [expected] one before its
  /// [count] arguments are elaborated (since 0.71.0), as Lean's elaborator
  /// does (`propagateExpectedType`), but only where elaborating them first
  /// could go wrong: when an explicit parameter's type applies an unsolved
  /// metavariable (`Exists.intro {p} (w) (h : p w)`'s `?p w`). Given `h :
  /// a = a` first, `?p a =?= (a = a)` picks one of many solutions (`λ x ↦ x
  /// = x`), and the expected `∃ x, x = a` then fails; from the expected
  /// type, `?p` is Lean's. Since 0.107.0 also when the result type is a
  /// family indexed by `Nat.succ` of an unsolved metavariable
  /// ([Unifier.isIndexedBySuccOfMVar]: `Matrix.vecCons`'s `Fin(?n.succ) →
  /// α`), whose length Lean solves from the expected type as a numeral.
  /// Elsewhere unchanged: arguments first.
  ///
  /// Only when the [count] parameters are all explicit, and the result type
  /// mentions none of them (it is known before they are). A failed
  /// unification assigns nothing, so the arguments then decide, as before.
  /// Used by [_elabCall], before its first argument.
  ///
  /// With [pastTrailing] (since 0.80.0: `f(w, h){i}`, whose braces give the
  /// trailing instances), the result is the type after those instance and
  /// implicit parameters too, when it mentions none of them.
  void _propagateExpectedType(
    IrTerm type,
    int count,
    IrTerm expected, {
    bool pastTrailing = false,
  }) {
    var rest = type;
    var flexible = false;
    for (var k = 0; k < count; k++) {
      if (rest is! IrPi || rest.binder.info != BinderInfo.explicit) return;
      flexible = flexible || _appliesMVar(_meta.instantiate(rest.binder.type));
      rest = rest.body;
    }
    if (pastTrailing) {
      while (rest is IrPi && rest.binder.info != BinderInfo.explicit) {
        rest = rest.body;
      }
    }
    // The result type, seen from outside the [count] binders: it must not
    // mention them (a dependent result is only known from the arguments).
    if (hasLooseBVars(rest)) return;
    // A length still to solve under `Nat.succ` at the result's own index
    // (since 0.107.0, [Unifier.isIndexedBySuccOfMVar]): the expected type
    // gives it as Lean's numeral (`Fin(?n.succ) → α` against `Fin(2) → α`:
    // `?n := 1`), where the arguments' types would give `Nat.succ(0)`.
    // An arrow's ends (since 0.144.0, [Unifier.hasEndsFromExpectedType]): given
    // `λ X ↦ α.app (F.obj X)` first, `NatTrans.mk`'s `(X: C) → ?F.obj X ⟶
    // ?G.obj X` has no one `?F`; the expected `F ⋙ G ⟶ F ⋙ H` gives it.
    flexible =
        flexible ||
        _unifier.isIndexedBySuccOfMVar(rest) ||
        _unifier.hasEndsFromExpectedType(rest);
    if (!flexible) return;
    final result = _unifier.whnf(_meta.instantiate(rest));
    // A trailing implicit or instance parameter is filled after the
    // arguments ([_elabCall]): the call's type is not this one yet.
    if (result is IrPi && result.binder.info != BinderInfo.explicit) return;
    _unifier.unify(result, expected);
  }

  /// Refuses a call whose result type has an order relation (`≤`, `<`,
  /// `≥`, `>`) that Lean would read at another order than the one it
  /// compares at (since 0.115.0; 0.106.0 refused the argument instead, by
  /// a narrower reading). A relation substituted into keeps its
  /// parameter's type ([IrBinary.at]): `h: (x: α) → (y: α) → x ≤ y`
  /// applied to `a, b: OrderDual(α)` gives `a ≤ b` at `α`, Lean's `@LE.le
  /// α _ a b`. Written out (`a ≤ b`, as the generated Lean and ProofLang
  /// print a relation) it reads at `a`'s type, the order dual, whose order
  /// is the reverse, and the native kernel reads it so too. Refused as a
  /// mismatch, as Lean refuses that term against `a ≤ b` at the order dual.
  ///
  /// Lean's reading type is [_readingType]'s: the first operand's own
  /// type, else the second's, as `binop%` takes the leading operand's
  /// type when the others' unify with it, through arithmetic (`x + 1 ≤
  /// y`). The two types are compared at any depth
  /// ([Unifier.dualParityDiffers]: `α → OrderDual(α)` against `α → α`, a
  /// pointwise order). A relation the call's expected type states at its
  /// own type meets the result's only where their types agree (the
  /// unifier's `_orderTypesDiffer`); the one read here is the result's.
  ///
  /// Run after each `_defaultLiterals` call, once the declaration's types
  /// are solved, so a type a later constraint fixes at the order dual is
  /// read as fixed; one still unknown is not read. Conservative where the
  /// result is never written out (`have p := h(a, b)`, Lean inferring
  /// `p`'s type) or Lean accepts by unfolding (`a ≤ a` at either type):
  /// refused too, as in 0.106.0.
  void _checkOrderRelations() {
    final pending = [..._pendingOrderChecks];
    _pendingOrderChecks.clear();
    // A search pattern's types are holes: no relation of it is written out.
    if (patternHoles) return;
    for (final (:type, :span) in pending) {
      visitTerm(_meta.instantiate(type), (t, _) {
        if (t case IrBinary(:final op, :final left, :final right, at: final at?)
            when op.isOrder) {
          final readAt = _readingType(left) ?? _readingType(right);
          if (readAt == null) return;
          final compared = _meta.instantiate(at);
          final read = _meta.instantiate(readAt);
          if (!_unifier.dualParityDiffers(compared, read)) return;
          _fail(
            TypeCodes.typeMismatch,
            span,
            "'${span.text}' compares at ${_pp(compared)}, but its relation "
            'written out reads at ${_pp(read)}, its operands\' type, whose '
            'order the order dual reverses',
            hints: ['convert the arguments with toDual or ofDual'],
          );
        }
      });
    }
  }

  /// The type Lean's `binop%` would read a relation's [operand] at: its own
  /// type ([_shallowType]: a local's, a constant's, an application of one),
  /// a coercion's target, or, through arithmetic (`x + 1`, `-x`, `x ^
  /// n`'s base), its leading leaf's; null when unknown. For
  /// [_checkOrderRelations].
  IrTerm? _readingType(IrTerm operand) => switch (operand) {
    IrBinary(op: IrBinaryOp.pow, :final left) => _readingType(left),
    IrBinary(:final op, :final left, :final right)
        when op.opClass == IrOpClass.arithmetic =>
      _readingType(left) ?? _readingType(right),
    IrUnary(op: IrUnaryOp.neg, :final operand) => _readingType(operand),
    IrCoe(:final targetType) => targetType,
    _ => _shallowType(operand),
  };

  /// Whether [arg] is a λ with more binders than [expected] (its
  /// parameter's type) gives it, that type ending at an unsolved
  /// metavariable before the λ's binders do (since 0.94.0): `λ x, y, z ↦ …`
  /// against `IsEmpty(α) → ?c`. Lean's elaborator postpones such a `fun`
  /// (it cannot type the binders past the known ones) until the
  /// application's type has met the expected one, which solves `?c`
  /// (`Or.elim`'s motive as `Injective(f)`, not the λ's unfolded `(x, y:
  /// α) → …`). For [_elabCall].
  ///
  /// Conservative: an implicit Π binder in [expected] counts as one of the
  /// λ's (though an implicit λ is inserted for it), and the walk stops at an
  /// unbounded `∀` (a proposition's parameter). Either only misses a λ Lean
  /// would postpone; nothing is postponed that Lean would not.
  bool _outrunsExpectedType(Expr arg, IrTerm expected) {
    if (arg is! LambdaExpr) return false;
    // Its binders, those of λs nested in its body included (`λ x ↦ λ y ↦
    // …`, as an import prints Lean's `fun x y => …`).
    var binders = 0;
    for (Expr e = arg; e is LambdaExpr; e = e.body) {
      for (final b in e.binders) {
        binders += b.names.length;
      }
    }
    var t = _unifier.whnf(_meta.instantiate(expected));
    for (var k = 0; k < binders; k++) {
      if (t is IrPi) {
        t = _unifier.whnf(_meta.instantiate(t.body));
        continue;
      }
      // An implication binds too (`IsEmpty(α) → ?c`, a proposition's
      // arrow, is no Π in the IR).
      if (t case IrBinary(op: IrBinaryOp.implies, :final right)) {
        t = _unifier.whnf(_meta.instantiate(right));
        continue;
      }
      // Run out: an unsolved metavariable where a binder's type should be.
      final (head, _) = appSpine(t);
      return head is IrMVar && !_meta.isAssigned(head.id);
    }
    return false;
  }

  /// Whether [term] applies an unassigned metavariable to an argument
  /// (`?p w`), whose solution from a value is not unique. For
  /// [_propagateExpectedType].
  bool _appliesMVar(IrTerm term) {
    var found = false;
    visitTerm(term, (t, _) {
      if (t is! IrApp) return;
      if (appSpine(t).$1 case IrMVar(:final id) when !_meta.isAssigned(id)) {
        found = true;
      }
    });
    return found;
  }

  static String _calleeText(SourceSpan callSpan, List<Expr> args) {
    final text = callSpan.text;
    final paren = text.indexOf('(');
    return paren > 0 ? text.substring(0, paren) : text;
  }

  _Typed _elabProjection(FieldAccessExpr e) {
    final target = _elab(e.target);
    final type = _unifier.whnf(_meta.instantiate(target.type));
    // `p.1` / `p.2` of a pair `A × B`: Lean's `Prod.fst` / `Prod.snd`. An
    // arrow of a product category is such a pair (since 0.144.0), and so is what
    // unfolds to one (since 0.157.0): a simplex of `X ⊗ Y`, a point of a
    // product of spaces.
    IrTerm pairs() {
      final unfolded = _unifier.whnfUnfolded(type);
      return unfolded is IrBinary && unfolded.op == IrBinaryOp.prod
          ? unfolded
          : type;
    }

    final isComponent = e.field.name == '1' || e.field.name == '2';
    if (_unifier.productArrow(type) ?? (isComponent ? pairs() : type)
        case IrBinary(op: IrBinaryOp.prod, :final left, :final right)
        when isComponent) {
      final first = e.field.name == '1';
      final entry = first ? Prelude.fst : Prelude.snd;
      return (
        term: _apply(entry.term, [left, right, target.term], span: e.span),
        type: first ? left : right,
      );
    }
    final (head, args) = appSpine(type);
    final structure = head is IrConst ? env.structure(head.ref) : null;
    if (structure == null) {
      _fail(
        TypeCodes.noSuchField,
        e.field.span,
        "'${e.target.span.text}' has type ${_pp(target.type)}, which has no "
        "field '${e.field.name}'",
      );
    }
    final values = <IrTerm>[...args];
    for (final f in structure.fields) {
      if (f.name == e.field.name) {
        return (
          term: IrProj(structure.ref, f.name, target.term, span: e.span),
          type: instantiateTelescope(f.type, values),
        );
      }
      values.add(IrProj(structure.ref, f.name, target.term));
    }
    _fail(
      TypeCodes.noSuchField,
      e.field.span,
      "structure '${structure.ref.name}' has no field '${e.field.name}'",
      hints: ['fields: ${structure.fields.map((f) => f.name).join(', ')}'],
    );
  }

  /// Membership `x ∈ S` as a proposition.
  IrTerm _elabMembership(Expr element, Expr set, SourceSpan span) {
    final s = _elab(set);
    final element_ = _requireSet(s, set, membership: true);
    final x = _elab(element, expected: element_);
    return IrBinary(IrBinaryOp.mem, x.term, s.term, span: span);
  }

  /// The element type of [s], which must be a set. [membership] (`∈`, `∉`)
  /// also accepts Lean's collections with a global `Membership` instance
  /// ([_globalMembershipElement]), and [setOperator] (`⊆`, `∪`, `∩`) those
  /// with a global instance of these ([_globalSetOperatorElement]).
  IrTerm _requireSet(
    _Typed s,
    Expr source, {
    bool membership = false,
    bool setOperator = false,
  }) {
    var ty = _unifier.whnf(_meta.instantiate(s.type));
    if (ty is IrMVar) {
      final element = _meta.fresh();
      _unifier.unify(ty, _setOf(element));
      return element;
    }
    final element =
        _setElement(ty) ??
        _membershipElement(ty) ??
        (membership ? _globalMembershipElement(ty) : null) ??
        (setOperator ? _globalSetOperatorElement(ty) : null);
    if (element != null) return element;
    _fail(
      TypeCodes.notASet,
      source.span,
      "expected a set, but '${source.span.text}' has type ${_pp(s.type)}",
      hints: [
        if (ty is IrSort)
          "'${source.span.text}' is a type; bind with `x ∈ ${source.span.text}` "
              'in a quantifier or parameter instead',
      ],
    );
  }

  // -------------------------------------------------------------------
  // Arithmetic, as Lean's `binop%` and `binrel%` elaborate it
  //
  // An arithmetic expression is a tree: its operators (`+ - * / %`,
  // negation, and the base of `^`) and its leaves (anything else: names,
  // numerals, calls, ascriptions). A comparison's two sides make one tree.
  // Each leaf is elaborated on its own; the tree's type is the largest
  // number type among the leaves (and the expected type); a leaf of a
  // smaller number type is cast up *there*, at the leaf. So `1 / (n + 1)`
  // at ℝ, with `n ∈ ℕ`, is `1 / (↑n + 1)` — real division, as Lean reads
  // it — never `↑(1 / (n + 1))`, natural division cast afterwards.

  /// The operators of an arithmetic tree, with their IR operators.
  static const _arithmeticOps = {
    BinaryOperator.add: IrBinaryOp.add,
    BinaryOperator.sub: IrBinaryOp.sub,
    BinaryOperator.mul: IrBinaryOp.mul,
    BinaryOperator.div: IrBinaryOp.div,
    BinaryOperator.mod: IrBinaryOp.mod,
  };

  /// The comparisons whose two sides make one arithmetic tree.
  static const _comparisonOps = {
    BinaryOperator.eq: IrBinaryOp.eq,
    BinaryOperator.neq: IrBinaryOp.ne,
    BinaryOperator.lt: IrBinaryOp.lt,
    BinaryOperator.le: IrBinaryOp.le,
    BinaryOperator.gt: IrBinaryOp.gt,
    BinaryOperator.ge: IrBinaryOp.ge,
  };

  /// [e] as an arithmetic tree, its leaves elaborated without an expected
  /// type. For [_elabArithmetic] and [_elabComparison].
  _Arith _arithTree(Expr e) {
    switch (e) {
      case BinaryExpr(:final op, :final left, :final right)
          when _arithmeticOps.containsKey(op):
        return _ArithBinary(
          _arithmeticOps[op]!,
          _arithTree(left),
          _arithTree(right),
          e.span,
        );
      case BinaryExpr(op: BinaryOperator.pow, :final left, :final right):
        return _ArithPower(_arithTree(left), _elab(right), e.span);
      case UnaryExpr(op: UnaryOperator.neg, :final operand):
        return _ArithNegation(_arithTree(operand), e.span);
      default:
        return _ArithLeaf(e, _elab(e));
    }
  }

  /// The leaves of [tree], left to right. For [_treeType], which reads
  /// their types for the largest number type.
  static Iterable<_ArithLeaf> _leaves(_Arith tree) sync* {
    switch (tree) {
      case _ArithLeaf():
        yield tree;
      case _ArithBinary(:final left, :final right):
        yield* _leaves(left);
        yield* _leaves(right);
      case _ArithPower(:final base):
        yield* _leaves(base);
      case _ArithNegation(:final operand):
        yield* _leaves(operand);
    }
  }

  /// The type the [trees] share: the largest number type among their
  /// leaves' types and [expected] (when it is one); else the first leaf's
  /// type, every other leaf unified with it (by [_arithTerm]). For
  /// [_elabArithmetic] (one tree) and [_elabComparison] (both sides).
  IrTerm _treeType(List<_Arith> trees, IrTerm? expected) {
    IrTerm? best;
    var bestRank = -1;
    void consider(IrTerm type) {
      final rank = _numericRank(type);
      if (rank != null && rank > bestRank) {
        bestRank = rank;
        best = _meta.instantiate(type);
      }
    }

    for (final t in trees) {
      for (final leaf in _leaves(t)) {
        consider(leaf.typed.type);
      }
    }
    if (expected != null) consider(expected);
    return best ?? _leaves(trees.first).first.typed.type;
  }

  /// [tree] as an IR term at [type]: each leaf unified with it, or coerced
  /// to it (`IrCoe` at the leaf for a smaller number, or a declared
  /// coercion). Called by [_elabArithmetic] and [_elabComparison] once
  /// [_treeType] has fixed the type.
  IrTerm _arithTerm(_Arith tree, IrTerm type) {
    switch (tree) {
      // Unified, or coerced as any term is (`_coerceTo`): up the number
      // tower, or by a declared `coercion f` (`-p` at ℤ is `-taxicab(p)`).
      case _ArithLeaf(:final source, :final typed):
        return _coerceTo(typed, type, source).term;
      case _ArithBinary(:final op, :final left, :final right, :final span):
        return IrBinary(
          op,
          _arithTerm(left, type),
          _arithTerm(right, type),
          span: span,
        );
      case _ArithPower(:final base, :final exponent, :final span):
        return IrBinary(
          IrBinaryOp.pow,
          _arithTerm(base, type),
          exponent.term,
          span: span,
        );
      case _ArithNegation(:final operand, :final span):
        return IrUnary(IrUnaryOp.neg, _arithTerm(operand, type), span: span);
    }
  }

  /// An arithmetic expression [e] (see the section comment), at the
  /// larger of its leaves' types and [expected].
  _Typed _elabArithmetic(Expr e, IrTerm? expected) {
    final tree = _arithTree(e);
    final type = _treeType([tree], expected);
    return (term: _arithTerm(tree, type), type: _meta.instantiate(type));
  }

  /// A comparison `left op right` (see the section comment): both sides
  /// one tree.
  _Typed _elabComparison(BinaryExpr e) {
    final left = _arithTree(e.left);
    final right = _againstLeft(left, e.right) ?? _arithTree(e.right);
    final type = _treeType([left, right], null);
    final op = _comparisonOps[e.op]!;
    return _prop(
      IrBinary(
        op,
        _arithTerm(left, type),
        _arithTerm(right, type),
        // An order relation keeps the type it compares at (since 0.115.0,
        // [IrBinary.at]), so a substitution into it keeps that order.
        at: op.isOrder ? type : null,
        span: e.span,
      ),
    );
  }

  /// [right], a comparison's right side, elaborated at the type of [left],
  /// its left side, when both are single terms (no arithmetic) and that
  /// type is known and no number type (since 0.99.0); null otherwise, for
  /// [_elabComparison] to elaborate it alone, as before.
  ///
  /// Lean elaborates both sides alone too (`binrel%`), but postpones a
  /// constraint that is no pattern until the other side fixes it: `?p(↑b)
  /// =?= (↑b = a ∨ ↑b ∈ s)`, `Subtype.mk ↑b h`'s predicate, waits for the
  /// left side's type, `Set.Elem (insert a s)`, which makes it `λ x ↦ x ∈
  /// insert a s`. ProofLang's unifier solves it at once instead, by the
  /// constant approximation (`λ _ ↦ ↑b = a ∨ ↑b ∈ s`), and the sides then
  /// fail to meet (`Equiv.Set.insert_symm_apply_inl`). Elaborating the
  /// right side at the left's type gives it Lean's order. Non-numeric
  /// sides must have one type anyway, so this accepts nothing new; number
  /// types keep the separate path, where the lower side is cast.
  ///
  /// Not when the left side's type has a declared coercion (`coercion
  /// taxicab` from `Point2`): the sides may then have two types, the left
  /// one cast to the right one's number type (`p ≥ n`), as before.
  _ArithLeaf? _againstLeft(_Arith left, Expr right) {
    if (left is! _ArithLeaf || _isArithmetic(right)) return null;
    final type = _unifier.whnf(_meta.instantiate(left.typed.type));
    if (appSpine(type).$1 is IrMVar || _numericRank(type) != null) {
      return null;
    }
    final declared = _meta.instantiate(left.typed.type);
    if (_visibleCoercions.any(
      (c) => c.source == declared || c.source == type,
    )) {
      return null;
    }
    return _ArithLeaf(right, _elab(right, expected: type));
  }

  /// Whether [_arithTree] reads [e] as arithmetic (an operator node), not a
  /// leaf: `+ - * / %`, `^`, unary `-`. For [_againstLeft].
  bool _isArithmetic(Expr e) => switch (e) {
    BinaryExpr(:final op) =>
      _arithmeticOps.containsKey(op) || op == BinaryOperator.pow,
    UnaryExpr(op: UnaryOperator.neg) => true,
    _ => false,
  };

  /// Unifies the types of two operands, inserting a numeric coercion on the
  /// lower one if they are different numeric types.
  (IrTerm, IrTerm, IrTerm) _sameType(_Typed l, _Typed r, Expr rightSource) {
    if (_unifier.unify(l.type, r.type)) return (l.term, r.term, l.type);
    final lr = _numericRank(l.type);
    final rr = _numericRank(r.type);
    if (lr != null && rr != null) {
      if (lr < rr) {
        final t = _meta.instantiate(r.type);
        return (IrCoe(l.term, t), r.term, t);
      }
      final t = _meta.instantiate(l.type);
      return (l.term, IrCoe(r.term, t), t);
    }
    _fail(
      TypeCodes.typeMismatch,
      rightSource.span,
      "type mismatch: '${rightSource.span.text}' has type ${_pp(r.type)}, "
      'but the other side has type ${_pp(l.type)}',
    );
  }

  _Typed _elabBinary(BinaryExpr e) {
    final s = e.span;
    switch (e.op) {
      case BinaryOperator.and || BinaryOperator.or || BinaryOperator.iff:
        final l = _elab(e.left, expected: IrSort.prop);
        _expectProp(l, e.left);
        final r = _elab(e.right, expected: IrSort.prop);
        _expectProp(r, e.right);
        final op = switch (e.op) {
          BinaryOperator.and => IrBinaryOp.and,
          BinaryOperator.or => IrBinaryOp.or,
          _ => IrBinaryOp.iff,
        };
        return _prop(IrBinary(op, l.term, r.term, span: s));

      case BinaryOperator.implies:
        // `→` is implication between propositions and the function type
        // between types — one construct under propositions-as-types.
        final l = _elab(e.left);
        var lt = _unifier.whnf(_meta.instantiate(l.type));
        if (lt is IrMVar) {
          _unifier.unify(lt, IrSort.prop);
          lt = IrSort.prop;
        }
        if (lt is IrSort && lt.isProp) {
          final r = _elab(e.right, expected: IrSort.prop);
          _expectProp(r, e.right);
          return _prop(IrBinary(IrBinaryOp.implies, l.term, r.term, span: s));
        }
        if (lt is IrSort) {
          final r = _elabType(e.right);
          final level = r.sort.isProp
              ? IrLevel.zero
              : IrLevel.max(lt.level, r.sort.level);
          return (
            term: IrPi(IrBinder('_', l.term), r.term, span: s),
            type: IrSort(level),
          );
        }
        _fail(
          TypeCodes.expectedProposition,
          e.left.span,
          "'→' needs a proposition or a type on its left, but "
          "'${e.left.span.text}' has type ${_pp(l.type)}",
        );

      case BinaryOperator.eq ||
          BinaryOperator.neq ||
          BinaryOperator.lt ||
          BinaryOperator.le ||
          BinaryOperator.gt ||
          BinaryOperator.ge:
        return _elabComparison(e);

      // Divisibility is no `binrel%` in Lean: its left side fixes the type,
      // and a right side of another number type is an error there (no cast
      // is inserted). So here too: casting either side whole would change
      // its meaning (`↑(n - 1) ∣ a`, truncated subtraction).
      case BinaryOperator.divides:
        final l = _elab(e.left);
        final r = _elab(e.right);
        final lr = _numericRank(l.type), rr = _numericRank(r.type);
        if (lr != null && rr != null && lr != rr) {
          _fail(
            TypeCodes.typeMismatch,
            e.right.span,
            "type mismatch: the sides of '∣' have types ${_pp(l.type)} and "
            '${_pp(r.type)}',
            hints: [
              'divisibility takes one number type, as in Lean: ascribe a '
                  'side, e.g. `(${e.left.span.text} : ${_pp(r.type)}) ∣ '
                  '${e.right.span.text}`',
            ],
          );
        }
        final (lt, rt, _) = _sameType(l, r, e.right);
        return _prop(IrBinary(IrBinaryOp.dvd, lt, rt, span: s));

      case BinaryOperator.mem || BinaryOperator.notMem:
        final mem = _elabMembership(e.left, e.right, s);
        if (e.op == BinaryOperator.mem) return _prop(mem);
        final m = mem as IrBinary;
        return _prop(IrBinary(IrBinaryOp.notMem, m.left, m.right, span: s));

      case BinaryOperator.subset:
        final l = _elab(e.left);
        _requireSet(l, e.left, setOperator: true);
        // The right side has the left's collection type (Set, Finset, List).
        final r = _elab(e.right, expected: _meta.instantiate(l.type));
        return _prop(IrBinary(IrBinaryOp.subset, l.term, r.term, span: s));

      case BinaryOperator.union ||
          BinaryOperator.inter ||
          BinaryOperator.setMinus:
        final l = _elab(e.left);
        // `\` at a type with an `SDiff` instance that is no set (since
        // 0.83.0: functions, pointwise); a set's otherwise, as before.
        final leftType = _unifier.whnf(_meta.instantiate(l.type));
        if (!(e.op == BinaryOperator.setMinus &&
            leftType is! IrMVar &&
            _setElement(leftType) == null &&
            _hasSDiffInstance(leftType))) {
          _requireSet(l, e.left, setOperator: e.op != BinaryOperator.setMinus);
        }
        // Both operands and the result share the left's collection type.
        final collectionType = _meta.instantiate(l.type);
        final r = _elab(e.right, expected: collectionType);
        final op = switch (e.op) {
          BinaryOperator.union => IrBinaryOp.union,
          BinaryOperator.inter => IrBinaryOp.inter,
          _ => IrBinaryOp.setMinus,
        };
        return (
          term: IrBinary(op, l.term, r.term, span: s),
          type: collectionType,
        );

      // `+ - * / % ^` are `binop%` trees, which `_elabCore` sends to
      // `_elabArithmetic` with the expected type before this method: here
      // they would lose it.
      case BinaryOperator.add ||
          BinaryOperator.sub ||
          BinaryOperator.mul ||
          BinaryOperator.div ||
          BinaryOperator.mod ||
          BinaryOperator.pow:
        throw StateError('arithmetic reached _elabBinary: use _elabArithmetic');

      case BinaryOperator.compose:
        final f = _elab(e.left);
        final g = _elab(e.right);
        final ft = _unifier.whnf(_meta.instantiate(f.type));
        final gt = _unifier.whnf(_meta.instantiate(g.type));
        if (ft is! IrPi || hasLooseBVar(ft.body, 0)) {
          _fail(
            TypeCodes.notAFunction,
            e.left.span,
            "'${e.left.span.text}' has type ${_pp(f.type)}, which is not a "
            'function type',
          );
        }
        if (gt is! IrPi || hasLooseBVar(gt.body, 0)) {
          _fail(
            TypeCodes.notAFunction,
            e.right.span,
            "'${e.right.span.text}' has type ${_pp(g.type)}, which is not a "
            'function type',
          );
        }
        if (!_unifier.unify(gt.body, ft.binder.type)) {
          _fail(
            TypeCodes.typeMismatch,
            s,
            "cannot compose: '${e.right.span.text}' returns ${_pp(gt.body)}, "
            "but '${e.left.span.text}' takes ${_pp(ft.binder.type)}",
          );
        }
        return (
          term: IrBinary(IrBinaryOp.compose, f.term, g.term, span: s),
          type: IrPi(IrBinder('_', gt.binder.type), ft.body),
        );

      case BinaryOperator.product:
        final l = _elabType(e.left);
        final r = _elabType(e.right);
        return (
          term: IrBinary(IrBinaryOp.prod, l.term, r.term, span: s),
          type: IrSort(IrLevel.max(l.sort.level, r.sort.level)),
        );
    }
  }

  _Typed _elabQuantifier(
    Quantifier q,
    List<Binder> binders,
    Expr body,
    SourceSpan span,
  ) => _scoped(() {
    final locals = [
      for (final b in binders) ..._pushBinder(b, hypothesesForSets: false),
    ];
    final p = _elab(body, expected: IrSort.prop);
    _expectProp(p, body);
    final kind = switch (q) {
      Quantifier.forall => IrQuantKind.forall,
      Quantifier.exists => IrQuantKind.exists,
      Quantifier.existsUnique => IrQuantKind.existsUnique,
    };
    var result = p.term;
    for (final l in locals.reversed) {
      // `∀ x > e: P` is `∀ x, x > e → P`; `∃ x > e: P` is `∃ x, x > e ∧ P`
      // (Lean's own unfolding of binder predicates, so the hash matches the
      // spelled-out form).
      if (l.condition case final cond?) {
        result = IrBinary(
          kind == IrQuantKind.forall ? IrBinaryOp.implies : IrBinaryOp.and,
          cond,
          result,
        );
      }
      result = IrQuant(
        kind,
        IrBinder(
          l.name,
          l.type,
          // `∀ {x: α}:`, `∀ ⦃x: α⦄:` (since 0.77.0): Lean's binder
          // information, part of the meaning.
          info: l.kind == ContextKind.instance
              ? BinderInfo.instance
              : l.strict
              ? BinderInfo.strictImplicit
              : l.implicit
              ? BinderInfo.implicit
              : BinderInfo.explicit,
        ),
        l.bound,
        _abstractOne(result, l.fvar.id),
        span: span,
      );
    }
    return _prop(result);
  });

  /// `∏ x ∈ S: f(x)` is `Finset.prod S (λ x ↦ f(x))` (and `∑` likewise
  /// `Finset.sum`): S must be a Finset, and the result has the body's type.
  _Typed _elabBigOperator(
    BigOperator op,
    Binder binder,
    Expr body,
    IrTerm? expected,
    SourceSpan span,
  ) => _scoped(() {
    final local = _pushBinder(binder, hypothesesForSets: false).single;
    if (!local.boundIsFinite) {
      _fail(
        TypeCodes.notASet,
        binder.domain!.span,
        "${op.symbol} ranges over a finite set, but "
        "'${binder.domain!.span.text}' is not a Finset",
        hints: ['use range(n) or a filter `{x ∈ range(n) | P}`'],
      );
    }
    final b = _elabLambdaBody(body, expected, [local]);
    final type = _typeOutside(b.type, {local.fvar.id}, body);
    final fn = IrLam(
      IrBinder(local.name, local.type),
      _abstractOne(b.term, local.fvar.id),
    );
    final entry = op == BigOperator.prod ? Prelude.bigProd : Prelude.bigSum;
    return (
      term: _apply(entry.term, [
        local.type,
        type,
        local.bound!,
        fn,
      ], span: span),
      type: type,
    );
  });

  /// `{f(x) | x ∈ S}` is `Finset.image (λ x ↦ f(x)) S` for a finite S and
  /// `Set.image (λ x ↦ f(x)) S` for a set; the result is a collection of
  /// the value's type, of the same kind as S.
  _Typed _elabSetImage(Expr value, Binder binder, SourceSpan span) =>
      _scoped(() {
        final local = _pushBinder(binder, hypothesesForSets: false).single;
        if (local.bound == null) {
          _fail(
            TypeCodes.notASet,
            binder.domain!.span,
            "a set image ranges over a set, but '${binder.domain!.span.text}' "
            'is a type',
            hints: ['write `{f(x) | x ∈ S}` with S : Set(α) or Finset(α)'],
          );
        }
        // Another collection `∈` reads (a `List`): `Set.image` takes a set,
        // so the generated Lean would not type-check (since 0.127.0).
        if (!local.boundIsSet) {
          _fail(
            TypeCodes.notASet,
            binder.domain!.span,
            "a set image ranges over a set, but '${binder.domain!.span.text}' "
            'is another collection',
            hints: [
              'write `{f(x) | x ∈ {y | y ∈ S}}`, over the set of its '
                  'elements',
            ],
          );
        }
        final v = _elab(value);
        final valueType = _typeOutside(v.type, {local.fvar.id}, value);
        final fn = IrLam(
          IrBinder(local.name, local.type),
          _abstractOne(v.term, local.fvar.id),
        );
        final (entry, former) = local.boundIsFinite
            ? (Prelude.finsetImage, Prelude.finset)
            : (Prelude.setImage, Prelude.set);
        return (
          term: _apply(entry.term, [
            local.type,
            valueType,
            fn,
            local.bound!,
          ], span: span),
          type: IrApp(former.term, valueType),
        );
      });

  _Typed _elabSetBuilder(Binder binder, Expr predicate, SourceSpan span) =>
      _scoped(() {
        if (binder.names.length != 1) {
          _fail(
            SemanticCodes.unsupportedConstruct,
            binder.span,
            'a set builder binds exactly one variable',
          );
        }
        final local = _pushBinder(binder, hypothesesForSets: false).single;
        final p = _elab(predicate, expected: IrSort.prop);
        _expectProp(p, predicate);
        if (local.boundIsFinite) {
          // `{x ∈ S | P}` with S finite is `Finset.filter (λ x ↦ P) S`, so it
          // stays a Finset (its card and products exist).
          final pred = IrLam(
            IrBinder(local.name, local.type),
            _abstractOne(p.term, local.fvar.id),
          );
          return (
            term: _apply(Prelude.filter.term, [local.type, pred, local.bound!]),
            type: IrApp(Prelude.finset.term, local.type),
          );
        }
        return (
          term: IrSetOf(
            IrBinder(local.name, local.type),
            local.bound,
            _abstractOne(p.term, local.fvar.id),
            span: span,
          ),
          type: _setOf(local.type),
        );
      });

  _Typed _elabLambda(
    List<Binder> binders,
    Expr body,
    IrTerm? expected,
    SourceSpan span,
  ) => _scoped(() {
    var expectedType = expected == null
        ? null
        : _unifier.whnf(_meta.instantiate(expected));
    final locals = <_Local>[];
    for (final b in binders) {
      for (final name in b.names) {
        final single = Binder(
          b.span,
          [name],
          b.kind,
          b.domain,
          implicit: b.implicit,
          strict: b.strict,
        );
        final pi = expectedType is IrPi ? expectedType : null;
        final local = _pushBinder(
          single,
          hypothesesForSets: false,
          expectedType: pi?.binder.type,
        ).single;
        if (pi != null) {
          if (!_unifier.unify(local.type, pi.binder.type)) {
            _fail(
              TypeCodes.typeMismatch,
              name.span,
              "parameter '${name.name}' has type ${_pp(local.type)}, but "
              '${_pp(pi.binder.type)} is expected',
            );
          }
          expectedType = _unifier.whnf(instantiate(pi.body, local.fvar));
        } else {
          expectedType = null;
        }
        locals.add(local);
      }
    }
    final b = _elabLambdaBody(body, expectedType, locals);
    var term = b.term;
    var type = b.type;
    for (final l in locals.reversed) {
      // `λ {x: α} ↦ b` (since 0.144.0) is of the type `{x: α} → β`.
      final binder = IrBinder(
        l.name,
        l.type,
        info: l.strict
            ? BinderInfo.strictImplicit
            : l.implicit
            ? BinderInfo.implicit
            : BinderInfo.explicit,
      );
      term = IrLam(binder, _abstractOne(term, l.fvar.id), span: span);
      type = IrPi(binder, _abstractOne(type, l.fvar.id));
    }
    return (term: term, type: type);
  });

  /// The body of a λ over [locals], against [expected], its codomain there.
  ///
  /// A metavariable of [expected] comes from outside the λ, so its value may
  /// not mention the λ's own variables (since 0.144.0; before, the variable
  /// escaped into the declaration): `ofHom(λ f ↦ (extend(t, f)).ι)`, whose
  /// `{X, Y} (h: X → Y)` has a `Y` that is no family over `f`. As Lean
  /// does, the body's type is then reduced until no such variable is left
  /// (`pt(extend(t, f))` is the point `f` ends at), and refused when one is.
  /// For [_elabLambda].
  _Typed _elabLambdaBody(Expr body, IrTerm? expected, List<_Local> locals) {
    if (expected == null) return _elab(body);
    final outer = <IrMVar>[];
    visitTerm(_meta.instantiate(expected), (t, _) {
      if (t is IrMVar) outer.add(t);
    });
    if (outer.isEmpty) return _elab(body, expected: expected);
    final ids = {for (final l in locals) l.fvar.id};
    bool escapes() =>
        outer.any((m) => _mentionsLocal(_meta.instantiate(m), ids));

    final mark = _meta.assignmentCount;
    final result = _elab(body, expected: expected);
    if (!escapes()) return result;
    _meta.rollback(mark);
    final own = _elab(body);
    final type = _reducedWithout(_meta.instantiate(own.type), ids);
    if (!_unifier.unify(type, expected) || escapes()) {
      _failDependentResult(own.type, body);
    }
    return (term: own.term, type: type);
  }

  /// [type], of [body] under the local variables [ids], as it reads outside
  /// them: where one type for every value is needed, that of a sum's terms
  /// (`∑ i ∈ s: f(i)`) or of a set image's elements. Reduced where it
  /// mentions them only in what reduces away (`(λ i ↦ ℝ)(i)`, which unfolding
  /// `EuclideanSpace(ℝ, n)` leaves), else refused (since 0.145.0; before,
  /// the variable escaped and stopped the compiler). For [_elabBigOperator]
  /// and [_elabSetImage].
  IrTerm _typeOutside(IrTerm type, Set<int> ids, Expr body) {
    final known = _meta.instantiate(type);
    if (!_mentionsLocal(known, ids)) return known;
    final reduced = _reducedWithout(known, ids);
    if (_mentionsLocal(reduced, ids)) _failDependentResult(type, body);
    return reduced;
  }

  /// Refuses [body], whose type [type] depends on the variable it is under.
  /// For [_elabLambdaBody] and [_typeOutside].
  Never _failDependentResult(IrTerm type, Expr body) => _fail(
    TypeCodes.typeMismatch,
    body.span,
    'the type of this result, ${_pp(type)}, depends on the variable it is '
    'under, but one type for all of its values is expected',
  );

  /// Whether [t] mentions one of the local variables [ids]. For
  /// [_elabLambdaBody], [_typeOutside] and [_reducedWithout].
  bool _mentionsLocal(IrTerm t, Set<int> ids) {
    var found = false;
    visitTerm(t, (x, _) {
      if (x is IrFVar && ids.contains(x.id)) found = true;
    });
    return found;
  }

  /// [type] with each application in it that mentions one of the locals
  /// [ids], but whose unfolded form does not, replaced by that form. For
  /// [_elabLambdaBody].
  IrTerm _reducedWithout(IrTerm type, Set<int> ids) => transformTerm(type, (
    t,
    _,
  ) {
    // Not one with a loose variable of a binder around it: the unifier
    // reduces closed terms.
    if (t is! IrApp || hasLooseBVars(t) || !_mentionsLocal(t, ids)) return null;
    final reduced = _unifier.whnfUnfolded(t);
    return _mentionsLocal(reduced, ids) ? null : reduced;
  });

  _Typed _elabMatch(MatchExpr e, IrTerm? expected) {
    final scrutinees = [for (final x in e.scrutinees) _elab(x)];
    final resultType = expected ?? _meta.fresh();
    final arms = <IrMatchArm>[];
    for (final arm in e.arms) {
      final patternExprs = scrutinees.length > 1 && arm.pattern is TupleExpr
          ? (arm.pattern as TupleExpr).elements
          : [arm.pattern];
      if (patternExprs.length != scrutinees.length) {
        _fail(
          SemanticCodes.invalidPattern,
          arm.pattern.span,
          'expected ${scrutinees.length} patterns, one per matched value',
        );
      }
      arms.add(
        _scoped(() {
          final mark = _locals.length;
          final patterns = [
            for (var i = 0; i < patternExprs.length; i++)
              _elabPattern(patternExprs[i], scrutinees[i].type),
          ];
          final body = _elab(arm.body, expected: resultType);
          final vars = _locals.sublist(mark);
          final ids = [for (final v in vars) v.fvar.id];
          return IrMatchArm(
            [
              for (var i = 0; i < vars.length; i++)
                IrBinder(
                  vars[i].name,
                  _abstractAll(vars[i].type, ids.sublist(0, i)),
                ),
            ],
            [for (final p in patterns) _abstractAll(p, ids)],
            _abstractAll(body.term, ids),
          );
        }),
      );
    }
    return (
      term: IrMatch(
        [for (final x in scrutinees) x.term],
        arms,
        resultType,
        span: e.span,
      ),
      type: resultType,
    );
  }

  /// Patterns: a variable, a natural literal, `p + n` (the successor
  /// patterns of ℕ, as Lean accepts them), or a constructor of an
  /// inductive type applied to sub-patterns (`leaf`, `node(l, v, r)`).
  IrTerm _elabPattern(Expr p, IrTerm type) {
    // A constructor, bare (`leaf`) or applied (`node(l, v, r)`).
    final (head, args) = switch (p) {
      CallExpr(:final callee, :final args) => (_dottedName(callee), args),
      NameExpr(:final name) => (name, const <Expr>[]),
      _ => (null, const <Expr>[]),
    };
    if (head != null) {
      if (_constructorNamed(head, type) case final ctor?) {
        return _constructorPattern(ctor, args, type, p);
      }
    }
    switch (p) {
      case NameExpr(:final name):
        return _push(name, type, ContextKind.variable, span: p.span).fvar;
      case NatLiteral():
        return _elab(p, expected: type).term;
      case BinaryExpr(
        op: BinaryOperator.add,
        :final left,
        right: final NatLiteral right,
      ):
        final l = _elabPattern(left, type);
        final r = _elab(right, expected: type);
        return IrBinary(IrBinaryOp.add, l, r.term, span: p.span);
      default:
        _fail(
          SemanticCodes.invalidPattern,
          p.span,
          "'${p.span.text}' is not a valid pattern",
          hints: [
            'patterns are variables, naturals, `k + n`, or constructors '
                '`c(p₁, …)`',
          ],
        );
    }
  }

  /// The constructor [name] (bare or `Type.ctor`) refers to, if any — in
  /// a pattern, such a name matches the constructor instead of binding a
  /// variable (as in Lean).
  ///
  /// A prelude constructor (`nil`, `cons`) is one only in a pattern of its
  /// own type ([type] a `List`): elsewhere the name stays a variable, as it
  /// was before `List` had constructors. A type not yet known (a
  /// metavariable) takes the constructor, which then fixes it by
  /// unification: as a variable, `nil` would silently match everything.
  ConstRef? _constructorNamed(String name, IrTerm type) {
    if (_lookupLocal(name) != null) return null;
    final ref =
        _own[name] ??
        [for (final m in module.imports) ?env.exportsOf(m)[name]].firstOrNull;
    if (ref != null) {
      return env[ref]?.kind == ConstKind.constructor ? ref : null;
    }
    final std = Prelude.lookup(name)?.ref;
    final owner = std == null ? null : env.constructorOwners[std];
    if (owner == null) return null;
    final (head, _) = appSpine(_unifier.whnf(_meta.instantiate(type)));
    if (head is IrMVar) return std;
    return head is IrConst && head.ref == owner ? std : null;
  }

  /// `ctor(p₁, …, pₙ)` as a pattern of [type]: the constructor's implicit
  /// parameters are inferred, each sub-pattern gets its field's type, and
  /// the result must be [type].
  IrTerm _constructorPattern(
    ConstRef ctor,
    List<Expr> args,
    IrTerm type,
    Expr source,
  ) {
    // Its universes flexible at this use, as a constructor's term is
    // ([_const]): `List.cons` is at any `Type(u)` (since 0.61.0).
    final t = _instantiateImplicits((
      term: IrConst(ctor, span: source.span),
      type: _meta.atUse(env[ctor]!.type),
    ));
    var term = t.term;
    var ty = _unifier.whnf(_meta.instantiate(t.type));
    for (final a in args) {
      // Implicit fields (`cons({n ∈ ℕ}, x, xs)`) are inferred, not matched.
      final filled = _instantiateImplicits((term: term, type: ty));
      term = filled.term;
      ty = _unifier.whnf(_meta.instantiate(filled.type));
      if (ty is! IrPi) {
        _fail(
          SemanticCodes.invalidPattern,
          a.span,
          "constructor '${ctor.name}' takes fewer arguments",
        );
      }
      final sub = _elabPattern(a, ty.binder.type);
      term = IrApp.indexed(term, sub, span: source.span);
      ty = _unifier.whnf(_meta.instantiate(instantiate(ty.body, sub)));
    }
    if (ty is IrPi) {
      _fail(
        SemanticCodes.invalidPattern,
        source.span,
        "constructor '${ctor.name}' needs more arguments",
      );
    }
    if (!_patternTypeMatches(ctor, ty, type)) {
      _fail(
        TypeCodes.typeMismatch,
        source.span,
        "pattern '${source.span.text}' has type ${_pp(ty)}, but the matched "
        'value has type ${_pp(type)}',
      );
    }
    return term;
  }

  /// Whether a constructor pattern of type [patternType] can match a value
  /// of type [valueType]. For an indexed family only the type and its
  /// parameters must agree: the indices differ by design (`cons` builds
  /// `Vec(α, n + 1)`, the value is a `Vec(α, m)`), and Lean's dependent
  /// pattern matching refines them.
  bool _patternTypeMatches(
    ConstRef ctor,
    IrTerm patternType,
    IrTerm valueType,
  ) {
    final owner = env.constructorOwners[ctor];
    final decl = owner == null ? null : env[owner]?.decl;
    if (decl is! IrInductive || !decl.indexed) {
      return _unifier.unify(patternType, valueType);
    }
    final (ph, pArgs) = appSpine(_unifier.whnf(_meta.instantiate(patternType)));
    final (vh, vArgs) = appSpine(_unifier.whnf(_meta.instantiate(valueType)));
    if (ph != vh || pArgs.length != vArgs.length) return false;
    for (var i = 0; i < decl.params.length && i < pArgs.length; i++) {
      if (!_unifier.unify(pArgs[i], vArgs[i])) return false;
    }
    return true;
  }
}

sealed class _Resolved {
  const _Resolved();
}

final class _ResolvedLocal extends _Resolved {
  final _Local local;

  const _ResolvedLocal(this.local);
}

final class _ResolvedConst extends _Resolved {
  final ConstRef ref;
  final IrTerm type;

  /// The universe levels stated for it (since 0.142.0), [type] being at them.
  final List<IrLevel> levels;

  const _ResolvedConst(this.ref, this.type, {this.levels = const []});
}

/// A recursive reference to the definition being elaborated.
final class _ResolvedSelf extends _Resolved {
  final ConstRef ref;
  final IrTerm type;

  const _ResolvedSelf(this.ref, this.type);
}

final class _ResolvedSort extends _Resolved {
  final IrSort sort;

  const _ResolvedSort(this.sort);
}

/// An arithmetic tree, as Lean's `binop%` elaborates it
/// ([_ModuleElaborator._elabArithmetic]): its operators, and its leaves
/// each elaborated on its own (then cast up to the tree's type).
sealed class _Arith {
  const _Arith();
}

/// A leaf: any term that is not one of the tree's operators.
final class _ArithLeaf extends _Arith {
  final Expr source;
  final _Typed typed;

  const _ArithLeaf(this.source, this.typed);
}

/// `left op right`, [op] `+ - * / %`.
final class _ArithBinary extends _Arith {
  final IrBinaryOp op;
  final _Arith left, right;
  final SourceSpan span;

  const _ArithBinary(this.op, this.left, this.right, this.span);
}

/// `base ^ exponent`: the base in the tree, the exponent of its own type
/// (ℕ by default), as Lean's `HPow` takes it.
final class _ArithPower extends _Arith {
  final _Arith base;
  final _Typed exponent;
  final SourceSpan span;

  const _ArithPower(this.base, this.exponent, this.span);
}

/// `-operand`.
final class _ArithNegation extends _Arith {
  final _Arith operand;
  final SourceSpan span;

  const _ArithNegation(this.operand, this.span);
}

/// `1` → `₁`, for generated hypothesis names `h₁, h₂, …`.
String _subscript(int n) => String.fromCharCodes(
  n.toString().codeUnits.map((c) => 0x2080 + (c - 0x30)),
);
