// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_same.dart';
import '../ir/ir_term.dart';
import '../ir/recorded_answers.dart';
import '../source/source_file.dart';
import '../std/prelude.dart';

enum ConstKind {
  std,
  definition,
  theorem,
  axiom,
  law,
  structure,
  instance,

  /// A Lean/Mathlib constant given a ProofLang name and type.
  extern,

  /// A field of a `class`, as a global function
  /// `{params} → [Class params] → field type` (Lean's class projection,
  /// which Lean generates; nothing is emitted for it).
  classField,

  /// An `inductive` type.
  inductive,

  /// A constructor of an inductive type, as a global function
  /// `{params} → fields → Type params` (Lean generates it).
  constructor,

  /// A `coercion` declaration.
  coercion,
}

/// What the elaborator knows about one constant.
final class ConstInfo {
  final ConstRef ref;
  final ConstKind kind;

  /// The constant's type, closed: parameters become Π binders.
  final IrTerm type;

  /// The elaborated declaration (null for std entries).
  final IrDecl? decl;
  final SourceSpan? span;

  ConstInfo({
    required this.ref,
    required this.kind,
    required this.type,
    this.decl,
    this.span,
  });
}

/// What a declaration can ask an [Environment] of a constant or a name while it
/// is elaborated, hashed or compared (since 0.156.0), as its
/// [Environment.recorder] writes it down. Never of a prelude constant, which is
/// what it is.
enum EnvironmentQuestion {
  /// The constant a module's name stands for: null while it is not declared.
  named,

  /// Whether a declaration's elaboration failed.
  poisoned,

  /// A constant's kind and type.
  signature,

  /// An extern but for its unfolding and what it projects.
  externSignature,

  /// What it projects.
  projection,

  /// What an extern unfolds to.
  unfolding,

  /// What a definition unfolds to.
  definitionUnfolding,

  /// Its semantic hash.
  hash,

  /// The extern of a Lean name.
  siblingNamed,
}

/// Every declaration elaborated so far, across modules, plus the prelude.
/// Modules are elaborated in dependency order, so when a module is
/// elaborated the environment already holds everything it can import.
final class Environment {
  final Map<ConstRef, ConstInfo> _consts = {
    for (final e in Prelude.entries)
      e.ref: ConstInfo(
        ref: e.ref,
        kind: Prelude.inductiveConstructors.containsKey(e.ref)
            ? ConstKind.constructor
            : ConstKind.std,
        type: e.type,
        // A prelude inductive (`List`) carries its declaration, which
        // `match` and the nested-type machinery read.
        decl: Prelude.inductives[e.ref],
      ),
  };

  /// module name → (declaration name → ref), in declaration order.
  final Map<String, Map<String, ConstRef>> _modules = {};

  /// Semantic hash of each user declaration (`semantic_model.md` §5).
  final Map<ConstRef, String> hashes = {};

  /// Declarations whose elaboration failed. References to them are not
  /// reported again (the declaration already has an error), they just make
  /// the referencing declaration fail quietly.
  final Set<ConstRef> _poisoned = {};

  /// Whether [ref]'s elaboration failed.
  bool isPoisoned(ConstRef ref) =>
      _noted(EnvironmentQuestion.poisoned, ref, _poisoned.contains(ref));

  /// Writes down what is asked of the environment while a declaration is
  /// elaborated, to tell later whether that would go the same (since 0.156.0,
  /// `ElaborationMemory`). Null outside an import's checks.
  ///
  /// Each method below that answers of a constant notes it by [_noted]. Those
  /// that do not say so ([exportsOf], [coercions], [constructorOwners]) are of
  /// declarations no import has.
  AnswerRecorder? recorder;

  /// [answer], noted as the one to [question] of [ref]. For [recorder].
  T _noted<T>(EnvironmentQuestion question, ConstRef ref, T answer) {
    final recorder = this.recorder;
    if (recorder != null && !ref.isStd) recorder.note(question, ref, answer);
    return answer;
  }

  /// Notes that [name] of [module] stood for [ref] (null: for nothing yet),
  /// which the elaborator keeps on its own. For [recorder].
  void noteNamed(String module, String name, ConstRef? ref) =>
      recorder?.note(EnvironmentQuestion.named, (module, name), ref);

  /// Whether every one of [answers] is what this environment answers now, so
  /// that what was made of a declaration with them would be made again.
  /// Nothing is noted meanwhile.
  bool stillAnswers(List<RecordedAnswer> answers) {
    assert(recorder?.isRecording != true, 'asks of its own would be noted');
    return answers.every((a) => a.holds(_answerTo(a), _sameAnswer));
  }

  /// What this environment answers now to what [asked] was the answer to. For
  /// [stillAnswers].
  Object? _answerTo(RecordedAnswer asked) {
    if (asked.question == EnvironmentQuestion.named) {
      final (module, name) = asked.subject as (String, String);
      return _modules[module]?[name];
    }
    if (asked.question == EnvironmentQuestion.siblingNamed) {
      return _externsByLeanNameCache[asked.subject];
    }
    final ref = asked.subject as ConstRef;
    return switch (asked.question as EnvironmentQuestion) {
      EnvironmentQuestion.poisoned => isPoisoned(ref),
      EnvironmentQuestion.signature => this[ref],
      EnvironmentQuestion.externSignature => extern(ref),
      EnvironmentQuestion.projection => projection(ref),
      EnvironmentQuestion.unfolding => unfolding(ref),
      EnvironmentQuestion.definitionUnfolding => definitionUnfolding(ref),
      EnvironmentQuestion.hash => hashes[ref],
      EnvironmentQuestion.named ||
      EnvironmentQuestion.siblingNamed => throw StateError('answered above'),
    };
  }

  /// Whether two answers to one question are the same. An information asked
  /// for its kind and type is compared by those alone, and an extern without
  /// its unfolding, which is a question of its own: many lose theirs while an
  /// import is settled. For [stillAnswers].
  static bool _sameAnswer(Object? a, Object? b) => switch ((a, b)) {
    (final ConstInfo a, final ConstInfo b) =>
      a.kind == b.kind && sameTerm(a.type, b.type),
    (final IrExtern a, final IrExtern b) => sameExternSignature(a, b),
    (final IrTerm a, final IrTerm b) => sameTerm(a, b),
    _ => a == b,
  };

  /// [ref]'s kind and type, and its declaration, for one that is no extern or
  /// definition of an import: what an import's declaration asks of another
  /// one's has a method below.
  ConstInfo? operator [](ConstRef ref) =>
      _noted(EnvironmentQuestion.signature, ref, _consts[ref]);

  /// Each module's externs by Lean name, filled as they are added
  /// ([add]), for [siblingNamed]: the unifier asks at failed attempts, too
  /// often to look through a module each time. A declaration never changes
  /// once added, so entries never go stale.
  final Map<(String module, String leanName), ConstRef>
  _externsByLeanNameCache = {};

  /// The extern of Lean name [leanName] that [beside]'s module declares, or
  /// null (since 0.144.0): the unifier's `siblingNamed`.
  ConstRef? siblingNamed(ConstRef beside, String leanName) {
    final key = (beside.module, leanName);
    final sibling = _externsByLeanNameCache[key];
    if (!beside.isStd) {
      recorder?.note(EnvironmentQuestion.siblingNamed, key, sibling);
    }
    return sibling;
  }

  void add(ConstInfo info) {
    if (info.decl case IrExtern(:final leanName)) {
      _externsByLeanNameCache[(info.ref.module, leanName)] = info.ref;
    }
    _consts[info.ref] = info;
    (_modules[info.ref.module] ??= {})[info.ref.name] = info.ref;
  }

  /// Constructor → the inductive type it builds.
  /// (The prelude inductives' constructors are there from the start.)
  final Map<ConstRef, ConstRef> constructorOwners = {
    ...Prelude.inductiveConstructors,
  };

  /// Every `coercion` declared so far (a module sees its own and its
  /// imports').
  final List<IrCoercion> coercions = [];

  /// Exports [ref] under an extra [name] in its module (a class field's bare
  /// name, `op` for `Monoid.op`).
  void alias(String name, ConstRef ref) =>
      (_modules[ref.module] ??= {})[name] = ref;

  void poison(ConstRef ref) {
    _poisoned.add(ref);
    (_modules[ref.module] ??= {})[ref.name] = ref;
  }

  bool hasModule(String name) => _modules.containsKey(name);

  /// The declarations of [module] by name.
  Map<String, ConstRef> exportsOf(String module) =>
      _modules[module] ?? const {};

  /// Leading implicit or instance parameters of [ref]'s type, which display
  /// printers hide (see `IrPrinter.implicitArity`).
  int implicitArity(ConstRef ref) {
    var type = this[ref]?.type;
    var n = 0;
    while (type is IrPi && type.binder.info != BinderInfo.explicit) {
      n++;
      type = type.body;
    }
    return n;
  }

  IrStructure? structure(ConstRef ref) {
    // Whether it is one is told by its kind; an import declares none.
    final d = this[ref]?.decl;
    return d is IrStructure ? d : null;
  }

  /// The extern declaration behind [ref], if it is one: for its signature. What
  /// it unfolds to is asked of [unfolding] and what it projects of
  /// [projection], since [recorder] notes them apart.
  IrExtern? extern(ConstRef ref) =>
      _noted(EnvironmentQuestion.externSignature, ref, _extern(ref));

  /// [extern], noted by its callers as the question they answer.
  IrExtern? _extern(ConstRef ref) {
    final d = _consts[ref]?.decl;
    return d is IrExtern ? d : null;
  }

  /// Transparent externs' and (since 0.78.0) non-recursive definitions'
  /// unfoldings, closed (`λ params, value`), by constant: [unfolding]
  /// builds each once, as the unifier asks for it at every failed attempt.
  /// A declaration never changes once added, so entries never go stale.
  final Map<ConstRef, IrTerm> _unfoldingsCache = {};

  /// What transparent extern [ref] unfolds to, as `λ params, value` (since
  /// 0.65.0; the elaborator's unifier unfolds it), or a prelude entry's
  /// Lean definition (`StdEntry.unfolding`, since 0.73.0: `Surjective`,
  /// `Bijective`); null for any other constant. What Lean unfolds at
  /// reducible transparency, instance search too.
  IrTerm? unfolding(ConstRef ref) {
    if (ref.isStd) return Prelude.byRef(ref)?.unfolding;
    final e = _extern(ref);
    final value = e?.value;
    return _noted(
      EnvironmentQuestion.unfolding,
      ref,
      e == null || value == null ? null : _closed(ref, e.params, value),
    );
  }

  /// [ref]'s Lean name: an extern's, or a prelude entry's (since 0.87.0,
  /// for the unifier's fallbacks that stand for a Lean definition); null
  /// for a ProofLang declaration.
  String? leanName(ConstRef ref) =>
      extern(ref)?.leanName ?? Prelude.byRef(ref)?.leanName;

  /// What projection extern [ref] projects (`projects field N of Ctor`,
  /// since 0.85.0), with its structure's parameter count
  /// ([IrExternProjection.structureParams]); null for any other constant. The
  /// elaborator's unifier reduces it at its constructor.
  ProjectionInfo? projection(ConstRef ref) {
    final e = _extern(ref);
    final p = e?.projection;
    return _noted(
      EnvironmentQuestion.projection,
      ref,
      e == null || p == null
          ? null
          : (
              constructor: p.constructor,
              params: p.structureParams(e.params.length),
              field: p.field,
            ),
    );
  }

  /// What the non-recursive definition [ref] unfolds to, as `λ params,
  /// value` (since 0.78.0), as Lean's elaborator unfolds a `def` at default
  /// transparency (`Order.Preimage(f, s)(x, y)` is `s(f(x), f(y))`); null
  /// for any other constant. Not what instance search sees: the unifier
  /// leaves these out there ([Unifier.unifyReducible]).
  ///
  /// Never a recursive or mutual definition (it unfolds to itself), nor one
  /// whose value holds a hole (`_`) for a type left to infer, which would
  /// match anything once unfolded. An instance left to Lean does not stop it
  /// (since 0.147.0, [valueWithInstances]).
  ///
  /// A prelude entry's own ([StdEntry.definition], since 0.136.0) likewise.
  IrTerm? definitionUnfolding(ConstRef ref) {
    if (ref.isStd) return Prelude.byRef(ref)?.definition;
    return _noted(
      EnvironmentQuestion.definitionUnfolding,
      ref,
      _definitionUnfolding(ref),
    );
  }

  /// [definitionUnfolding] of a constant that is not the prelude's, which notes
  /// it: what it reads of other constants shows in the result.
  IrTerm? _definitionUnfolding(ConstRef ref) {
    final d = _consts[ref]?.decl;
    if (d is! IrDefinition || d.recursive || d.mutual) return null;
    if (_opaqueDefinitionsCache.contains(ref)) return null;
    if (_unfoldingsCache[ref] case final cached?) return cached;
    final value = valueWithInstances(d, (r) => _consts[r]?.type);
    if (value == null) {
      _opaqueDefinitionsCache.add(ref);
      return null;
    }
    return _closed(ref, d.params, value);
  }

  /// What [ref] unfolds to by either: an extern's or prelude entry's
  /// [unfolding], or a definition's ([definitionUnfolding]). What the
  /// elaborator reads the type of an applied local through; for the code
  /// generator, which must agree, and the importer's self-check.
  IrTerm? anyUnfolding(ConstRef ref) =>
      unfolding(ref) ?? definitionUnfolding(ref);

  /// The definitions found not to unfold for a hole in their value
  /// ([valueWithInstances]), for [definitionUnfolding]: each looked at once,
  /// as the unifier asks at every failed attempt.
  final Set<ConstRef> _opaqueDefinitionsCache = {};

  /// [value] closed over [params] (`λ params, value`), cached by [ref] in
  /// [_unfoldingsCache]. For [unfolding] and [definitionUnfolding].
  IrTerm _closed(ConstRef ref, List<IrContextEntry> params, IrTerm value) {
    if (_unfoldingsCache[ref] case final cached?) return cached;
    var closed = value;
    for (final p in params.reversed) {
      final info = p.kind == ContextKind.instance
          ? BinderInfo.instance
          : p.binder.info;
      closed = IrLam(
        IrBinder(p.binder.name, p.binder.type, info: info),
        closed,
      );
    }
    return _unfoldingsCache[ref] = closed;
  }

  /// Identity used by the semantic hasher (`ir_canonical.dart`).
  String identity(ConstRef ref) => ref.isStd
      ? 'std:${ref.name}'
      : (_noted(EnvironmentQuestion.hash, ref, hashes[ref]) ??
            'unhashed:${ref.qualified}');
}
