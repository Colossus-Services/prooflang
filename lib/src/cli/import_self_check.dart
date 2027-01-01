// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:collection/collection.dart';

import '../diagnostics/diagnostic.dart';
import '../importer/ir_to_prooflang.dart';
import '../importer/lean_to_ir.dart';
import '../importer/order_type_check.dart';
import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_same.dart';
import '../ir/ir_term.dart';
import '../ir/recorded_answers.dart';
import '../semantics/compilation.dart';
import '../semantics/elaborator.dart';
import '../semantics/environment.dart';
import '../semantics/project.dart';

/// The result of an import, before it is written: the ProofLang source and
/// how the self-check went.
final class ImportOutcome {
  /// The ProofLang source; empty unless [isWhole].
  final String source;
  final ImportedModule imported;

  /// Declarations whose re-elaborated hash differs from the imported one:
  /// an importer bug, never shipped silently.
  final List<String> mismatches;

  /// Diagnostics from re-elaborating the printed source; none unless [isWhole].
  final List<Diagnostic> diagnostics;

  /// The printed source, re-elaborated (since 0.58.0: `find --lean`
  /// searches its theorems). Without its proofs unless [isWhole].
  final Compilation compilation;

  /// Whether the whole source was written, parsed and elaborated for this, as
  /// for what is shipped, not only what had changed since an earlier check
  /// (since 0.156.0, [ImportChecker]).
  final bool isWhole;

  ImportOutcome(
    this.source,
    this.imported,
    this.mismatches,
    this.diagnostics,
    this.compilation, {
    this.isWhole = true,
  });

  bool get ok =>
      mismatches.isEmpty &&
      !diagnostics.any((d) => d.isError) &&
      imported.theorems.isNotEmpty;
}

/// Converts an export, prints it, and checks the printed ProofLang: it is
/// parsed and elaborated again, and every declaration's semantic hash must
/// equal the hash computed from Lean's `Expr` — so the file means exactly
/// what the Lean declarations state.
ImportOutcome importAndCheck(
  ImportedModule imported, {
  List<String> comment = const [],
}) => _checkedWhole(imported, comment: comment);

/// [importAndCheck], printing with [printer] and keeping in [memory] what each
/// declaration elaborates to and in [comparisons] how it compares, when given.
/// For [importAndCheck] and [ImportChecker.check].
ImportOutcome _checkedWhole(
  ImportedModule imported, {
  required List<String> comment,
  ImportPrinter printer = const ImportPrinter(),
  ElaborationMemory? memory,
  _Comparisons? comparisons,
}) {
  final source = printer.print(imported, comment: comment);
  final path = 'import/${imported.module.split('.').join('/')}.prooflang';
  final c = Compilation.run(
    MemorySourceProvider({path: source}),
    root: 'import',
    config: null,
    entryPaths: [path],
    memory: memory,
    declarationTexts: memory == null
        ? const {}
        : printer.declarationTexts(imported),
  );
  return ImportOutcome(
    source,
    imported,
    _mismatches(imported, c, comparisons),
    c.diagnostics,
    c,
  );
}

/// Checks an import again and again while it is settled
/// (`checkDroppingMismatches`), each time doing anew only what comes out
/// otherwise than before (since 0.156.0).
///
/// Between two checks a few declarations are printed otherwise, or lose what
/// they unfold to. The others are printed, elaborated and compared with what
/// was imported only where something they asked of those has another answer
/// ([RecordedAnswer]); the rest keeps its result. The first check is whole, as
/// [importAndCheck]'s is, and what is written must be
/// ([ImportOutcome.isWhole]): whoever writes it checks it once more, whole.
final class ImportChecker {
  /// The comment lines to head an import with.
  final List<String> Function(ImportedModule imported) commentOf;

  /// Prints for the checks, and for whoever settles the import.
  final ImportPrinter printer = ImportPrinter(printed: PrintedDeclarations());

  final ElaborationMemory _memory = ElaborationMemory();
  final _Comparisons _comparisons = _Comparisons();
  bool _hasChecked = false;

  ImportChecker({this.commentOf = _noComment});

  static List<String> _noComment(ImportedModule _) => const [];

  /// [importAndCheck] of [imported], whole at first. Afterwards the outcome has
  /// the same mismatches, without what only the finished import is read for
  /// ([ImportOutcome.isWhole]).
  ImportOutcome check(ImportedModule imported) {
    if (!_hasChecked) {
      _hasChecked = true;
      return _checkedWhole(
        imported,
        comment: commentOf(imported),
        printer: printer,
        memory: _memory,
        comparisons: _comparisons,
      );
    }
    final c = Compilation.again(
      imported.module,
      printer.declarationTexts(imported),
      _memory,
    );
    return ImportOutcome(
      '',
      imported,
      _mismatches(imported, c, _comparisons),
      const [],
      c,
      isWhole: false,
    );
  }
}

/// How each declaration compared with what was imported the last time, to
/// compare again only those where that may come out otherwise. For
/// [ImportChecker].
final class _Comparisons {
  final Map<String, _Comparison> _latestCache = {};

  /// The synonyms the comparisons were made with
  /// ([ImportedModule.reducible]).
  Set<ConstRef>? _reducible;

  /// Forgets everything where [reducible] is not what it was.
  void _startWith(Set<ConstRef> reducible) {
    if (!const SetEquality<ConstRef>().equals(_reducible, reducible)) {
      _latestCache.clear();
    }
    _reducible = reducible;
  }

  /// Whether [imported], of the hash [hash], is what it was read back as,
  /// [read], in [env]: as it was before, or by [compare].
  bool _matches(
    IrDecl imported,
    String? hash,
    IrDecl read,
    Environment env,
    bool Function() compare,
  ) {
    final name = imported.ref.name;
    final before = _latestCache[name];
    if (before != null &&
        identical(before.read, read) &&
        before.hash == hash &&
        sameDecl(before.imported, imported) &&
        env.stillAnswers(before.answers)) {
      before.imported = imported;
      return before.matches;
    }
    final recorder = env.recorder;
    recorder?.begin();
    final matches = compare();
    if (recorder != null) {
      _latestCache[name] = _Comparison(
        imported,
        hash,
        read,
        recorder.end(),
        matches: matches,
      );
    }
    return matches;
  }
}

/// Whether one declaration was read back as it was [imported], when it was
/// [read] back so, given [answers] to what was asked. For [_Comparisons].
final class _Comparison {
  /// Replaced by a later object found the same, as [RecordedAnswer] replaces
  /// its answers.
  IrDecl imported;
  final String? hash;
  final IrDecl read;
  final List<RecordedAnswer> answers;
  final bool matches;

  _Comparison(
    this.imported,
    this.hash,
    this.read,
    this.answers, {
    required this.matches,
  });
}

/// The names of [imported]'s declarations that the printed source, compiled as
/// [c], does not mean the same by, compared as [comparisons] has it or anew.
/// For [importAndCheck] and [ImportChecker].
List<String> _mismatches(
  ImportedModule imported,
  Compilation c,
  _Comparisons? comparisons,
) {
  final mismatches = <String>[];
  final unfoldingHasher = _unfoldingHasher(c.environment.projection);
  final elaborated = c.elaboration.modules
      .where((m) => m.name == imported.module)
      .firstOrNull;
  // Each declaration as re-elaborated, for the comparisons beyond its hash.
  final elaboratedByName = <String, IrDecl>{
    for (final d in elaborated?.decls ?? const <IrDecl>[]) d.ref.name: d,
  };
  final orderTypes = OrderTypeCheck(
    hasher: SemanticHasher(
      c.environment.identity,
      projectionOf: c.environment.projection,
    ),
    reducible: imported.reducible,
    unfoldingOf: c.environment.anyUnfolding,
  );
  final externByName = {for (final e in imported.externs) e.ref.name: e};
  // The proofs that a class holds (since 0.158.0): `HasPullback g f`, by an
  // open immersion. Left out only inside what is never written
  // ([_withoutHiddenProofs]): one that is missing where the text is read is
  // missing for Lean too.
  final classProofs = {
    for (final e in imported.externs)
      if (appSpine(e.type).$1 case IrConst(:final ref))
        if (externByName[ref.name] case IrExtern(
          isClass: true,
          type: IrSort(isProp: true),
        ))
          e.ref.name: e,
  };
  final abstractedProofs = {
    for (final e in imported.externs)
      if (e.leanName.contains('._proof_')) e.ref.name: e,
  };
  // Whether the theorem [d] and what it was read back as differ only in which
  // proof Lean set apart stands for a proposition (since 0.154.0). A theorem
  // only: an extern taken so settles in a form that what mentions it may not
  // read back in, where naming its implicit arguments gives it the same proofs
  // (`Multiequalizer` lost 36 theorems so). But since 0.158.0 an extern with no
  // unfolding may differ in a hidden proof that a class holds ([classProofs]),
  // as a theorem may.
  bool sameButForProofs(IrDecl d, IrDecl? read) {
    if (abstractedProofs.isEmpty && classProofs.isEmpty) return false;
    IrTheorem left(IrTheorem t, {required bool isTheorem}) {
      final hidden = _mapTerms(
        t,
        (term) => _withoutHiddenProofs(term, classProofs, externByName),
      );
      return isTheorem
          ? _mapTerms(hidden, (term) => _withoutProofs(term, abstractedProofs))
          : hidden;
    }

    final (IrTheorem, IrTheorem)? compared = switch ((d, read)) {
      (final IrTheorem d, final IrTheorem read) => (
        left(d, isTheorem: true),
        left(read, isTheorem: true),
      ),
      (final IrExtern d, final IrExtern read)
          when d.value == null && read.value == null =>
        (
          left(_signatureOf(d), isTheorem: false),
          left(_signatureOf(read), isTheorem: false),
        ),
      _ => null,
    };
    if (compared == null) return false;
    final (stated, readBack) = compared;
    return unfoldingHasher.hashDecl(stated) ==
            unfoldingHasher.hashDecl(readBack) &&
        !orderTypes.declsDiffer(stated, readBack);
  }

  // Whether [d] is what it was read back as, [read], of the same hash.
  bool sameBeyondHash(IrDecl d, IrDecl read) {
    // The same meaning but for the type an order relation compares at
    // (since 0.125.0), which the semantic hash leaves out.
    if (orderTypes.declsDiffer(d, read)) return false;
    if (d is! IrExtern) return true;
    // An extern's hash leaves its unfolding out (since 0.65.0), so the
    // unfolding is compared on its own.
    final value = d.value;
    if (value == null) return true;
    final elaboratedValue = read is IrExtern ? read.value : null;
    return elaboratedValue != null &&
        unfoldingHasher.hashTerm(elaboratedValue) ==
            unfoldingHasher.hashTerm(value) &&
        !orderTypes.termsDiffer(value, elaboratedValue);
  }

  comparisons?._startWith(imported.reducible);
  for (final d in [
    ...imported.externs,
    ...imported.definitions,
    ...imported.theorems,
  ]) {
    final read = elaboratedByName[d.ref.name];
    final again = elaborated?.hashes[ConstRef(imported.module, d.ref.name)];
    final hash = imported.hashes[d.ref];
    final bool matches;
    if (again != hash) {
      // Compared anew each time: it reads the externs of [abstractedProofs].
      matches = sameButForProofs(d, read);
    } else if (read == null) {
      // Neither has a hash.
      matches = d is! IrExtern || d.value == null;
    } else if (comparisons == null) {
      matches = sameBeyondHash(d, read);
    } else {
      matches = comparisons._matches(
        d,
        hash,
        read,
        c.environment,
        () => sameBeyondHash(d, read),
      );
    }
    if (!matches) mismatches.add(d.ref.name);
  }
  return mismatches;
}

/// [term] with each proof among [proofs], the names of those Lean set apart
/// (`f._proof_1`), left out with its arguments (`_`): a hidden argument may be
/// read back as another proof of the same proposition, and any two are equal in
/// Lean. The proposition is told by the rest of the term. One read back with an
/// argument still to fill, but for the instances search finds, stays: Lean could
/// not fill it either (`ComposableArrows.Precomp.map_succ_succ`). For
/// [_mismatches].
IrTerm _withoutProofs(IrTerm term, Map<String, IrExtern> proofs) =>
    transformTerm(term, (part, _) {
      final (head, args) = appSpine(part);
      final proof = head is IrConst ? proofs[head.ref.name] : null;
      if (proof == null || args.length > proof.params.length) return null;
      for (final (i, a) in args.indexed) {
        if (a is IrHole && proof.params[i].kind != ContextKind.instance) {
          return null;
        }
      }
      return const IrHole();
    });

/// [term] with each proof among [proofs] left out as [_withoutProofs] leaves it,
/// but only inside an end of an arrow that has a property (since 0.158.0): the
/// pullback `X` in `IsOpenImmersion (pullback.fst g f)`, which comes from the
/// arrow's type, with the proof that it exists left to search. Such a class, as
/// [externs] declare it, by name, takes no parameter of its own: `{X} {Y} (f)`
/// are of what its type unfolds to, and neither the text nor the generated Lean
/// writes the first two. Any other hidden argument the generated Lean may write
/// (`LeanCodegen`'s `_writesCategoryStructure`), and the proof would then be one
/// Lean needs and does not find. For [_mismatches].
IrTerm _withoutHiddenProofs(
  IrTerm term,
  Map<String, IrExtern> proofs,
  Map<String, IrExtern> externs,
) => transformTerm(term, (part, _) {
  if (part is! IrApp) return null;
  final (head, args) = appSpine(part);
  final declared = head is IrConst ? externs[head.ref.name] : null;
  if (declared == null || !declared.isClass || declared.params.isNotEmpty) {
    return null;
  }
  return mkApps(head, [
    for (final (i, a) in args.indexed)
      i < args.length - 1
          ? _withoutProofs(a, proofs)
          : _withoutHiddenProofs(a, proofs, externs),
  ]);
});

/// The signature of the extern [e], its parameters and its type, in the shape of
/// a theorem, for the comparisons of [_mismatches].
IrTheorem _signatureOf(IrExtern e) =>
    IrTheorem(e.ref, context: e.params, statement: e.type);

/// The theorem [t] with [map] applied to its statement and to the types of its
/// parameters. For [_mismatches].
IrTheorem _mapTerms(IrTheorem t, IrTerm Function(IrTerm) map) => IrTheorem(
  t.ref,
  context: [
    for (final e in t.context)
      IrContextEntry(e.binder.withType(map(e.binder.type)), e.kind),
  ],
  statement: map(t.statement),
);

/// Compares an imported extern's unfolding with the one its printed form
/// elaborates to, for [_mismatches]: both mention the same module's
/// constants, so a constant's qualified name identifies it. A projection
/// at its constructor hashes as its field (since 0.85.0), by the printed
/// module's projection externs ([projectionOf]), as the declarations'
/// hashes do on both sides.
SemanticHasher _unfoldingHasher(ProjectionLookup projectionOf) =>
    SemanticHasher(_qualifiedName, projectionOf: projectionOf);

/// A constant's identity for [_unfoldingHasher].
String _qualifiedName(ConstRef ref) => ref.qualified;
