// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:args/command_runner.dart';

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_renderer.dart';
import '../importer/differing_implicits.dart';
import '../importer/ir_to_prooflang.dart';
import '../importer/lean_export.dart';
import '../importer/lean_exporter_runner.dart';
import '../importer/lean_to_ir.dart';
import '../importer/order_type_check.dart';
import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';
import '../lean/lean_project.dart';
import '../lean/toolchain.dart';
import '../semantics/compilation.dart';
import '../semantics/project.dart';
import '../syntax/lexer.dart';
import 'lean_commands.dart';

/// The result of an import, before it is written: the ProofLang source and
/// how the self-check went.
final class ImportOutcome {
  final String source;
  final ImportedModule imported;

  /// Declarations whose re-elaborated hash differs from the imported one:
  /// an importer bug, never shipped silently.
  final List<String> mismatches;

  /// Diagnostics from re-elaborating the printed source.
  final List<Diagnostic> diagnostics;

  /// The printed source, re-elaborated (since 0.58.0: `find --lean`
  /// searches its theorems).
  final Compilation compilation;

  ImportOutcome(
    this.source,
    this.imported,
    this.mismatches,
    this.diagnostics,
    this.compilation,
  );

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
}) {
  final source = const ImportPrinter().print(imported, comment: comment);
  final path = 'import/${imported.module.split('.').join('/')}.prooflang';
  final c = Compilation.run(
    MemorySourceProvider({path: source}),
    root: 'import',
    config: null,
    entryPaths: [path],
  );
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
  for (final d in [
    ...imported.externs,
    ...imported.definitions,
    ...imported.theorems,
  ]) {
    final again = elaborated?.hashes[ConstRef(imported.module, d.ref.name)];
    if (again != imported.hashes[d.ref]) {
      mismatches.add(d.ref.name);
    } else if (elaboratedByName[d.ref.name] case final read?
        when orderTypes.declsDiffer(d, read)) {
      // The same meaning but for the type an order relation compares at
      // (since 0.125.0), which the semantic hash leaves out.
      mismatches.add(d.ref.name);
    } else if (d case IrExtern(value: final value?)) {
      // An extern's hash leaves its unfolding out (since 0.65.0), so the
      // unfolding is compared on its own.
      final elaboratedValue = switch (elaboratedByName[d.ref.name]) {
        IrExtern(:final value) => value,
        _ => null,
      };
      if (elaboratedValue == null ||
          unfoldingHasher.hashTerm(elaboratedValue) !=
              unfoldingHasher.hashTerm(value) ||
          orderTypes.termsDiffer(value, elaboratedValue)) {
        mismatches.add(d.ref.name);
      }
    }
  }
  return ImportOutcome(source, imported, mismatches, c.diagnostics, c);
}

/// Compares an imported extern's unfolding with the one its printed form
/// elaborates to, for [importAndCheck]: both mention the same module's
/// constants, so a constant's qualified name identifies it. A projection
/// at its constructor hashes as its field (since 0.85.0), by the printed
/// module's projection externs ([projectionOf]), as the declarations'
/// hashes do on both sides.
SemanticHasher _unfoldingHasher(ProjectionLookup projectionOf) =>
    SemanticHasher(_qualifiedName, projectionOf: projectionOf);

/// A constant's identity for [_unfoldingHasher].
String _qualifiedName(ConstRef ref) => ref.qualified;

/// [check] of [imported], then, for a bulk import, again without the
/// declarations whose printed form did not mean what was imported (and
/// their dependents, reported among the problems), until a round drops
/// nothing more: what `import-lean --all` writes, and `find --lean`
/// searches. One round when not [bulk]. May throw [UnprintableIrError].
///
/// With [reconvert] (since 0.82.0), a bulk import's definitions whose
/// printed form does not mean what was imported are first imported again
/// as externs (`LeanToIr.opaqueDefinitions`, here [opaque] so far), as a
/// definition whose body does not convert is, and everything is checked
/// again: what mentions them keeps them, as before eliminators converted
/// `Function.update`'s body.
ImportOutcome checkDroppingMismatches(
  ImportedModule imported,
  ImportOutcome Function(ImportedModule) check, {
  required bool bulk,
  ImportedModule Function(Set<String> opaque)? reconvert,
  Set<String> opaque = const {},
}) {
  var current = imported;
  // An extern whose unfolding has no ProofLang spelling, or does not read
  // back, stays opaque, as before 0.65.0 (in any import: the unfolding is
  // an addition the import can do without).
  ImportedModule opaqueWhere(Iterable<String> names) {
    final transparent = {
      for (final e in current.externs)
        if (e.value != null && names.contains(e.ref.name)) e.ref.name,
    };
    return transparent.isEmpty
        ? current
        : current.withoutUnfoldings(transparent);
  }

  current = opaqueWhere(const ImportPrinter().unprintable(current).keys);
  // A bulk import first drops what has no ProofLang spelling (since
  // 0.61.0; before, one such declaration left nothing written), with why.
  if (bulk) {
    final unprintable = const ImportPrinter().unprintable(current);
    final byReason = <String, Set<String>>{};
    for (final MapEntry(key: name, value: why) in unprintable.entries) {
      (byReason[why] ??= {}).add(name);
    }
    for (final MapEntry(key: why, value: names) in byReason.entries) {
      current = current.without(names, 'it has no ProofLang spelling ($why)');
    }
  }
  var outcome = check(current);
  // Mismatched externs are first printed with their implicit arguments named
  // (since 0.144.0; before 0.148.0 only where one had an unfolding, though
  // theorems mention the others too), as theorems are below: those
  // at fault themselves, then, those now reading back, what mentions them.
  // (`Functor.const`'s proofs state squares between functors written out,
  // which their arguments do not tell.) Those it does not help are printed
  // as before. One the first pass does not help is tried again in the second
  // (since 0.147.0): it may mention a definition that itself reads back only
  // with the second's (`lim._proof_4`, on `limMap`, on `Cone.pt`).
  if (_mismatchedExterns(current, outcome.mismatches).isNotEmpty) {
    for (final select in [_mismatchRoots, _mismatchedExterns]) {
      final more = select(
        current,
        outcome.mismatches,
      ).difference(current.statedImplicits.keys.toSet());
      if (more.isEmpty) continue;
      final trial = current.statingImplicits({
        ...current.statedImplicits,
        for (final name in more) name: null,
      });
      final unprintable = const ImportPrinter().unprintable(trial).keys;
      final kept = {...trial.statedImplicits}
        ..removeWhere((name, _) => unprintable.contains(name));
      final stated = current.statingImplicits(kept);
      final again = check(stated);
      // Of this pass's names only: one an earlier pass helped stays stated.
      final helped = {
        for (final name in more)
          if (kept.containsKey(name) && !again.mismatches.contains(name)) name,
      };
      if (helped.isEmpty) continue;
      final all = {
        ...current.statedImplicits,
        for (final name in helped) name: null,
      };
      current = current.statingImplicits(all);
      outcome = all.length == kept.length ? again : check(current);
    }
  }
  // Then the proofs that still do not read back are left to Lean, `_`, in the
  // unfoldings that cite them (since 0.148.0): an unfolding claims what its
  // constant computes, which no proof in it changes.
  final proofs = current.proofExterns.intersection(outcome.mismatches.toSet());
  if (proofs.isNotEmpty) {
    current = current.leavingProofs(proofs);
    current = opaqueWhere(const ImportPrinter().unprintable(current).keys);
    outcome = check(current);
  }
  // Mismatched transparent externs then lose their unfoldings (an
  // unfolding that does not elaborate leaves the extern, and so its
  // dependents, unelaborated): checked again before anything is dropped.
  // First only those at fault themselves (since 0.144.0), for a few rounds:
  // `Functor.op` keeps its own when only one of its proofs mentioned one.
  for (var round = 0; outcome.mismatches.isNotEmpty; round++) {
    final atFault = round < _unfoldingRounds
        ? _unfoldingsAtFault(current, outcome.mismatches)
        : const <String>{};
    final reduced = opaqueWhere(atFault.isEmpty ? outcome.mismatches : atFault);
    if (identical(reduced, current)) break;
    current = reduced;
    outcome = check(current);
  }
  // Then those that read back once their implicit arguments are named
  // (since 0.140.0), before a definition loses its body or one is dropped.
  if (outcome.mismatches.isNotEmpty) {
    final stated = _statedImplicits(current, outcome, check);
    if (stated.isNotEmpty) {
      current = current.statingImplicits({
        ...current.statedImplicits,
        ...stated,
      });
      outcome = check(current);
    }
  }
  // Mismatched definitions become externs, once each (the set only
  // grows, so this ends), before anything is dropped.
  // Only those whose mismatch is their own: one mentioning another
  // mismatched definition (in its body, its parameters or its type) may
  // check once that one is an extern, so the next round decides it.
  if (bulk && reconvert != null) {
    final mismatched = {
      for (final d in current.definitions)
        if (outcome.mismatches.contains(d.ref.name)) d.ref,
    };
    bool mentionsAnotherMismatched(IrDefinition d) => {
      for (final p in d.params) ...referencedConstants(p.binder.type),
      ...referencedConstants(d.type),
      ...referencedConstants(d.value),
    }.any((r) => r != d.ref && mismatched.contains(r));
    final definitions = {
      for (final d in current.definitions)
        if (mismatched.contains(d.ref) && !mentionsAnotherMismatched(d))
          ?current.origins[d.ref],
    }.difference(opaque);
    if (definitions.isNotEmpty) {
      final more = {...opaque, ...definitions};
      return checkDroppingMismatches(
        reconvert(more),
        check,
        bulk: bulk,
        reconvert: reconvert,
        opaque: more,
      );
    }
  }
  // A round that removes nothing stops the loop (the mismatch is then
  // reported as before). Counted by declarations, not reports: an extern
  // only an unfolding needed goes unreported (since 0.100.0).
  int declarations(ImportedModule m) =>
      m.externs.length + m.definitions.length + m.theorems.length;
  while (bulk && outcome.mismatches.isNotEmpty) {
    final reduced = current.without(
      outcome.mismatches.toSet(),
      'its ProofLang form did not re-elaborate to the same meaning',
    );
    if (declarations(reduced) == declarations(current)) break;
    current = reduced;
    outcome = check(current);
  }
  return outcome;
}

/// How many rounds of [checkDroppingMismatches] take unfoldings only from the
/// externs at fault ([_unfoldingsAtFault]), each a check of the whole import;
/// after them every mismatched one loses its own at once, as before 0.144.0.
const _unfoldingRounds = 6;

/// Whether [module]'s extern [name] has an unfolding. For
/// [checkDroppingMismatches].
bool _hasUnfolding(ImportedModule module, String name) =>
    module.externs.any((e) => e.ref.name == name && e.value != null);

/// The names of [module]'s externs among [mismatches]. For
/// [checkDroppingMismatches].
Set<String> _mismatchedExterns(
  ImportedModule module,
  Iterable<String> mismatches,
) {
  final mismatched = mismatches.toSet();
  return {
    for (final e in module.externs)
      if (mismatched.contains(e.ref.name)) e.ref.name,
  };
}

/// The mismatched externs each of [module]'s [mismatches] mentions, itself
/// left out: in its parameters, type or unfolding, or as the constructor it
/// projects. For [_mismatchRoots] and [_unfoldingsAtFault].
Map<String, Set<String>> _mismatchedMentions(
  ImportedModule module,
  Iterable<String> mismatches,
) {
  final mismatched = _mismatchedExterns(module, mismatches);
  return {
    for (final e in module.externs)
      if (mismatched.contains(e.ref.name))
        e.ref.name: {
          for (final r in {
            for (final p in e.params) ...referencedConstants(p.binder.type),
            ...referencedConstants(e.type),
            if (e.value case final value?) ...referencedConstants(value),
            ?e.projection?.constructor,
          })
            if (r != e.ref && mismatched.contains(r.name)) r.name,
        },
  };
}

/// The mismatched externs of [module] whose mismatch is their own: they
/// mention no other one. For [checkDroppingMismatches].
Set<String> _mismatchRoots(
  ImportedModule module,
  Iterable<String> mismatches,
) => {
  for (final MapEntry(key: name, value: mentions) in _mismatchedMentions(
    module,
    mismatches,
  ).entries)
    if (mentions.isEmpty) name,
};

/// The mismatched externs of [module] whose unfolding is to go first: those
/// that mention no other mismatched one, else those that mention one with no
/// unfolding to lose (a proof that does not read back). Empty when neither
/// has one. For [checkDroppingMismatches].
Set<String> _unfoldingsAtFault(
  ImportedModule module,
  Iterable<String> mismatches,
) {
  final roots = _mismatchRoots(module, mismatches);
  final own = roots.where((name) => _hasUnfolding(module, name)).toSet();
  if (own.isNotEmpty) return own;
  return {
    for (final MapEntry(key: name, value: mentions) in _mismatchedMentions(
      module,
      mismatches,
    ).entries)
      if (mentions.any(roots.contains) && _hasUnfolding(module, name)) name,
  };
}

/// The [ImportedModule.statedImplicits] that make declarations of [module]
/// read back which did not in [outcome], its [check] (since 0.140.0): empty
/// when naming implicit arguments helps none. For [checkDroppingMismatches].
///
/// Two rounds over the mismatched theorems alone (and every definition, which
/// they may mention). The first names every constant's implicit arguments,
/// which tells what naming can do. The second keeps the text short: only the
/// constants whose arguments read back otherwise ([differingImplicits]), or
/// none where [outcome] could not read the declaration at all (it may only
/// mention a definition that failed); one that does not read back so keeps
/// the first round's form.
Map<String, Set<ConstRef>?> _statedImplicits(
  ImportedModule module,
  ImportOutcome outcome,
  ImportOutcome Function(ImportedModule) check,
) {
  final decls = <String, IrDecl>{
    for (final d in [...module.definitions, ...module.theorems]) d.ref.name: d,
  };
  final mismatched = outcome.mismatches.where(decls.containsKey).toSet();
  // Those of [stated] that read back so. A form with no ProofLang spelling
  // does not.
  Set<String> readBack(Map<String, Set<ConstRef>?> stated) {
    var trial = module.statingImplicits({
      ...module.statedImplicits,
      ...stated,
    }, only: mismatched);
    final unprintable = const ImportPrinter().unprintable(trial).keys.toSet();
    if (unprintable.isNotEmpty) {
      trial = trial.without(unprintable, 'it has no ProofLang spelling');
    }
    final kept = {
      for (final d in [...trial.definitions, ...trial.theorems]) d.ref.name,
    };
    return stated.keys
        .where(kept.contains)
        .toSet()
        .difference(check(trial).mismatches.toSet());
  }

  final named = readBack({for (final name in mismatched) name: null});
  if (named.isEmpty) return const {};

  final types = {
    for (final e in module.externs) e.ref: _asFunctionType(e.params, e.type),
    for (final d in module.definitions)
      d.ref: _asFunctionType(d.params, d.type),
  };
  final read = {
    for (final m in outcome.compilation.elaboration.modules)
      if (m.name == module.module)
        for (final d in m.decls) d.ref.name: d,
  };
  final fewer = {
    for (final name in named)
      name: switch (read[name]) {
        final again? => differingImplicits(
          decls[name]!,
          again,
          (ref) => types[ref],
        ),
        null => <ConstRef>{},
      },
  };
  final readBackWithFewer = readBack(fewer);
  return {
    for (final name in named)
      if (!readBackWithFewer.contains(name))
        name: null
      else if (fewer[name]!.isNotEmpty)
        name: fewer[name],
  };
}

/// A constant's type, its [params] as Πs over its [result]. For
/// [_statedImplicits].
IrTerm _asFunctionType(List<IrContextEntry> params, IrTerm result) =>
    params.reversed.fold(result, (body, p) => IrPi(p.binder, body));

/// `prooflang import-lean <Lean.Module> --decl <name>... [-o file]`.
final class ImportLeanCommand extends Command<bool> {
  final StringSink out;
  final StringSink err;

  @override
  final name = 'import-lean';

  @override
  final description =
      'Import Lean theorems and definitions as ProofLang (statements '
      'converted, proofs cite the original).';

  ImportLeanCommand(this.out, this.err) {
    argParser
      ..addMultiOption(
        'decl',
        abbr: 'd',
        help: 'A Lean theorem or definition to import (repeatable).',
      )
      ..addFlag(
        'all',
        negatable: false,
        help:
            'Import every theorem and definition the module itself declares '
            '(those that cannot be converted are reported and skipped).',
      )
      ..addOption('output', abbr: 'o', help: 'Write to this file.')
      ..addOption(
        'module',
        help:
            'The ProofLang module name (default: from --output, else '
            'Imported).',
      )
      ..addOption(
        'lean-packages',
        help: 'A .lake/packages directory holding a built Mathlib.',
      );
  }

  @override
  String get invocation =>
      'prooflang import-lean <Lean.Module> (--decl <name>... | --all) '
      '[-o file.prooflang]';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    if (rest.length != 1) usageException('Give exactly one Lean module.');
    final all = argResults!['all'] as bool;
    final declNames = argResults!['decl'] as List<String>;
    if (all == declNames.isNotEmpty) {
      usageException('Give either --decl (one or more) or --all.');
    }
    // `--all` is passed through: the exporter lists the module's own
    // declarations.
    final decls = all ? const ['--all'] : declNames;
    final output = argResults!['output'] as String?;
    final module = _moduleName(argResults!['module'] as String?, output);
    if (module == null) {
      usageException('--module must be a ProofLang module name.');
    }

    final String workspace;
    try {
      final location = hostMathlibLocator().locate(
        flag: argResults!['lean-packages'] as String?,
      );
      workspace = location.workspace;
    } on LeanSetupError catch (e) {
      err.writeln('prooflang: $e');
      return false;
    }

    ImportedModule imported;
    final LeanExport export;
    try {
      export = await runLeanExporter(
        workspace: workspace,
        module: rest.single,
        declarations: decls,
        // Definition bodies, so definitions import as definitions.
        values: true,
      );
      imported = LeanToIr(export, module: module).convert();
    } on LeanExportError catch (e) {
      err.writeln('prooflang: $e');
      return false;
    }

    ImportOutcome check(ImportedModule m) => importAndCheck(
      m,
      comment: [
        'Imported by `prooflang import-lean` from the Lean module '
            '${rest.single}:',
        for (final MapEntry(:key, :value) in m.origins.entries)
          '  ${key.name} ← $value',
        'Mathlib ${LeanToolchain.mathlibRev}. Statements are converted from '
            "Lean's elaborated terms; proofs cite the originals.",
      ],
    );

    ImportOutcome outcome;
    try {
      // A bulk import keeps what checks: the declarations whose printed form
      // does not mean what was imported (and their dependents) are dropped
      // and reported, and the rest is checked again.
      outcome = checkDroppingMismatches(
        imported,
        check,
        bulk: all,
        reconvert: (opaque) => LeanToIr(
          export,
          module: module,
          opaqueDefinitions: opaque,
        ).convert(),
      );
      imported = outcome.imported;
    } on UnprintableIrError catch (e) {
      // The converter reports what it cannot express; this is the backstop
      // for anything it let through.
      err.writeln('prooflang: cannot write the import: ${e.message}');
      return false;
    }
    // After checking, so declarations a bulk import dropped are included.
    for (final p in imported.problems) {
      err.writeln('warning: not imported: $p');
    }
    if (outcome.diagnostics.isNotEmpty) {
      err.write(const TextDiagnosticRenderer().renderAll(outcome.diagnostics));
    }
    if (outcome.mismatches.isNotEmpty) {
      err.writeln(
        'prooflang: internal error: the printed ProofLang does not mean what '
        'was imported (${outcome.mismatches.join(', ')}); nothing written',
      );
      // Show what was printed, so the mismatch can be diagnosed.
      err.writeln('The printed ProofLang was:');
      err.write(outcome.source);
      return false;
    }
    if (!outcome.ok) {
      err.writeln('prooflang: nothing could be imported');
      return false;
    }
    if (output == null) {
      out.write(outcome.source);
    } else {
      File(output).writeAsStringSync(outcome.source);
      out.writeln(
        'Imported ${imported.theorems.length} theorem(s), '
        '${imported.definitions.length} definition(s) and '
        '${imported.externs.length} extern(s) into $output '
        '(self-check: meanings match).',
      );
    }
    return true;
  }

  /// [explicit], else the output file's stem, else `Imported` — if it is a
  /// valid ProofLang module name.
  static String? _moduleName(String? explicit, String? output) {
    String name;
    if (explicit != null) {
      name = explicit;
    } else if (output != null) {
      final file = output.split(Platform.pathSeparator).last;
      name = file.endsWith('.prooflang')
          ? file.substring(0, file.length - '.prooflang'.length)
          : file;
    } else {
      name = 'Imported';
    }
    return name.split('.').every(isProofLangIdentifier) ? name : null;
  }
}
