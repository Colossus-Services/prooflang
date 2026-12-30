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
  final abstractedProofs = {
    for (final e in imported.externs)
      if (e.leanName.contains('._proof_')) e.ref.name: e,
  };
  // Whether the theorem [d] and what it was read back as differ only in which
  // proof Lean set apart stands for a proposition (since 0.154.0). A theorem
  // only: an extern taken so settles in a form that what mentions it may not
  // read back in, where naming its implicit arguments gives it the same proofs
  // (`Multiequalizer` lost 36 theorems so).
  bool sameButForProofs(IrDecl d, IrDecl? read) {
    if (abstractedProofs.isEmpty || d is! IrTheorem || read is! IrTheorem) {
      return false;
    }
    final stated = _withoutProofs(d, abstractedProofs);
    final readBack = _withoutProofs(read, abstractedProofs);
    return unfoldingHasher.hashDecl(stated) ==
            unfoldingHasher.hashDecl(readBack) &&
        !orderTypes.declsDiffer(stated, readBack);
  }

  for (final d in [
    ...imported.externs,
    ...imported.definitions,
    ...imported.theorems,
  ]) {
    final read = elaboratedByName[d.ref.name];
    final again = elaborated?.hashes[ConstRef(imported.module, d.ref.name)];
    if (again == imported.hashes[d.ref]) {
      // The same meaning but for the type an order relation compares at
      // (since 0.125.0), which the semantic hash leaves out.
      if (read != null && orderTypes.declsDiffer(d, read)) {
        mismatches.add(d.ref.name);
        continue;
      }
    } else if (!sameButForProofs(d, read)) {
      mismatches.add(d.ref.name);
      continue;
    }
    if (d case IrExtern(value: final value?)) {
      // An extern's hash leaves its unfolding out (since 0.65.0), so the
      // unfolding is compared on its own.
      final elaboratedValue = read is IrExtern ? read.value : null;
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

/// [term] with each proof among [proofs], the names of those Lean set apart
/// (`f._proof_1`), left out with its arguments (`_`): a hidden argument may be
/// read back as another proof of the same proposition, and any two are equal in
/// Lean. The proposition is told by the rest of the term. One read back with an
/// argument still to fill, but for the instances search finds, stays: Lean could
/// not fill it either (`ComposableArrows.Precomp.map_succ_succ`). For
/// [_withoutProofs].
IrTerm _termWithoutProofs(IrTerm term, Map<String, IrExtern> proofs) =>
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

/// The theorem [t] as [_termWithoutProofs] leaves its statement, to compare it
/// with what it was read back as. For [importAndCheck].
IrTheorem _withoutProofs(IrTheorem t, Map<String, IrExtern> proofs) =>
    IrTheorem(
      t.ref,
      context: [
        for (final e in t.context)
          IrContextEntry(
            e.binder.withType(_termWithoutProofs(e.binder.type, proofs)),
            e.kind,
          ),
      ],
      statement: _termWithoutProofs(t.statement, proofs),
    );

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
///
/// What was settled so far of the externs and definitions that depend on none
/// of those is not settled again (since 0.155.0): [faulty] has the Lean names of
/// the externs whose unfolding does not read back for a reason of its own, and
/// [named] those of the declarations that read back only with their implicit
/// arguments named. `AlgebraicGeometry.Modules.Sheaf` starts over three times.
ImportOutcome checkDroppingMismatches(
  ImportedModule imported,
  ImportOutcome Function(ImportedModule) check, {
  required bool bulk,
  ImportedModule Function(Set<String> opaque)? reconvert,
  Set<String> opaque = const {},
  Set<String> faulty = const {},
  Set<String> named = const {},
}) {
  var current = imported;
  // An extern whose unfolding has no ProofLang spelling, or does not read
  // back, stays opaque, as before 0.65.0 (in any import: the unfolding is
  // an addition the import can do without). Of [module], [current] by default.
  ImportedModule opaqueWhere(Iterable<String> names, [ImportedModule? module]) {
    final of = module ?? current;
    final transparent = {
      for (final e in of.externs)
        if (e.value != null && names.contains(e.ref.name)) e.ref.name,
    };
    return transparent.isEmpty ? of : of.withoutUnfoldings(transparent);
  }

  current = opaqueWhere(const ImportPrinter().unprintable(current).keys);
  // The Lean names of the externs that lost their unfolding for a reason of
  // their own: [faulty], and those found below.
  final foundFaulty = {...faulty};
  if (faulty.isNotEmpty || named.isNotEmpty) {
    current = opaqueWhere([
      for (final e in current.externs)
        if (faulty.contains(e.leanName)) e.ref.name,
    ]);
    final again = current.statingImplicits({
      for (final e in current.externs)
        if (named.contains(e.leanName)) e.ref.name: null,
      for (final d in current.definitions)
        if (named.contains(current.origins[d.ref])) d.ref.name: null,
    });
    // One may have lost its spelling so, by what another names.
    final unprintable = const ImportPrinter().unprintable(again).keys.toSet();
    current = current.statingImplicits(
      {...again.statedImplicits}
        ..removeWhere((name, _) => unprintable.contains(name)),
    );
  }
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
  // The whole import again with the mismatched definitions of [current] as
  // externs, once each (the set only grows, so this ends), or null when there
  // is none to change.
  // Only those whose mismatch is their own: one mentioning another
  // mismatched definition (in its body, its parameters or its type) may
  // check once that one is an extern, so the next round decides it.
  ImportOutcome? importedWithExterns() {
    if (!bulk || reconvert == null) return null;
    final mismatched = {
      for (final d in current.definitions)
        if (outcome.mismatches.contains(d.ref.name)) d.ref,
    };
    final definitions = {
      for (final d in current.definitions)
        if (mismatched.contains(d.ref) &&
            !_constantsOf(d).any((r) => r != d.ref && mismatched.contains(r)))
          ?current.origins[d.ref],
    }.difference(opaque);
    if (definitions.isEmpty) return null;
    final more = {...opaque, ...definitions};
    final changed = _dependents(imported, definitions);
    return checkDroppingMismatches(
      reconvert(more),
      check,
      bulk: bulk,
      reconvert: reconvert,
      opaque: more,
      faulty: foundFaulty.difference(changed),
      named: {
        for (final e in current.externs)
          if (_isNamedWhole(current, e.ref.name)) e.leanName,
        for (final d in current.definitions)
          if (_isNamedWhole(current, d.ref.name)) ?current.origins[d.ref],
      }.difference(changed),
    );
  }

  // Mismatched externs are first printed with their implicit arguments named
  // (since 0.144.0; before 0.148.0 only where one had an unfolding, though
  // theorems mention the others too), as theorems are below: those
  // at fault themselves, then, those now reading back, what mentions them.
  // (`Functor.const`'s proofs state squares between functors written out,
  // which their arguments do not tell.) Those it does not help are printed
  // as before. One the first pass does not help is tried again in the second
  // (since 0.147.0): it may mention a definition that itself reads back only
  // with the second's (`lim._proof_4`, on `limMap`, on `Cone.pt`).
  //
  // Which externs keep an unfolding is settled without the theorems (since
  // 0.149.0, [ImportedModule.withoutTheorems]), a check for each round, then
  // everything is checked again.
  ImportOutcome checkExterns(ImportedModule m) => check(m.withoutTheorems());
  final settlesExterns = _mismatchedExterns(
    current,
    outcome.mismatches,
  ).isNotEmpty;
  // Names the implicit arguments of those of [names] not named yet, and keeps
  // them so where that makes them read back. Whether it did for any.
  bool namesImplicitsOf(Set<String> names) {
    final more = names.difference(current.statedImplicits.keys.toSet());
    if (more.isEmpty) return false;
    final trial = current.statingImplicits({
      ...current.statedImplicits,
      for (final name in more) name: null,
    });
    final unprintable = const ImportPrinter().unprintable(trial).keys;
    final kept = {...trial.statedImplicits}
      ..removeWhere((name, _) => unprintable.contains(name));
    final stated = current.statingImplicits(kept);
    final again = checkExterns(stated);
    // Of these names only: one named before stays so.
    final helped = {
      for (final name in more)
        if (kept.containsKey(name) && !again.mismatches.contains(name)) name,
    };
    if (helped.isEmpty) {
      // One that fails so for a reason of its own takes those that mention it
      // with it (since 0.155.0): these are tried without it
      // (`SheafedSpace.forget`, beside `TopCat.Presheaf.pushforward`).
      final own = _mismatchRoots(stated, again.mismatches).intersection(more);
      return own.isNotEmpty && namesImplicitsOf(more.difference(own));
    }
    final all = {
      ...current.statedImplicits,
      for (final name in helped) name: null,
    };
    current = current.statingImplicits(all);
    outcome = all.length == kept.length ? again : checkExterns(current);
    return true;
  }

  void namesImplicitsOfMismatched() {
    for (final select in [_mismatchRoots, _mismatchedExterns]) {
      namesImplicitsOf(select(current, outcome.mismatches));
    }
  }

  if (settlesExterns) {
    namesImplicitsOfMismatched();
    // A structure's constructor that does not read back for a reason of its
    // own is dropped here (since 0.152.0), before what mentions its
    // projections pays for it: those mismatch only for the clause that names
    // it, and once it is gone may read back, or what mentions them once its
    // implicit arguments are named (`PresheafOfModules.map`, on `obj`).
    while (bulk) {
      final constructors = _projectedConstructors(
        current,
        outcome.mismatches,
      ).intersection(_mismatchRoots(current, outcome.mismatches));
      if (constructors.isEmpty) break;
      current = current.without(constructors, _notReadBack);
      outcome = checkExterns(current);
      namesImplicitsOfMismatched();
    }
  }
  // Then the proofs that still do not read back are left to Lean, `_`, in the
  // unfoldings that cite them (since 0.148.0): an unfolding claims what its
  // constant computes, which no proof in it changes.
  final proofs = current.proofExterns.intersection(outcome.mismatches.toSet());
  if (proofs.isNotEmpty) {
    current = current.leavingProofs(proofs);
    current = opaqueWhere(const ImportPrinter().unprintable(current).keys);
    outcome = checkExterns(current);
  }
  // Mismatched transparent externs then lose their unfoldings (an
  // unfolding that does not elaborate leaves the extern, and so its
  // dependents, unelaborated): checked again before anything is dropped.
  // First only those at fault themselves (since 0.144.0): `Functor.op` keeps
  // its own when only one of its proofs mentioned one. Until none is (since
  // 0.149.0; before, for six rounds): the rest then lost theirs for what they
  // mention, which may read back by then.
  // A definition at fault is settled here too (since 0.149.0), as below, before
  // an extern pays for mentioning it: `Over.post`'s unfolding reads back once
  // `Over.left` names its implicit arguments.
  // An unfolding at fault is first tried, once each (since 0.149.0), with its
  // implicit arguments named, which the passes above did while what it mentions
  // still failed, then with its proofs left to Lean: one that reads back may
  // be stated otherwise than its place expects (`Functor.mapMon`'s, a `∀`
  // where a Π is).
  final triedNaming = <String>{};
  final triedWithoutProofs = <String>{};
  for (var round = 0; outcome.mismatches.isNotEmpty; round++) {
    final atFault = round < _unfoldingRounds
        ? _unfoldingsAtFault(current, outcome.mismatches)
        : const <String>{};
    // Once no unfolding is at fault, the same for the externs that mention
    // nothing mismatched: what they mention reads back by now
    // (`Subcomplex.unionProd.ι₁`, after `Subcomplex.toSSet`).
    // With an unfolding at fault for an extern it mentions, that extern first
    // (since 0.155.0): once the definition it is stated with reads back, so may
    // it, and `LeftHomologyData.canonical` unfolds then, which mentions
    // `ShortComplex.toCycles_comp_homologyπ`, on `homologyπ`. Not both at once:
    // each is tried once, and the unfolding fails while what it mentions does.
    final blamed = _rootsMentionedBy(
      atFault,
      current,
      outcome.mismatches,
    ).difference(triedNaming);
    final toName = blamed.isNotEmpty
        ? blamed
        : (atFault.isNotEmpty || round >= _unfoldingRounds
                  ? atFault
                  : _mismatchRoots(current, outcome.mismatches))
              .difference(triedNaming);
    if (toName.isNotEmpty) {
      triedNaming.addAll(toName);
      if (namesImplicitsOf(toName)) continue;
    }
    final proofs = current.proofExterns;
    final citing = {
      for (final e in current.externs)
        if (e.value case final value?
            when atFault.contains(e.ref.name) &&
                referencedConstants(value).any((r) => proofs.contains(r.name)))
          e.ref.name,
    }.difference(triedWithoutProofs);
    if (citing.isNotEmpty) {
      triedWithoutProofs.addAll(citing);
      final before = current;
      // [before] with the proofs left out of the unfoldings of [citing], of
      // those of [byLaws] only as laws.
      ImportedModule leaving({Set<String> byLaws = const {}}) {
        final left = before
            .leavingProofs(proofs, within: citing.difference(byLaws))
            .leavingProofs(proofs, within: byLaws, lawsOnly: true);
        return opaqueWhere(const ImportPrinter().unprintable(left).keys, left);
      }

      current = leaving();
      outcome = checkExterns(current);
      // One that does not read back so may with only its laws left out (since
      // 0.150.0, `Sieve.functor`). Kept for those alone.
      final failed = citing.intersection(outcome.mismatches.toSet());
      if (failed.isNotEmpty) {
        final mismatches = checkExterns(leaving(byLaws: failed)).mismatches;
        final helped = failed.difference(mismatches.toSet());
        if (helped.isNotEmpty) {
          current = leaving(byLaws: helped);
          outcome = checkExterns(current);
        }
      }
      continue;
    }
    if (atFault.isEmpty &&
        round < _unfoldingRounds &&
        _definitionsAtFault(current, outcome.mismatches).isNotEmpty) {
      final stated = _statedImplicits(
        current.withoutTheorems(),
        outcome,
        checkExterns,
      );
      if (stated.isNotEmpty) {
        current = current.statingImplicits({
          ...current.statedImplicits,
          ...stated,
        });
        // What mentions these was tried while they did not read back, and may
        // now (since 0.150.0): `StructuredArrow.homMk`'s unfolding, on the
        // definition `StructuredArrow.right`.
        triedNaming.removeAll(_externsMentioning(current, {...stated.keys}));
        outcome = checkExterns(current);
        continue;
      }
      final opaqueInstead = importedWithExterns();
      if (opaqueInstead != null) return opaqueInstead;
    }
    // A structure's constructor that does not read back is dropped here too
    // (since 0.154.0), as before these rounds: what its fault was may only show
    // once another unfolding is gone. Before every other extern that mismatches
    // loses its unfolding, one whose fault is not its own as well: they mismatch
    // for the projections that name it (`LocallyRingedSpace.mk`, on which every
    // statement about schemes hung).
    if (bulk) {
      final constructors = _projectedConstructors(current, outcome.mismatches);
      final own = constructors.intersection(
        _mismatchRoots(current, outcome.mismatches),
      );
      final dropped = own.isNotEmpty || atFault.isNotEmpty ? own : constructors;
      if (dropped.isNotEmpty) {
        current = current.without(dropped, _notReadBack);
        outcome = checkExterns(current);
        continue;
      }
    }
    foundFaulty.addAll([
      for (final e in current.externs)
        if (atFault.contains(e.ref.name)) e.leanName,
    ]);
    final reduced = opaqueWhere(atFault.isEmpty ? outcome.mismatches : atFault);
    if (identical(reduced, current)) {
      // Nothing is left to settle but externs that do not read back. One may
      // have been tried with its implicit arguments named while what it
      // mentions was unsettled (since 0.154.0: `Scheme.Hom.app`, before
      // `Opens.map` lost its unfolding): once more, for as long as that helps
      // some, whose dependents may follow.
      if (namesImplicitsOf(_mismatchRoots(current, outcome.mismatches))) {
        continue;
      }
      break;
    }
    current = reduced;
    outcome = checkExterns(current);
  }
  // The theorems too, unless the last check had them: by what it checked, not
  // by [settlesExterns], since the rounds above also settle definitions where
  // no extern mismatched (`SetTheory.Cardinal.Order`).
  if (!identical(outcome.imported, current)) outcome = check(current);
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
  // Mismatched definitions become externs before anything is dropped.
  if (importedWithExterns() case final again?) return again;
  // A round that removes nothing stops the loop (the mismatch is then
  // reported as before). Counted by declarations, not reports: an extern
  // only an unfolding needed goes unreported (since 0.100.0).
  int declarations(ImportedModule m) =>
      m.externs.length + m.definitions.length + m.theorems.length;
  while (bulk && outcome.mismatches.isNotEmpty) {
    // A structure's constructor alone first (since 0.152.0), as above, where
    // it mismatches only for what it mentions.
    final constructors = _projectedConstructors(current, outcome.mismatches);
    final reduced = current.without(
      constructors.isNotEmpty ? constructors : outcome.mismatches.toSet(),
      _notReadBack,
    );
    if (declarations(reduced) == declarations(current)) break;
    current = reduced;
    outcome = check(current);
  }
  return outcome;
}

/// How many rounds of [checkDroppingMismatches] take unfoldings only from the
/// externs at fault ([_unfoldingsAtFault]), each a check of the import without
/// its theorems; after them every mismatched one loses its own at once, as
/// before 0.144.0. A bound on the time only (since 0.149.0; before, six): each
/// round takes at least one unfolding, and chains are shorter than this.
const _unfoldingRounds = 40;

/// The mismatched externs that mention nothing else mismatched, a definition
/// included, and that one of [names] mentions: what those are blamed for. For
/// [checkDroppingMismatches].
Set<String> _rootsMentionedBy(
  Set<String> names,
  ImportedModule module,
  Iterable<String> mismatches,
) {
  final mentioned = _mismatchedMentions(module, mismatches, definitions: true);
  final externs = _mismatchedExterns(module, mismatches);
  return {
    for (final name in names)
      for (final mention in mentioned[name] ?? const <String>{})
        if (externs.contains(mention) && (mentioned[mention]?.isEmpty ?? false))
          mention,
  };
}

/// The Lean names of [definitions] and of [module]'s externs and definitions
/// that mention one of them, directly or through another: what may read back
/// otherwise once those are externs. For [checkDroppingMismatches], when it
/// starts over.
Set<String> _dependents(ImportedModule module, Set<String> definitions) {
  final mentions = {
    for (final e in module.externs)
      e.leanName: {
        for (final p in e.params) ...referencedConstants(p.binder.type),
        ...referencedConstants(e.type),
        if (e.value case final value?) ...referencedConstants(value),
      },
    for (final d in module.definitions) ?module.origins[d.ref]: _constantsOf(d),
  };
  final refs = {
    for (final e in module.externs) e.leanName: e.ref,
    for (final d in module.definitions) ?module.origins[d.ref]: d.ref,
  };
  final found = {...definitions};
  final foundRefs = {for (final name in definitions) ?refs[name]};
  var changed = true;
  while (changed) {
    changed = false;
    for (final MapEntry(key: name, value: constants) in mentions.entries) {
      if (found.contains(name) || !constants.any(foundRefs.contains)) continue;
      found.add(name);
      foundRefs.add(refs[name]!);
      changed = true;
    }
  }
  return found;
}

/// Whether [module]'s declaration [name] is printed with the implicit arguments
/// of every constant named. For [checkDroppingMismatches], when it starts over:
/// where only some constants' are, those are named by reference, which another
/// conversion may give otherwise, so it finds them again.
bool _isNamedWhole(ImportedModule module, String name) =>
    module.statedImplicits.containsKey(name) &&
    module.statedImplicits[name] == null;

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

/// Why a bulk import drops a declaration whose printed form means something
/// else, as it reports it. For [checkDroppingMismatches].
const _notReadBack =
    'its ProofLang form did not re-elaborate to the same meaning';

/// The names of the constructors among [mismatches] of which a mismatched
/// extern of [module] projects a field. For [checkDroppingMismatches].
Set<String> _projectedConstructors(
  ImportedModule module,
  Iterable<String> mismatches,
) {
  final mismatched = _mismatchedExterns(module, mismatches);
  return {
    for (final e in module.externs)
      if (e.projection?.constructor.name case final constructor?
          when mismatched.contains(e.ref.name) &&
              mismatched.contains(constructor))
        constructor,
  };
}

/// The names of [module]'s externs that mention one of the declarations
/// [names]: in their parameters, type or unfolding. For
/// [checkDroppingMismatches].
Set<String> _externsMentioning(ImportedModule module, Set<String> names) => {
  for (final e in module.externs)
    if ([
      for (final p in e.params) p.binder.type,
      e.type,
      ?e.value,
    ].any((t) => referencedConstants(t).any((r) => names.contains(r.name))))
      e.ref.name,
};

/// The mismatched externs each of [module]'s [mismatches] mentions, itself
/// left out: in its parameters, type or unfolding, or as the constructor it
/// projects. With [definitions] (since 0.149.0), the mismatched definitions
/// count as the externs do, on both sides. For [_mismatchRoots],
/// [_unfoldingsAtFault] and [_definitionsAtFault].
Map<String, Set<String>> _mismatchedMentions(
  ImportedModule module,
  Iterable<String> mismatches, {
  bool definitions = false,
}) {
  final reported = mismatches.toSet();
  final mismatched = {
    ..._mismatchedExterns(module, mismatches),
    if (definitions)
      for (final d in module.definitions)
        if (reported.contains(d.ref.name)) d.ref.name,
  };
  return {
    if (definitions)
      for (final d in module.definitions)
        if (mismatched.contains(d.ref.name))
          d.ref.name: {
            for (final r in _constantsOf(d))
              if (r != d.ref && mismatched.contains(r.name)) r.name,
          },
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
/// that mention nothing else mismatched (since 0.149.0 no definition either),
/// else those that mention an extern with no unfolding to lose (a proof that
/// does not read back). Empty when neither has one. For
/// [checkDroppingMismatches].
Set<String> _unfoldingsAtFault(
  ImportedModule module,
  Iterable<String> mismatches,
) {
  final mentioned = _mismatchedMentions(module, mismatches, definitions: true);
  final roots = {
    for (final MapEntry(key: name, value: mentions) in mentioned.entries)
      if (mentions.isEmpty) name,
  };
  final own = roots.where((name) => _hasUnfolding(module, name)).toSet();
  if (own.isNotEmpty) return own;
  final externs = roots.intersection(_mismatchedExterns(module, mismatches));
  return {
    for (final MapEntry(key: name, value: mentions) in mentioned.entries)
      if (mentions.any(externs.contains) && _hasUnfolding(module, name)) name,
  };
}

/// The mismatched definitions of [module] that mention nothing else
/// mismatched (since 0.149.0). For [checkDroppingMismatches], which settles
/// them before any extern that mentions one.
Set<String> _definitionsAtFault(
  ImportedModule module,
  Iterable<String> mismatches,
) {
  final mentioned = _mismatchedMentions(module, mismatches, definitions: true);
  return {
    for (final d in module.definitions)
      if (mentioned[d.ref.name]?.isEmpty ?? false) d.ref.name,
  };
}

/// The constants [d] mentions, in its parameters, type and body. For
/// [checkDroppingMismatches] and [_mismatchedMentions].
Set<ConstRef> _constantsOf(IrDefinition d) => {
  for (final p in d.params) ...referencedConstants(p.binder.type),
  ...referencedConstants(d.type),
  ...referencedConstants(d.value),
};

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
        launcher: leanLauncherFor(this),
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
