// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_term.dart';
import 'toolchain.dart';

/// Mapping of ProofLang names to Lean names.
///
/// ProofLang identifiers are already valid Lean identifiers in almost every
/// case (both accept Unicode letters, digits, subscripts and primes). The
/// exceptions are words Lean reserves — a ProofLang theorem may well be
/// called `at` or `calc` — which are escaped with Lean's `«…»` quotes.
abstract final class LeanNames {
  /// Lean 4 keywords and command words that cannot be bare identifiers.
  ///
  /// Since 0.134.0 these include the words that are tokens of Lean 4.36.0
  /// with Mathlib v4.36.0 imported (read from its token table), but those of
  /// Lean's own development (`builtin_simproc`, `register_option`): Mathlib
  /// names a theorem `List.IsChain.infix`, whose reprint `theorem infix`
  /// Lean could not parse. Escaping a word that some file's imports leave
  /// free is harmless: `«infix»` is the same name.
  static const _reserved = {
    'abbrev',
    'alias',
    'at',
    'attribute',
    'axiom',
    'bif',
    'binder_predicate',
    'break',
    'by',
    'by_elab',
    'calc',
    'catch',
    'class',
    'coinductive',
    'coinductive_fixpoint',
    'continue',
    'decreasing_by',
    'def',
    'deprecate',
    'deriving',
    'distTriang',
    'do',
    'dsimproc',
    'elab',
    'elab_rules',
    'else',
    'end',
    'example',
    'exists',
    'export',
    'extends',
    'finally',
    'for',
    'forall',
    'from',
    'fun',
    'generalizing',
    'GL',
    'have',
    'haveI',
    'hiding',
    'idbg',
    'if',
    'import',
    'in',
    'include',
    'include_str',
    'inductive',
    'inductive_fixpoint',
    'inferInstanceAs',
    'infix',
    'infixl',
    'infixr',
    'initialize',
    'instance',
    'irreducible_def',
    'kerodon',
    'leading_parser',
    'lemma',
    'let',
    'letI',
    'let_expr',
    'let_fun',
    'library_note',
    'local',
    'macro',
    'macro_rules',
    'match',
    'match_expr',
    'matches',
    'max_prec',
    'meta',
    'mod_cast',
    'mut',
    'mutual',
    'namespace',
    'nat_lit',
    'no_index',
    'nofun',
    'nomatch',
    'noncomputable',
    'nonrec',
    'notation',
    'notation3',
    'obtain',
    'omit',
    'opaque',
    'open',
    'over',
    'partial',
    'partial_fixpoint',
    'PiType',
    'postfix',
    'prefix',
    'private',
    'Prop',
    'protected',
    'public',
    'recall',
    'renaming',
    'repeat',
    'return',
    'run_cmd',
    'run_elab',
    'run_meta',
    'says',
    'scoped',
    'seal',
    'section',
    'set_option',
    'show',
    'show_term',
    'simproc',
    'sorry',
    'Sort',
    'stacks',
    'StateRefT',
    'structure',
    'sudo',
    'suffices',
    'syntax',
    'termination_by',
    'then',
    'theorem',
    'this',
    'throwError',
    'to',
    'trailing_parser',
    'try',
    'Type',
    'unif_hint',
    'universe',
    'unless',
    'unsafe',
    'unseal',
    'until',
    'using',
    'variable',
    'variables',
    'whatsnew',
    'where',
    'while',
    'with',
    'without_expected_type',
    'λ',
  };

  /// One name component, escaped if needed.
  static String component(String name) =>
      _reserved.contains(name) ? '«$name»' : name;

  /// A dotted name, escaping each component.
  static String dotted(String name) => name.split('.').map(component).join('.');

  /// [name] as this class writes it, given as Lean prints it in a message:
  /// Lean quotes only a part that could not be an identifier at all, not a
  /// reserved word (`Imported.infix`, declared as `Imported.«infix»`).
  static String fromLeanMessage(String name) =>
      dotted(name.replaceAll(RegExp('[«»]'), ''));

  /// The Lean namespace holding ProofLang module [module]'s declarations.
  static String namespaceOf(String module) => dotted(module);

  /// The Lean module (file) generated for ProofLang module [module].
  static String leanModuleOf(String module) =>
      '${LeanToolchain.libraryName}.$module';

  /// The support module holding the `prooflang_search` tactic
  /// (`lib/src/lean/ProofLangSearch.lean`), written into the generated
  /// project when a module uses `strategy search`. The ProofLang module
  /// name `ProofLangSearch` is therefore reserved.
  static String get searchModule => leanModuleOf('ProofLangSearch');

  /// [searchModule]'s file, relative to the project root.
  static String get searchModuleFile =>
      '${LeanToolchain.libraryName}/ProofLangSearch.lean';

  /// Path of that module's file, relative to the Lean project root.
  static String leanFileOf(String module) =>
      '${LeanToolchain.libraryName}/${module.split('.').join('/')}.lean';

  /// Fully qualified Lean name of a user declaration.
  ///
  /// Only class fields (`Monoid.op`, Lean's projection) have a dotted
  /// name; each part is escaped on its own.
  static String declaration(ConstRef ref) =>
      '${namespaceOf(ref.module)}.${dotted(ref.name)}';

  /// [declaration]'s name in Lean's environment, so in a certificate: with
  /// no quotes, which only Lean source needs (`N.at`, written `N.«at»`).
  static String inEnvironment(ConstRef ref) => '${ref.module}.${ref.name}';

  /// Lean name of the theorem generated for an instance law obligation.
  static String instanceLaw(ConstRef instance, String law) =>
      '${declaration(instance)}.${component(law)}';
}
