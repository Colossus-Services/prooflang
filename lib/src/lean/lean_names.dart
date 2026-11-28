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
  static const _reserved = {
    'abbrev',
    'at',
    'attribute',
    'axiom',
    'by',
    'calc',
    'class',
    'decreasing_by',
    'def',
    'deriving',
    'do',
    'else',
    'end',
    'example',
    'exists',
    'fun',
    'forall',
    'from',
    'have',
    'if',
    'import',
    'in',
    'inductive',
    'instance',
    'let',
    'local',
    'macro',
    'match',
    'mutual',
    'namespace',
    'noncomputable',
    'notation',
    'obtain',
    'open',
    'opaque',
    'partial',
    'private',
    'protected',
    'prefix',
    'Prop',
    'section',
    'set_option',
    'show',
    'Sort',
    'structure',
    'suffices',
    'syntax',
    'termination_by',
    'then',
    'theorem',
    'Type',
    'universe',
    'unsafe',
    'variable',
    'where',
    'with',
    'λ',
    'this',
  };

  /// One name component, escaped if needed.
  static String component(String name) =>
      _reserved.contains(name) ? '«$name»' : name;

  /// A dotted name, escaping each component.
  static String dotted(String name) => name.split('.').map(component).join('.');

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

  /// Lean name of the theorem generated for an instance law obligation.
  static String instanceLaw(ConstRef instance, String law) =>
      '${declaration(instance)}.${component(law)}';
}
