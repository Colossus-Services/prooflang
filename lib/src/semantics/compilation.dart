// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../diagnostics/diagnostic.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';
import 'elaborator.dart';
import 'environment.dart';
import 'project.dart';

/// Front-end pipeline up to typed IR: load modules (following imports),
/// parse, elaborate. Phases 3+ continue from [elaboration].
final class Compilation {
  final ModuleGraph graph;
  final ElaborationResult elaboration;

  Compilation._(this.graph, this.elaboration);

  /// Compiles [entryPaths] (and everything they import) under [root].
  /// [config] is the parsed `prooflang.toml`, or null for loose files.
  /// [memory] and [declarationTexts] are [elaborate]'s, for [Compilation.again].
  factory Compilation.run(
    SourceProvider sources, {
    required String root,
    ProjectConfig? config,
    required List<String> entryPaths,
    ElaborationMemory? memory,
    Map<String, String> declarationTexts = const {},
  }) {
    final graph = ModuleLoader(
      sources,
      root: root,
      config: config,
    ).load(entryPaths);
    return Compilation._(
      graph,
      elaborate(graph, memory: memory, declarationTexts: declarationTexts),
    );
  }

  /// The module [name], an import, compiled again from its declarations'
  /// [texts], only where [memory] does not have the result (since 0.156.0,
  /// [elaborateAgain]). It has no [graph] and no [diagnostics]: what is
  /// written is compiled whole, by [Compilation.run], which fills the [memory]
  /// this starts from.
  factory Compilation.again(
    String name,
    Map<String, String> texts,
    ElaborationMemory memory,
  ) => Compilation._(
    ModuleGraph(
      root: '',
      config: null,
      modules: const [],
      diagnostics: const [],
    ),
    elaborateAgain(name, texts, memory),
  );

  /// Every diagnostic of every phase, grouped by file and ordered by
  /// position within a file.
  List<Diagnostic> get diagnostics {
    final all = [
      for (final m in graph.modules) ...m.parsed.diagnostics,
      ...graph.diagnostics,
      ...elaboration.diagnostics,
    ];
    final indexed = [for (var i = 0; i < all.length; i++) (i, all[i])];
    indexed.sort((a, b) {
      final f = a.$2.span.file.uri.compareTo(b.$2.span.file.uri);
      if (f != 0) return f;
      final o = a.$2.span.start.compareTo(b.$2.span.start);
      return o != 0 ? o : a.$1.compareTo(b.$1);
    });
    return [for (final (_, d) in indexed) d];
  }

  bool get hasErrors => diagnostics.any((d) => d.isError);

  Environment get environment => elaboration.environment;

  /// The elaborated module loaded from [path], if it was elaborated.
  IrModule? moduleForPath(String path) {
    for (final m in graph.modules) {
      if (m.path == path) {
        for (final ir in elaboration.modules) {
          if (ir.name == m.name) return ir;
        }
      }
    }
    return null;
  }
}

/// Dependencies of one declaration (`doc/semantic_model.md` §6).
final class DeclDependencies {
  final ConstRef ref;

  /// Constants used by the declaration's type or statement (and, for a
  /// definition or instance, its value). Proof dependencies are only known
  /// once Lean has checked the proof (Phase 3).
  final Set<ConstRef> statementDeps;

  /// ProofLang axioms reachable through [statementDeps].
  final Set<ConstRef> axiomDeps;

  DeclDependencies(this.ref, this.statementDeps, this.axiomDeps);
}

/// Direct and transitive-axiom dependencies of [decl] in [env].
DeclDependencies dependenciesOf(IrDecl decl, Environment env) {
  final direct = _directDeps(decl)..remove(decl.ref);
  final axioms = <ConstRef>{};
  final seen = <ConstRef>{};
  void walk(ConstRef ref) {
    if (!seen.add(ref)) return;
    final info = env[ref];
    if (info == null || info.decl == null) return;
    if (info.kind == ConstKind.axiom) axioms.add(ref);
    _directDeps(info.decl!).forEach(walk);
  }

  direct.forEach(walk);
  return DeclDependencies(decl.ref, direct, axioms);
}

Set<ConstRef> _directDeps(IrDecl d) {
  Set<ConstRef> ofTelescope(List<IrContextEntry> t) => {
    for (final e in t) ...referencedConstants(e.binder.type),
  };
  return switch (d) {
    IrDefinition(
      :final params,
      :final type,
      :final value,
      :final terminationBy,
    ) =>
      {
        ...ofTelescope(params),
        ...referencedConstants(type),
        ...referencedConstants(value),
        // The measure is part of the generated definition.
        if (terminationBy != null) ...referencedConstants(terminationBy),
      },
    IrTheorem(:final context, :final statement) ||
    IrAxiom(
      :final context,
      :final statement,
    ) => {...ofTelescope(context), ...referencedConstants(statement)},
    IrLaw(:final params, :final statement) => {
      ...ofTelescope(params),
      ...referencedConstants(statement),
    },
    IrExtern(:final params, :final type, :final value, :final projection) => {
      ...ofTelescope(params),
      ...referencedConstants(type),
      // Its unfolding is checked in the generated Lean too.
      if (value != null) ...referencedConstants(value),
      // So is its projection (since 0.85.0), at its constructor.
      ?projection?.constructor,
    },
    IrStructure(:final params, :final parents, :final fields) => {
      ...ofTelescope(params),
      for (final p in parents) ...referencedConstants(p),
      for (final f in fields) ...referencedConstants(f.type),
    },
    IrCoercion(:final function, :final source, :final target) => {
      function,
      ...referencedConstants(source),
      ...referencedConstants(target),
    },
    // The index type and the constructors' result types (indexed
    // families) can mention constants nothing else does.
    IrInductive(:final params, :final constructors, :final type) => {
      ...ofTelescope(params),
      ...referencedConstants(type),
      for (final c in constructors) ...{
        ...ofTelescope(c.fields),
        if (c.result case final r?) ...referencedConstants(r),
      },
    },
    IrInstance(:final target, :final fieldValues) => {
      ...referencedConstants(target),
      for (final (_, v) in fieldValues) ...referencedConstants(v),
    },
  };
}
