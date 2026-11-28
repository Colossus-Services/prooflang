// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_json.dart';
import '../ir/ir_printer.dart';
import '../ir/ir_term.dart';
import '../semantics/compilation.dart';
import '../semantics/environment.dart';

/// JSON for `inspect --format dependencies` (`doc/semantic_model.md` §6).
Map<String, Object?> dependenciesJson(IrModule module, Environment env) => {
  'version': IrJson.formatVersion,
  'module': module.name,
  'declarations': [
    for (final d in module.decls)
      () {
        final deps = dependenciesOf(d, env);
        List<String> sorted(Set<ConstRef> refs) =>
            refs.map((r) => r.qualified).toList()..sort();
        return {
          'name': d.ref.name,
          'kind': _kindName(d),
          'hash': module.hashes[d.ref],
          'statementDeps': sorted(deps.statementDeps),
          'axiomDeps': sorted(deps.axiomDeps),
        };
      }(),
  ],
};

/// JSON for `inspect --format obligations` (`doc/proof_engine.md` §6): what
/// an external agent needs to propose a proof, without reading Lean.
Map<String, Object?> obligationsJson(IrModule module, Environment env) {
  final printer = IrPrinter(implicitArity: env.implicitArity);
  return {
    'version': IrJson.formatVersion,
    'module': module.name,
    'obligations': [
      for (final o in module.obligations)
        () {
          final (_, names) = printer.context(o.context);
          return {
            'id': o.id,
            'origin': switch (o.origin) {
              TheoremOrigin(:final theorem) => {
                'kind': 'theorem',
                'name': theorem.name,
              },
              InstanceLawOrigin(:final instance, :final law) => {
                'kind': 'instanceLaw',
                'instance': instance.name,
                'law': law,
              },
            },
            if (o.span != null) 'span': o.span!.toJson(),
            'context': [
              for (var i = 0; i < o.context.length; i++)
                {
                  'name': o.context[i].binder.name,
                  'kind': o.context[i].kind.name,
                  'type': printer.term(
                    o.context[i].binder.type,
                    names.sublist(0, i),
                  ),
                },
            ],
            'goal': {
              'pretty': printer.term(o.goal, names),
              'ir': IrJson.term(o.goal),
            },
            'status': o.status.name,
            'proof': IrJson.proof(o.proof),
          };
        }(),
    ],
  };
}

String _kindName(IrDecl d) => switch (d) {
  IrDefinition() => 'definition',
  IrTheorem() => 'theorem',
  IrAxiom() => 'axiom',
  IrLaw() => 'law',
  IrExtern() => 'extern',
  IrStructure(isClass: true) => 'class',
  IrStructure() => 'structure',
  IrInductive() => 'inductive',
  IrCoercion() => 'coercion',
  IrInstance() => 'instance',
};
