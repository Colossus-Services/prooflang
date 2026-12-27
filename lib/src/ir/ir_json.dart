// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'ir_decl.dart';
import 'ir_term.dart';

/// JSON form of the IR (`.pl-ir.json`, `doc/ir_spec.md` §7), printed by
/// `prooflang inspect --format ir` and meant for tools and AI agents.
///
/// Unlike the hashing encoding, it keeps display names (so it is readable
/// and decodes back to terms that print the same). Spans are not included:
/// provenance is exposed separately by the obligations and diagnostics
/// formats. Enums are written by name. [formatVersion] changes on any
/// incompatible change; readers reject newer major versions.
abstract final class IrJson {
  /// 2 since 0.28.0: an `obtain` step's `hypothesis` (a name) became
  /// `hypotheses` (its parts' names).
  static const formatVersion = 2;

  // ---------------------------------------------------------------------
  // Encoding
  // ---------------------------------------------------------------------

  static Object level(IrLevel l) => switch (l) {
    LevelNat(:final value) => value,
    LevelSucc(:final of) => {'succ': level(of)},
    LevelMax(:final a, :final b) => {
      'max': [level(a), level(b)],
    },
    LevelParam(:final name) => {'param': name},
  };

  static Map<String, Object?> ref(ConstRef r) => {
    'module': r.module,
    'name': r.name,
  };

  static Map<String, Object?> binder(IrBinder b) => {
    'name': b.name,
    'type': term(b.type),
    if (b.info != BinderInfo.explicit) 'info': b.info.name,
  };

  static Map<String, Object?> term(IrTerm t) => switch (t) {
    IrSort(:final level) => {'k': 'sort', 'level': IrJson.level(level)},
    IrBVar(:final index, :final name) => {
      'k': 'bvar',
      'index': index,
      'name': name,
    },
    IrFVar(:final id, :final name) => {'k': 'fvar', 'id': id, 'name': name},
    IrMVar(:final id) => {'k': 'mvar', 'id': id},
    IrHole() => {'k': 'hole'},
    IrConst(ref: final r, :final levels) => {
      'k': 'const',
      'ref': ref(r),
      // Only where stated (since 0.142.0), so other terms' JSON is unchanged.
      if (levels.isNotEmpty) 'levels': [for (final l in levels) level(l)],
    },
    IrApp(:final fn, :final arg) => {
      'k': 'app',
      'fn': term(fn),
      'arg': term(arg),
    },
    IrLam(binder: final b, :final body) => {
      'k': 'lam',
      'binder': binder(b),
      'body': term(body),
    },
    IrPi(binder: final b, :final body) => {
      'k': 'pi',
      'binder': binder(b),
      'body': term(body),
    },
    IrSigma(binder: final b, :final body) => {
      'k': 'sigma',
      'binder': binder(b),
      'body': term(body),
    },
    IrNatLit(:final value, :final type) => {
      'k': 'nat',
      'value': value.toString(),
      'type': term(type),
    },
    IrDecLit(:final text, :final type) => {
      'k': 'decimal',
      'text': text,
      'type': term(type),
    },
    IrStrLit(:final value) => {'k': 'string', 'value': value},
    IrProj(:final structure, :final field, :final target) => {
      'k': 'proj',
      'structure': ref(structure),
      'field': field,
      'target': term(target),
    },
    IrIte(:final condition, :final thenBranch, :final elseBranch) => {
      'k': 'ite',
      'condition': term(condition),
      'then': term(thenBranch),
      'else': term(elseBranch),
    },
    IrMatch(:final scrutinees, :final arms, :final resultType) => {
      'k': 'match',
      'scrutinees': [for (final s in scrutinees) term(s)],
      'arms': [
        for (final a in arms)
          {
            'vars': [for (final v in a.vars) binder(v)],
            'patterns': [for (final p in a.patterns) term(p)],
            'body': term(a.body),
          },
      ],
      'resultType': term(resultType),
    },
    IrQuant(:final kind, binder: final b, :final bound, :final body) => {
      'k': 'quant',
      'kind': kind.name,
      'binder': binder(b),
      if (bound != null) 'bound': term(bound),
      'body': term(body),
    },
    IrBinary(:final op, :final left, :final right, :final at) => {
      'k': 'binary',
      'op': op.name,
      'left': term(left),
      'right': term(right),
      // Since 0.115.0, an order relation's type; absent before and for
      // other operators, so older documents read as they did.
      if (at != null) 'at': term(at),
    },
    IrUnary(:final op, :final operand) => {
      'k': 'unary',
      'op': op.name,
      'operand': term(operand),
    },
    IrSetOf(binder: final b, :final bound, :final predicate) => {
      'k': 'setOf',
      'binder': binder(b),
      if (bound != null) 'bound': term(bound),
      'predicate': term(predicate),
    },
    IrSetLit(:final elementType, :final elements) => {
      'k': 'setLit',
      'elementType': term(elementType),
      'elements': [for (final e in elements) term(e)],
    },
    IrTuple(:final elements) => {
      'k': 'tuple',
      'elements': [for (final e in elements) term(e)],
    },
    IrCoe(term: final inner, :final targetType) => {
      'k': 'coe',
      'term': term(inner),
      'targetType': term(targetType),
    },
    IrBoolProp(:final value) => {'k': 'bool', 'value': value},
  };

  static List<Object?> telescope(List<IrContextEntry> entries) => [
    for (final e in entries) {'kind': e.kind.name, ...binder(e.binder)},
  ];

  static Map<String, Object?>? proof(IrProofSpec? p) => switch (p) {
    null => null,
    IrCalcProof(:final terms, :final ops, :final proofs) => {
      'kind': 'calc',
      'terms': [for (final t in terms) term(t)],
      'ops': [for (final o in ops) o.name],
      'proofs': [for (final q in proofs) proof(q)],
    },
    IrStructuredProof(:final haves, :final steps, :final conclusion) => {
      'kind': 'structured',
      'haves': [
        for (final h in haves)
          {
            'name': h.name,
            'statement': term(h.statement),
            'proof': proof(h.proof),
          },
      ],
      // Every step in order (since 0.25.0), the claims among them.
      'steps': [
        for (final s in steps)
          switch (s) {
            IrHave(:final name) => {'kind': 'have', 'name': name},
            IrIntro(:final entries) => {
              'kind': 'intro',
              'names': [for (final e in entries) e.binder.name],
            },
            IrObtain(
              :final witness,
              :final hypotheses,
              :final statement,
              proof: final obtained,
            ) =>
              {
                'kind': 'obtain',
                'witness': witness,
                'hypotheses': hypotheses,
                'statement': term(statement),
                'proof': proof(obtained),
              },
            IrUse(:final witness) => {'kind': 'use', 'witness': term(witness)},
            IrSuppose(:final entry) => {
              'kind': 'suppose',
              'name': entry.binder.name,
            },
          },
      ],
      'conclusion': proof(conclusion),
    },
    // Since 0.26.0: the closing steps with two branches.
    IrCasesProof(:final name, :final disjunction, :final left, :final right) =>
      {
        'kind': 'cases',
        'name': name,
        'disjunction': term(disjunction),
        'left': proof(left),
        'right': proof(right),
      },
    IrSplitProof(:final iff, :final left, :final right) => {
      'kind': 'split',
      'iff': iff,
      'left': proof(left),
      'right': proof(right),
    },
    // Since 0.31.0: a new kind, a compatible addition (the format version
    // stays 2, as for `cases` and `split` in 0.26.0).
    IrInductionProof(
      :final variable,
      :final predecessor,
      :final hypothesis,
      :final zero,
      :final succ,
    ) =>
      {
        'kind': 'induction',
        'variable': variable,
        'predecessor': predecessor,
        'hypothesis': hypothesis,
        'zero': proof(zero),
        'succ': proof(succ),
      },
    // Since 0.34.0, as compatible an addition.
    IrStructuralInductionProof(
      :final variable,
      :final inductive,
      :final cases,
    ) =>
      {
        'kind': 'structuralInduction',
        'variable': variable,
        'inductive': ref(inductive),
        'cases': [
          for (final c in cases)
            {
              'constructor': ref(c.constructor),
              'fields': c.fieldNames,
              'hypotheses': c.hypothesisNames,
              'proof': proof(c.proof),
            },
        ],
      },
    // Since 0.53.0, as compatible an addition.
    IrMutualInductionProof(:final inductive, :final cases) => {
      'kind': 'mutualInduction',
      'inductive': ref(inductive),
      'cases': [
        for (final c in cases)
          {
            'constructor': ref(c.constructor),
            'fields': c.fieldNames,
            'hypotheses': [
              for (var i = 0; i < c.hypothesisFields.length; i++)
                {
                  'field': c.hypothesisFields[i],
                  'theorem': ref(c.hypothesisTheorems[i]),
                },
            ],
          },
      ],
    },
    // Since 0.33.0, as compatible an addition.
    IrShapeCasesProof(:final variable, :final predecessor, :final cases) => {
      'kind': 'shapeCases',
      'variable': variable,
      'predecessor': predecessor,
      'cases': [for (final c in cases) proof(c.proof)],
    },
    // Since 0.32.0, as compatible an addition.
    IrStrongInductionProof(:final variable, :final hypothesis, :final body) => {
      'kind': 'strongInduction',
      'variable': variable,
      'hypothesis': hypothesis,
      'body': proof(body),
    },
    IrTacticProof(:final text) => {'kind': 'tactic', 'text': text},
    IrStrategyProof(:final name, :final args) => {
      'kind': 'strategy',
      'name': name,
      if (args.isNotEmpty)
        'args': {
          for (final MapEntry(:key, :value) in args.entries)
            key: switch (value) {
              IrNatArg(:final value) => {'nat': value.toString()},
              IrDurationArg(:final value) => {'ms': value.inMilliseconds},
              IrNameArg(:final value) => {'name': value},
              IrLemmasArg(:final lemmas) => {
                'lemmas': [
                  for (final l in lemmas)
                    l.ref != null ? {'ref': ref(l.ref!)} : {'lean': l.leanName},
                ],
              },
            },
        },
    },
  };

  static Map<String, Object?> decl(IrDecl d, String? hash) => {
    'ref': ref(d.ref),
    'hash': ?hash,
    ...switch (d) {
      IrDefinition(
        :final params,
        :final type,
        :final value,
        :final recursive,
        :final mutual,
      ) =>
        {
          'kind': 'definition',
          'params': telescope(params),
          'type': term(type),
          'value': term(value),
          if (recursive) 'recursive': true,
          if (mutual) 'mutual': true,
        },
      IrExtern(
        :final params,
        :final type,
        :final leanName,
        :final leanModule,
        :final value,
        :final projection,
        :final levelParams,
      ) =>
        {
          'kind': 'extern',
          if (levelParams.isNotEmpty) 'levelParams': levelParams,
          'params': telescope(params),
          'type': term(type),
          'lean': leanName,
          'leanModule': ?leanModule,
          if (d case IrExtern(isClass: true)) 'class': true,
          // Only present when set (since 0.65.0), so opaque externs' JSON
          // is unchanged.
          if (value != null) 'value': term(value),
          // Likewise only when set (since 0.85.0).
          if (projection != null)
            'projection': {
              'constructor': ref(projection.constructor),
              'field': projection.field,
              // Only of a field that is a function (since 0.144.0).
              if (projection.arguments > 0) 'arguments': projection.arguments,
            },
        },
      IrTheorem(
        :final context,
        :final statement,
        proof: final p,
        :final mutual,
      ) =>
        {
          'kind': 'theorem',
          'context': telescope(context),
          'statement': term(statement),
          'proof': proof(p),
          if (mutual) 'mutual': true,
        },
      IrAxiom(:final context, :final statement) => {
        'kind': 'axiom',
        'context': telescope(context),
        'statement': term(statement),
      },
      IrLaw(:final params, :final statement) => {
        'kind': 'law',
        'params': telescope(params),
        'statement': term(statement),
      },
      IrCoercion(:final function, :final source, :final target) => {
        'kind': 'coercion',
        'function': ref(function),
        'source': term(source),
        'target': term(target),
      },
      IrInductive(
        :final params,
        :final constructors,
        :final type,
        :final mutual,
      ) =>
        {
          'kind': 'inductive',
          'params': telescope(params),
          if (type != IrSort.type) 'type': term(type),
          if (mutual) 'mutual': true,
          'constructors': [
            for (final c in constructors)
              {
                'name': c.name,
                'fields': telescope(c.fields),
                if (c.result case final r?) 'result': term(r),
              },
          ],
        },
      IrStructure(
        :final params,
        :final parents,
        :final fields,
        :final sort,
        :final isClass,
      ) =>
        {
          'kind': 'structure',
          if (isClass) 'class': true,
          'params': telescope(params),
          'parents': [for (final p in parents) term(p)],
          'fields': [
            for (final f in fields)
              {'name': f.name, 'kind': f.kind.name, 'type': term(f.type)},
          ],
          'sort': term(sort),
        },
      IrInstance(:final target, :final fieldValues, :final lawProofs) => {
        'kind': 'instance',
        'target': term(target),
        'fields': {for (final (name, value) in fieldValues) name: term(value)},
        'laws': {
          for (final MapEntry(:key, :value) in lawProofs.entries)
            key: proof(value),
        },
      },
    },
  };

  static Map<String, Object?> module(IrModule m) => {
    'version': formatVersion,
    'module': m.name,
    'imports': m.imports,
    'declarations': [for (final d in m.decls) decl(d, m.hashes[d.ref])],
  };

  // ---------------------------------------------------------------------
  // Decoding (terms). Declarations are decoded by tools that need them;
  // terms are what an agent sends back (e.g. a proposed statement).
  // ---------------------------------------------------------------------

  static IrLevel decodeLevel(Object? j) => switch (j) {
    final int n => LevelNat(n),
    {'succ': final o} => LevelSucc(decodeLevel(o)),
    {'max': [final a, final b]} => LevelMax(decodeLevel(a), decodeLevel(b)),
    {'param': final String n} => LevelParam(n),
    _ => throw FormatException('invalid level: $j'),
  };

  static ConstRef decodeRef(Object? j) {
    final m = j as Map;
    return ConstRef(m['module'] as String, m['name'] as String);
  }

  static IrBinder decodeBinder(Object? j) {
    final m = j as Map;
    return IrBinder(
      m['name'] as String,
      decodeTerm(m['type']),
      info: BinderInfo.values.byName((m['info'] as String?) ?? 'explicit'),
    );
  }

  static IrTerm decodeTerm(Object? j) {
    final m = j as Map;
    IrTerm t(String key) => decodeTerm(m[key]);
    IrTerm? opt(String key) => m[key] == null ? null : decodeTerm(m[key]);
    List<IrTerm> ts(String key) => [
      for (final x in m[key] as List) decodeTerm(x),
    ];
    return switch (m['k']) {
      'sort' => IrSort(decodeLevel(m['level'])),
      'bvar' => IrBVar(m['index'] as int, m['name'] as String),
      'fvar' => IrFVar(m['id'] as int, m['name'] as String),
      'mvar' => IrMVar(m['id'] as int),
      'hole' => const IrHole(),
      'const' => IrConst(
        decodeRef(m['ref']),
        levels: [
          for (final l in m['levels'] as List? ?? const []) decodeLevel(l),
        ],
      ),
      'app' => IrApp(t('fn'), t('arg')),
      'lam' => IrLam(decodeBinder(m['binder']), t('body')),
      'pi' => IrPi(decodeBinder(m['binder']), t('body')),
      'sigma' => IrSigma(decodeBinder(m['binder']), t('body')),
      'nat' => IrNatLit(BigInt.parse(m['value'] as String), t('type')),
      'decimal' => IrDecLit(m['text'] as String, t('type')),
      'string' => IrStrLit(m['value'] as String),
      'proj' => IrProj(
        decodeRef(m['structure']),
        m['field'] as String,
        t('target'),
      ),
      'ite' => IrIte(t('condition'), t('then'), t('else')),
      'match' => IrMatch(ts('scrutinees'), [
        for (final a in m['arms'] as List)
          IrMatchArm(
            [for (final v in (a as Map)['vars'] as List) decodeBinder(v)],
            [for (final p in a['patterns'] as List) decodeTerm(p)],
            decodeTerm(a['body']),
          ),
      ], t('resultType')),
      'quant' => IrQuant(
        IrQuantKind.values.byName(m['kind'] as String),
        decodeBinder(m['binder']),
        opt('bound'),
        t('body'),
      ),
      'binary' => IrBinary(
        IrBinaryOp.values.byName(m['op'] as String),
        t('left'),
        t('right'),
        at: opt('at'),
      ),
      'unary' => IrUnary(
        IrUnaryOp.values.byName(m['op'] as String),
        t('operand'),
      ),
      'setOf' => IrSetOf(
        decodeBinder(m['binder']),
        opt('bound'),
        t('predicate'),
      ),
      'setLit' => IrSetLit(t('elementType'), ts('elements')),
      'tuple' => IrTuple(ts('elements')),
      'coe' => IrCoe(t('term'), t('targetType')),
      'bool' => IrBoolProp(m['value'] as bool),
      final k => throw FormatException('unknown IR term kind: $k'),
    };
  }
}
