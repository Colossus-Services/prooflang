// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_printer.dart';
import '../ir/ir_term.dart';
import 'unifier.dart';

/// Checks the IR invariants of `doc/ir_spec.md` §4 on elaborated modules:
/// - closedness: no free variables, metavariables or loose bound variables;
/// - every referenced constant exists;
/// - applications are well typed (argument type = parameter type);
/// - quantifier bodies, hypotheses, laws, statements and goals are
///   propositions.
///
/// It is an *independent* re-derivation of types, not a call back into the
/// elaborator, so it catches elaborator bugs rather than repeating them.
/// Violations are compiler bugs; tests assert there are none.
final class IrValidator {
  final IrTerm? Function(ConstRef ref) typeOf;
  final IrStructure? Function(ConstRef ref) structureOf;

  /// Transparent externs' unfoldings (`Environment.unfolding`, since
  /// 0.65.0), so IR the elaborator accepted by unfolding one validates as
  /// it does; none: nothing unfolds.
  final IrTerm? Function(ConstRef ref)? unfoldingOf;

  /// Non-recursive definitions' unfoldings (`Environment.
  /// definitionUnfolding`, since 0.78.0), as the elaborator's unifier
  /// has them; none: no definition unfolds.
  final IrTerm? Function(ConstRef ref)? definitionUnfoldingOf;

  /// Projection externs' fields (`Environment.projection`, since 0.85.0),
  /// as the elaborator's unifier has them; none: no projection reduces.
  final ProjectionLookup? projectionOf;

  /// Constants' Lean names (`Environment.leanName`, since 0.87.0), as the
  /// elaborator's unifier has them; none: no fallback that stands for a
  /// Lean definition applies.
  final String? Function(ConstRef ref)? leanNameOf;

  /// A module's extern by Lean name (`Environment.siblingNamed`, since
  /// 0.144.0), as the elaborator's unifier has it; none: an arrow of an
  /// opposite category between variables is not read as its definition.
  final ConstRef? Function(ConstRef beside, String leanName)? siblingNamed;

  IrValidator({
    required this.typeOf,
    required this.structureOf,
    this.unfoldingOf,
    this.definitionUnfoldingOf,
    this.projectionOf,
    this.leanNameOf,
    this.siblingNamed,
  });

  final List<String> _problems = [];
  final Map<int, IrTerm> _fvarTypes = {};
  int _nextFVar = 1 << 30; // disjoint from elaborator ids
  String _where = '';

  late final Unifier _unifier = Unifier(
    MetaContext(),
    unfoldingOf: unfoldingOf,
    definitionUnfoldingOf: definitionUnfoldingOf,
    projectionOf: projectionOf,
    leanNameOf: leanNameOf,
    siblingNamed: siblingNamed,
    typeOfTerm: _shallowType,
  );

  /// [term]'s type when it is cheap to tell, without reporting anything
  /// ([_infer] reports what it cannot type): a free variable's, a
  /// constant's, or an application of one (its function's Π at the
  /// argument); null otherwise. The unifier's `typeOfTerm` (since 0.91.0),
  /// as the elaborator's `_shallowType` is its own, so a `Set`'s `∪`, `∩`,
  /// `\` read alike on both sides.
  IrTerm? _shallowType(IrTerm term) {
    switch (term) {
      case IrFVar(:final id):
        return _fvarTypes[id];
      case IrConst(:final ref):
        return typeOf(ref);
      case IrApp(:final fn, :final arg):
        final f = _shallowType(fn);
        if (f == null) return null;
        final pi = _unifier.whnf(f);
        return pi is IrPi ? instantiate(pi.body, arg) : null;
      default:
        return null;
    }
  }

  static const _printer = IrPrinter();

  List<String> validateModule(IrModule module) {
    _problems.clear();
    for (final d in module.decls) {
      _where = d.ref.qualified;
      _decl(d);
    }
    for (final o in module.obligations) {
      _where = 'obligation ${o.id}';
      _closed(_closeForValidation(o.context, o.goal));
      _withTelescope(o.context, () => _expectProp(o.goal, 'goal'));
    }
    return List.of(_problems);
  }

  void _problem(String message) => _problems.add('$_where: $message');

  void _decl(IrDecl d) {
    switch (d) {
      case IrDefinition(:final params, :final type, :final value):
        _withTelescope(params, () {
          _closedUnder(type, params.length);
          _closedUnder(value, params.length);
          final vt = _infer(value);
          if (vt != null) _expectEqual(vt, type, 'definition value');
        });
      case IrTheorem(:final context, :final statement):
        _withTelescope(context, () => _expectProp(statement, 'statement'));
      case IrAxiom(:final context, :final statement):
        _withTelescope(context, () => _expectProp(statement, 'statement'));
      case IrLaw(:final params, :final statement):
        _withTelescope(params, () => _expectProp(statement, 'statement'));
      case IrExtern(:final params, :final type, :final value):
        // The declared type must be closed and a type; whether the Lean
        // constant really has it is checked by Lean (lean_codegen).
        _withTelescope(params, () {
          _closedUnder(type, params.length);
          final sort = _infer(type);
          if (sort != null && _unifier.whnf(sort) is! IrSort) {
            _problem('extern type is not a type');
          }
          // Its unfolding (since 0.65.0) has the type, as a definition's
          // value does; that the constant unfolds to it Lean checks.
          if (value != null) {
            _closedUnder(value, params.length);
            final vt = _infer(value);
            if (vt != null) _expectEqual(vt, type, 'extern unfolding');
          }
        });
      case IrStructure(:final params, :final fields):
        final asEntries = [
          ...params,
          for (final f in fields)
            IrContextEntry(
              IrBinder(f.name, f.type),
              f.kind == FieldKind.law
                  ? ContextKind.hypothesis
                  : ContextKind.variable,
            ),
        ];
        _withTelescope(asEntries, () {});
      case IrCoercion(:final source, :final target):
        _closed(source);
        _closed(target);
      case IrInductive(:final params, :final constructors):
        // Each constructor's fields form a telescope after the parameters.
        for (final c in constructors) {
          _where = 'constructor ${d.ref.name}.${c.name}';
          _withTelescope([...params, ...c.fields], () {});
        }
      case IrInstance(:final target, :final fieldValues):
        _closed(target);
        for (final (name, v) in fieldValues) {
          _closed(v);
          _infer(v) ?? _problem('cannot type field $name');
        }
    }
  }

  /// Opens [entries] as free variables (checking each entry's type), runs
  /// [body] with them in scope, then removes them.
  void _withTelescope(List<IrContextEntry> entries, void Function() body) {
    final opened = <IrTerm>[];
    for (final e in entries) {
      final type = instantiateTelescope(e.binder.type, opened);
      if (hasLooseBVars(type)) _problem('loose variable in ${e.binder.name}');
      final sort = _infer(type);
      if (sort != null && _unifier.whnf(sort) is! IrSort) {
        _problem("type of '${e.binder.name}' is not a type");
      }
      if (e.kind == ContextKind.hypothesis) _expectProp(type, e.binder.name);
      final fv = IrFVar(_nextFVar++, e.binder.name);
      _fvarTypes[fv.id] = type;
      opened.add(fv);
    }
    _opened.add(opened);
    try {
      body();
    } finally {
      _opened.removeLast();
    }
  }

  /// Telescopes currently opened, so terms under them can be instantiated.
  final List<List<IrTerm>> _opened = [];

  IrTerm _open(IrTerm t) {
    var result = t;
    for (final frame in _opened.reversed) {
      result = instantiateTelescope(result, frame);
    }
    return result;
  }

  void _closedUnder(IrTerm t, int binders) {
    if (containsMVar(t)) _problem('metavariable left in a declaration');
    if (containsFVar(t)) _problem('free variable leaked into a declaration');
  }

  void _closed(IrTerm t) => _closedUnder(t, 0);

  void _expectProp(IrTerm p, String what) {
    final open = _open(p);
    if (containsMVar(open)) _problem('metavariable in $what');
    final t = _infer(open);
    if (t == null) return;
    final w = _unifier.whnf(t);
    if (w is! IrSort || !w.isProp) {
      _problem('$what is not a proposition (type ${_printer.term(t)})');
    }
  }

  void _expectEqual(IrTerm actual, IrTerm expected, String what) {
    if (!_unifier.unify(_open(actual), _open(expected))) {
      _problem(
        '$what: type ${_printer.term(actual)} ≠ ${_printer.term(expected)}',
      );
    }
  }

  /// The type of [term] (opened: no loose bound variables), or null if it
  /// cannot be determined (holes) — which is not an error.
  IrTerm? _infer(IrTerm term) {
    final t = _open(term);
    switch (t) {
      case IrSort(:final level):
        return IrSort(level.succ());
      case IrBVar():
        _problem('loose bound variable ${t.name}');
        return null;
      case IrFVar(:final id):
        return _fvarTypes[id] ??
            (() {
              _problem('unknown free variable ${t.name}');
              return null;
            })();
      case IrMVar():
        _problem('metavariable');
        return null;
      case IrHole():
        return null;
      case IrConst(:final ref):
        final type = typeOf(ref);
        if (type == null) _problem('unknown constant $ref');
        return type;
      case IrApp(:final fn, :final arg):
        final ft = _infer(fn);
        if (ft == null) return null;
        // Unfolded where it is no Π, as the elaborator applies it (since
        // 0.73.0: `h: Surjective(f)` applied to `y`).
        var pi = _unifier.whnf(ft);
        // A proposition applied (since 0.79.0: `h: ∀ x: α: P(x)` to `a`,
        // `h: p → q` to `hp`), as the elaborator reads it.
        if (pi is! IrPi) pi = propositionAsFunction(pi) ?? pi;
        if (pi is! IrPi) pi = _unifier.whnfUnfolded(ft);
        // An inclusion or a negation applied (since 0.140.0: `h: s ⊆ t` to
        // an element and a proof of `x ∈ s`), as the elaborator reads it.
        if (pi is! IrPi) {
          pi =
              relationAsFunction(pi, leanNameOf: leanNameOf ?? (_) => null) ??
              pi;
        }
        if (pi is! IrPi) {
          _problem('applying a non-function of type ${_printer.term(ft)}');
          return null;
        }
        final at = _infer(arg);
        if (at != null && !_unifier.unify(at, pi.binder.type)) {
          _problem(
            'argument type ${_printer.term(at)} ≠ '
            'parameter type ${_printer.term(pi.binder.type)}',
          );
        }
        return instantiate(pi.body, arg);
      case IrLam(:final binder, :final body):
        return _under(binder.type, binder.name, body, (b, fv) {
          final bt = _infer(b);
          return bt == null ? null : IrPi(binder, abstractFVar(bt, fv.id));
        });
      case IrPi(:final binder, :final body) ||
          IrSigma(:final binder, :final body):
        final s1 = _infer(binder.type);
        return _under(binder.type, binder.name, body, (b, _) {
          final s2 = _infer(b);
          final l1 = s1 is IrSort ? s1.level : IrLevel.one;
          if (s2 is IrSort && s2.isProp && t is IrPi) return IrSort.prop;
          return IrSort(IrLevel.max(l1, s2 is IrSort ? s2.level : IrLevel.one));
        });
      case IrNatLit(:final type) || IrDecLit(:final type):
        return type;
      case IrStrLit():
        return const IrConst(ConstRef.std('String'));
      case IrProj(:final structure, :final field, :final target):
        final s = structureOf(structure);
        if (s == null) {
          _problem('projection from unknown structure $structure');
          return null;
        }
        final tt = _infer(target);
        final (_, args) = appSpine(tt == null ? target : _unifier.whnf(tt));
        final values = <IrTerm>[...args];
        for (final f in s.fields) {
          if (f.name == field) return instantiateTelescope(f.type, values);
          values.add(IrProj(structure, f.name, target));
        }
        _problem('structure $structure has no field $field');
        return null;
      case IrIte(:final condition, :final thenBranch):
        _expectProp(condition, 'if condition');
        return _infer(thenBranch);
      case IrMatch(:final resultType):
        return resultType;
      case IrQuant(:final binder, :final bound, :final body):
        if (bound != null) _infer(bound);
        _under(binder.type, binder.name, body, (b, _) {
          _expectProp(b, 'quantifier body');
          return null;
        });
        return IrSort.prop;
      case IrBinary(:final op, :final left, :final right):
        switch (op.opClass) {
          case IrOpClass.logic:
            if (op != IrBinaryOp.implies) _expectProp(left, op.name);
            _expectProp(right, op.name);
            return IrSort.prop;
          case IrOpClass.relation:
            _infer(left);
            _infer(right);
            return IrSort.prop;
          case IrOpClass.arithmetic || IrOpClass.set:
            _infer(right);
            return _infer(left);
          case IrOpClass.function:
            final f = _infer(left);
            final g = _infer(right);
            final fp = f == null ? null : _unifier.whnf(f);
            final gp = g == null ? null : _unifier.whnf(g);
            if (fp is IrPi && gp is IrPi) {
              return IrPi(IrBinder('_', gp.binder.type), fp.body);
            }
            return null;
          case IrOpClass.type:
            final a = _infer(left);
            final b = _infer(right);
            return IrSort(
              IrLevel.max(
                a is IrSort ? a.level : IrLevel.one,
                b is IrSort ? b.level : IrLevel.one,
              ),
            );
        }
      case IrUnary(op: IrUnaryOp.not, :final operand):
        _expectProp(operand, 'negation');
        return IrSort.prop;
      case IrUnary(:final operand):
        return _infer(operand);
      case IrSetOf(:final binder, :final predicate):
        _under(binder.type, binder.name, predicate, (p, _) {
          _expectProp(p, 'set-builder predicate');
          return null;
        });
        return IrApp(const IrConst(ConstRef.std('Set')), binder.type);
      case IrSetLit(:final elementType, :final elements):
        elements.forEach(_infer);
        return IrApp(const IrConst(ConstRef.std('Set')), elementType);
      case IrTuple(:final elements):
        final types = [for (final e in elements) _infer(e)];
        if (types.contains(null)) return null;
        var type = types.last!;
        for (var i = types.length - 2; i >= 0; i--) {
          type = IrBinary(IrBinaryOp.prod, types[i]!, type);
        }
        return type;
      case IrCoe(:final term, :final targetType):
        _infer(term);
        return targetType;
      case IrBoolProp():
        return IrSort.prop;
    }
  }

  /// Opens one binder of type [type] over [body] and calls [k] with the
  /// opened body and its free variable.
  IrTerm? _under(
    IrTerm type,
    String name,
    IrTerm body,
    IrTerm? Function(IrTerm body, IrFVar fv) k,
  ) {
    final fv = IrFVar(_nextFVar++, name);
    _fvarTypes[fv.id] = type;
    return k(instantiate(body, fv), fv);
  }
}

/// Closes an obligation for the closedness check (variables of its context
/// become ∀). Kept here rather than importing the canonicalizer so the
/// validator stays independent of the code it checks.
IrTerm _closeForValidation(List<IrContextEntry> context, IrTerm goal) {
  var result = goal;
  for (final e in context.reversed) {
    result = IrQuant(IrQuantKind.forall, e.binder, null, result);
  }
  return result;
}
