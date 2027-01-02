// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'ir_decl.dart';
import 'ir_term.dart';

/// [term] with [f] applied to each universe level it mentions: its sorts'
/// and its constants' stated ones (since 0.142.0). [constant], when given,
/// makes a constant with stated levels instead.
IrTerm mapLevels(
  IrTerm term,
  IrLevel Function(IrLevel level) f, {
  IrTerm Function(IrConst constant)? constant,
}) => transformTerm(term, (t, _) {
  switch (t) {
    case IrSort(:final level):
      return IrSort(f(level), span: t.span);
    case IrConst(:final ref, :final levels) when levels.isNotEmpty:
      return constant?.call(t) ??
          IrConst(ref, levels: [for (final l in levels) f(l)], span: t.span);
    default:
      // Nothing in it has a level [f] may change (since 0.160.0).
      return t is IrApp && !t.holdsLevel ? t : null;
  }
});

/// [term], of an extern with the universe parameters [parameters], at the
/// stated [levels]: `Cardinal`'s `Type(u + 1)` at `Cardinal.{v}` is `Type(v +
/// 1)` (since 0.142.0). [term] itself where none is stated.
IrTerm substituteLevels(
  IrTerm term,
  List<String> parameters,
  List<IrLevel> levels,
) {
  if (levels.isEmpty || levels.length != parameters.length) return term;
  final values = Map.fromIterables(parameters, levels);
  return mapLevels(term, (l) => l.replacing((name) => values[name]));
}

/// The declared [type] of [constant], an extern with the universe parameters
/// [parameters], at this use (since 0.142.0): at the levels it states. Where it
/// states none, the constants of its type state none either: `Cardinal.sum`'s
/// `ι → Cardinal.{v}` names the declaration's `v`, no level of the use, which
/// is inferred. For what writes or reads a constant's type at a use (the
/// import printer and the Lean generator).
IrTerm typeAtStatedLevels(
  IrTerm type,
  List<String> parameters,
  IrConst constant,
) => constant.levels.isEmpty
    ? withoutConstantLevels(type)
    : substituteLevels(type, parameters, constant.levels);

/// [term] with no level stated for any of its constants (since 0.142.0). For
/// what reads a type whatever its constants' levels are.
IrTerm withoutConstantLevels(IrTerm term) =>
    mapLevels(term, (l) => l, constant: (c) => IrConst(c.ref, span: c.span));

/// Callback for [transformTerm]: return a replacement for [term] found under
/// [depth] binders (counting from where the traversal started), or null to
/// let the traversal rebuild [term] from its transformed children.
typedef IrRewrite = IrTerm? Function(IrTerm term, int depth);

/// Structural, binder-aware rewrite. Every operation in this file is
/// expressed through it, so binder bookkeeping lives in exactly one place:
/// a binder's type is visited at the current depth, its body at depth + 1,
/// and the pattern variables of a match arm at successive depths.
///
/// A term none of whose parts [f] changed is returned itself, not a copy
/// (since 0.149.0): most calls change a few variables of a large term, and
/// copying the rest was half the time of checking a module of category theory.
IrTerm transformTerm(IrTerm term, IrRewrite f, [int depth = 0]) {
  final replaced = f(term, depth);
  if (replaced != null) return replaced;
  // Whether some part became another object: then [term] is built again.
  var changed = false;
  IrTerm go(IrTerm t, [int extra = 0]) {
    final transformed = transformTerm(t, f, depth + extra);
    if (!identical(transformed, t)) changed = true;
    return transformed;
  }

  // The commonest node by far, without the closures' cost.
  if (term is IrApp) {
    final fn = transformTerm(term.fn, f, depth);
    final arg = transformTerm(term.arg, f, depth);
    return identical(fn, term.fn) && identical(arg, term.arg)
        ? term
        : IrApp.indexed(fn, arg, span: term.span);
  }
  IrBinder binder(IrBinder b, [int extra = 0]) => b.withType(go(b.type, extra));
  final s = term.span;
  final rebuilt = switch (term) {
    IrSort() ||
    IrBVar() ||
    IrFVar() ||
    IrMVar() ||
    IrHole() ||
    IrConst() ||
    IrStrLit() ||
    IrBoolProp() ||
    // Returned above.
    IrApp() => term,
    IrLam(binder: final b, :final body) => IrLam(
      binder(b),
      go(body, 1),
      span: s,
    ),
    IrPi(binder: final b, :final body) => IrPi(binder(b), go(body, 1), span: s),
    IrSigma(binder: final b, :final body) => IrSigma(
      binder(b),
      go(body, 1),
      span: s,
    ),
    IrNatLit(:final value, :final type) => IrNatLit(value, go(type), span: s),
    IrDecLit(:final text, :final type) => IrDecLit(text, go(type), span: s),
    IrProj(:final structure, :final field, :final target) => IrProj(
      structure,
      field,
      go(target),
      span: s,
    ),
    IrIte(:final condition, :final thenBranch, :final elseBranch) => IrIte(
      go(condition),
      go(thenBranch),
      go(elseBranch),
      span: s,
    ),
    IrMatch(:final scrutinees, :final arms, :final resultType) => IrMatch(
      [for (final x in scrutinees) go(x)],
      [
        for (final arm in arms)
          IrMatchArm(
            [for (var i = 0; i < arm.vars.length; i++) binder(arm.vars[i], i)],
            [for (final p in arm.patterns) go(p, arm.vars.length)],
            go(arm.body, arm.vars.length),
          ),
      ],
      go(resultType),
      span: s,
    ),
    IrQuant(:final kind, binder: final b, :final bound, :final body) => IrQuant(
      kind,
      binder(b),
      bound == null ? null : go(bound),
      go(body, 1),
      span: s,
    ),
    IrBinary(:final op, :final left, :final right, :final at) => IrBinary(
      op,
      go(left),
      go(right),
      // At the operands' depth: shifted and substituted with them.
      at: at == null ? null : go(at),
      span: s,
    ),
    IrUnary(:final op, :final operand) => IrUnary(op, go(operand), span: s),
    IrSetOf(binder: final b, :final bound, :final predicate) => IrSetOf(
      binder(b),
      bound == null ? null : go(bound),
      go(predicate, 1),
      span: s,
    ),
    IrSetLit(:final elementType, :final elements) => IrSetLit(go(elementType), [
      for (final e in elements) go(e),
    ], span: s),
    IrTuple(:final elements) => IrTuple([
      for (final e in elements) go(e),
    ], span: s),
    IrCoe(:final term, :final targetType) => IrCoe(
      go(term),
      go(targetType),
      span: s,
    ),
  };
  return changed ? rebuilt : term;
}

/// Visits every subterm (pre-order) with its binder depth.
void visitTerm(IrTerm term, void Function(IrTerm term, int depth) visit) {
  anySubterm(term, (t, d) {
    visit(t, d);
    return false;
  });
}

/// Whether [test] holds of some subterm of [term], given its binder depth
/// (since 0.149.0): visited as [transformTerm] does, pre-order, up to the first
/// it holds of, and nothing is built. For [visitTerm] and the predicates below.
bool anySubterm(
  IrTerm term,
  bool Function(IrTerm term, int depth) test, [
  int depth = 0,
]) {
  if (test(term, depth)) return true;
  bool any(IrTerm t, [int extra = 0]) => anySubterm(t, test, depth + extra);
  return switch (term) {
    IrSort() ||
    IrBVar() ||
    IrFVar() ||
    IrMVar() ||
    IrHole() ||
    IrConst() ||
    IrStrLit() ||
    IrBoolProp() => false,
    IrApp(:final fn, :final arg) => any(fn) || any(arg),
    IrLam(:final binder, :final body) ||
    IrPi(:final binder, :final body) ||
    IrSigma(:final binder, :final body) => any(binder.type) || any(body, 1),
    IrNatLit(:final type) || IrDecLit(:final type) => any(type),
    IrProj(:final target) => any(target),
    IrIte(:final condition, :final thenBranch, :final elseBranch) =>
      any(condition) || any(thenBranch) || any(elseBranch),
    IrMatch(:final scrutinees, :final arms, :final resultType) =>
      scrutinees.any(any) ||
          arms.any((arm) {
            final vars = arm.vars;
            for (var i = 0; i < vars.length; i++) {
              if (any(vars[i].type, i)) return true;
            }
            return arm.patterns.any((p) => any(p, vars.length)) ||
                any(arm.body, vars.length);
          }) ||
          any(resultType),
    IrQuant(:final binder, :final bound, :final body) =>
      any(binder.type) || (bound != null && any(bound)) || any(body, 1),
    IrBinary(:final left, :final right, :final at) =>
      any(left) || any(right) || (at != null && any(at)),
    IrUnary(:final operand) => any(operand),
    IrSetOf(:final binder, :final bound, :final predicate) =>
      any(binder.type) || (bound != null && any(bound)) || any(predicate, 1),
    IrSetLit(:final elementType, :final elements) =>
      any(elementType) || elements.any(any),
    IrTuple(:final elements) => elements.any(any),
    IrCoe(:final term, :final targetType) => any(term) || any(targetType),
  };
}

/// Substitutes [value] for the bound variable of the binder just removed
/// (BVar 0 at the top of [body]).
///
/// [value] may have loose bound variables (when reducing under binders, see
/// [betaReduce]): where it is inserted under `d` extra binders its loose
/// variables are shifted by `d`, so they keep pointing at the same binders.
/// For closed values — all elaborator terms, whose locals are free variables
/// — the shift is a no-op.
IrTerm instantiate(IrTerm body, IrTerm value) {
  final open = hasLooseBVars(value);
  return transformTerm(body, (t, d) {
    if (t is IrBVar) {
      if (t.index == d) return open ? shiftLooseBVars(value, d) : value;
      if (t.index > d) return IrBVar(t.index - 1, t.name, span: t.span);
      return t;
    }
    // Nothing in it is loose here (since 0.149.0, as in the others below).
    return t is IrApp && t.looseBound <= d ? t : null;
  });
}

/// [instantiate], β-reducing where the substituted variable heads an
/// application (since 0.97.0): `P(a)` with `P := λ x ↦ π(e(x))` is
/// `π(e(a))`, not the redex `(λ x ↦ π(e(x)))(a)`. Lean's `instantiateForall`
/// (`instantiateBetaRevRange`) does this when it types an application, so
/// a parameter type that applies a family argument reads as Lean's does.
/// Only that head: other redexes in [body] stay. For [Elaborator]'s calls
/// (`_elabCall`).
IrTerm instantiateBeta(IrTerm body, IrTerm value) {
  if (value is! IrLam) return instantiate(body, value);
  final open = hasLooseBVars(value);
  // [value] as it reads under [d] binders of [body].
  IrTerm at(int d) => open ? shiftLooseBVars(value, d) : value;
  IrTerm? rewrite(IrTerm t, int d) {
    // As [instantiate]: the variable is the value; outer ones move in.
    if (t is IrBVar) {
      if (t.index == d) return at(d);
      if (t.index > d) return IrBVar(t.index - 1, t.name, span: t.span);
      return t;
    }
    if (t is! IrApp) return null;
    if (t.looseBound <= d) return t;
    final (head, args) = appSpine(t);
    if (head is! IrBVar || head.index != d) return null;
    // The value at this depth; each of its λs then takes an argument, the
    // arguments themselves instantiated at the same depth (they may
    // mention the variable too). Each λ's body is under one binder more,
    // which [instantiate] accounts for.
    var fn = at(d);
    final rest = [for (final a in args) transformTerm(a, rewrite, d)];
    var i = 0;
    while (fn is IrLam && i < rest.length) {
      fn = instantiate(fn.body, rest[i]);
      i++;
    }
    return mkApps(fn, rest.skip(i));
  }

  return transformTerm(body, rewrite);
}

/// β-normal form: reduces every `(λ x ↦ b) a` to `b[x := a]`, including
/// under binders. Definitional, so it never changes what is being proved
/// (`doc/semantic_model.md` §7); used to present instantiated structure
/// laws as `0 + a = a` rather than `(λ a b ↦ a + b)(0, a) = a`.
IrTerm betaReduce(IrTerm term) {
  // As most terms (since 0.160.0): an application tells it at once.
  if (!term.holdsRedex) return term;
  final reducedChildren = transformTerm(
    term,
    (t, _) => identical(t, term) ? null : betaReduce(t),
  );
  if (reducedChildren is IrApp && reducedChildren.fn is IrLam) {
    final lam = reducedChildren.fn as IrLam;
    return betaReduce(instantiate(lam.body, reducedChildren.arg));
  }
  return reducedChildren;
}

/// Replaces the free variable [fvarId] with the bound variable of a new
/// binder placed at the top of [term] — the inverse of [instantiate].
/// [term] must not contain loose bound variables.
IrTerm abstractFVar(IrTerm term, int fvarId) => transformTerm(term, (t, d) {
  if (t is IrFVar && t.id == fvarId) return IrBVar(d, t.name, span: t.span);
  return t is IrApp && !t.holdsFVar ? t : null;
});

/// Abstracts several free variables at once, for a term that will sit under
/// a telescope binding [fvarIds] (outermost first): the last id becomes
/// BVar 0, the one before it BVar 1, and so on.
///
/// Abstracting them one at a time with [abstractFVar] would be wrong: after
/// the first, the term has a loose BVar 0 that the second would collide
/// with.
IrTerm abstractFVars(IrTerm term, List<int> fvarIds) {
  if (fvarIds.isEmpty) return term;
  final position = {
    for (var i = 0; i < fvarIds.length; i++) fvarIds[i]: fvarIds.length - 1 - i,
  };
  return transformTerm(term, (t, d) {
    if (t is IrFVar) {
      final k = position[t.id];
      if (k != null) return IrBVar(d + k, t.name, span: t.span);
    }
    return t is IrApp && !t.holdsFVar ? t : null;
  });
}

/// Instantiates a term that sits under a telescope with [values] (outermost
/// first) — the inverse of [abstractFVars]. All at once (since 0.144.0), so
/// [values] may have loose bound variables, which keep pointing at the same
/// binders: one after the other, a later value would replace those of an
/// earlier one.
IrTerm instantiateTelescope(IrTerm term, List<IrTerm> values) {
  final count = values.length;
  if (count == 0) return term;
  return transformTerm(term, (t, d) {
    if (t is! IrBVar) return t is IrApp && t.looseBound <= d ? t : null;
    if (t.index < d) return t;
    final k = t.index - d;
    return k < count
        ? shiftLooseBVars(values[count - 1 - k], d)
        : IrBVar(t.index - count, t.name, span: t.span);
  });
}

/// Shifts loose bound variables with index >= [cutoff] by [amount] (which may
/// be negative). Used by canonicalization when it adds or removes binders.
IrTerm shiftLooseBVars(IrTerm term, int amount, [int cutoff = 0]) => amount == 0
    ? term
    : transformTerm(term, (t, d) {
        if (t is IrBVar && t.index >= d + cutoff) {
          return IrBVar(t.index + amount, t.name, span: t.span);
        }
        return t is IrApp && t.looseBound <= d + cutoff ? t : null;
      });

/// Whether [term] mentions the loose bound variable [index].
bool hasLooseBVar(IrTerm term, int index) =>
    anySubterm(term, (t, d) => t is IrBVar && t.index == index + d);

/// Whether the Π type [type] (a constant's), applied to its first [n]
/// arguments, has an implicit parameter among them that no later explicit,
/// non-instance one among them mentions (since 0.63.0): one that
/// unification cannot find from the arguments given, only the expected
/// type or instance search can (`DFunLike.coe {F α β} [self] (a : F)`'s
/// `α`, Lean's `outParam`s; `Function.const {α} (β)` applied to `β`
/// alone). A parameter not given finds nothing. The importer's printer
/// ascribes such an application its type, and the Lean code generator
/// writes it with every argument (`@f a₁ … aₙ`).
///
/// Determination propagates: an implicit is fixed too when the type of an
/// implicit that is fixed mentions it (`{α} {x : α} (h : P x)` given `h`:
/// `h` fixes `x`, whose type fixes `α`), computed to a fixed point. Only
/// a mention other than as a function applied to arguments fixes it (since
/// 0.71.0, [_hasRigidLooseBVar]): `Exists.intro`'s `p` in `h : p w` does
/// not.
///
/// With [resultFixes] (since 0.71.0), the type after the [n] binders fixes
/// what it mentions too: the application is elaborated against that
/// expected type (the Lean code generator's check of an extern's
/// signature, `example … : T := c x`). `hidden {α} {a : α} : α` still has
/// one: its result type fixes `α`, but nothing fixes `a`. There, an
/// application to variables bound inside a type (a Miller pattern, `p` in
/// `∃ x: p(x)`) fixes it too, as Lean solves it uniquely: the check's `@`
/// form, which a hand-written extern whose implicits are not the
/// constant's breaks, is kept to what Lean cannot infer. Without it, such
/// a pattern counts as unfixed, which costs only an ascription (the
/// printer's, and the generator's at a use), and ProofLang's checker,
/// solving the pattern, may leave its family unreduced
/// (`Function.update`'s `β`).
bool hasUndeterminedImplicit(IrTerm type, int n, {bool resultFixes = false}) =>
    undeterminedImplicits(type, n, resultFixes: resultFixes).isNotEmpty;

/// The positions of the parameters [hasUndeterminedImplicit] finds, among the
/// first [n] of [type] (since 0.137.0): the importer's printer names one that
/// comes after an explicit parameter (`LinearEquiv(σ){σ' := σ'}(M, M₂)`).
Set<int> undeterminedImplicits(IrTerm type, int n, {bool resultFixes = false}) {
  final binders = <IrBinder>[];
  var result = type;
  for (; result is IrPi && binders.length < n; result = result.body) {
    binders.add(result.binder);
  }
  // Binder i, seen from binder j's type (j > i), is index j - 1 - i; seen
  // from the result type, n - 1 - i.
  bool mentions(int j, int i) => j == binders.length
      ? _hasRigidLooseBVar(result, j - 1 - i, patternsFix: resultFixes)
      : _hasRigidLooseBVar(
          binders[j].type,
          j - 1 - i,
          patternsFix: resultFixes,
        );
  final determined = {
    for (var j = 0; j < binders.length; j++)
      if (binders[j].info == BinderInfo.explicit) j,
    // The result type, as a determined pseudo-binder after the last.
    if (resultFixes) binders.length,
  };
  var changed = true;
  while (changed) {
    changed = false;
    for (var i = 0; i < binders.length; i++) {
      if (determined.contains(i) || !_isImplicit(binders[i].info)) {
        continue;
      }
      // Fixed by an explicit argument's type, or a fixed implicit's (or
      // the result type, with [resultFixes]).
      for (var j = i + 1; j <= binders.length; j++) {
        if (determined.contains(j) && mentions(j, i)) {
          determined.add(i);
          changed = true;
          break;
        }
      }
    }
  }
  return {
    for (var i = 0; i < binders.length; i++)
      if (_isImplicit(binders[i].info) && !determined.contains(i)) i,
  };
}

/// For each of the first [count] arguments of a value of type [type], read
/// as a function (`∀`, Π, `→`, since 0.79.0 applicable alike), whether its
/// binder is implicit, strict implicit or an instance: one the elaborator
/// fills, as Lean does. Shorter than [count] where [type] is no function.
///
/// Since 0.134.0 through [unfolding] ([unfoldingAsFunction] of a transparent
/// extern and, since 0.135.0, [definitionAsFunction] of a definition; null
/// for any other constant), as the elaborator reads the type: `h:
/// SetPairwiseDisjoint(s, f)` is a `∀ ⦃x⦄: x ∈ s → …`, so Lean's `@h x hx`
/// is `h(hx)`. Since 0.140.0 through an inclusion too ([relationAsFunction],
/// which takes [leanNameOf]): `h: s ⊆ t` is applied as `h(hx)`. Nothing is
/// unfolded past the arguments. For the importer's printer and the Lean code
/// generator, which must agree.
List<bool> hiddenArguments(
  IrTerm type,
  int count,
  IrTerm? Function(ConstRef ref) unfolding, {
  required String? Function(ConstRef ref) leanNameOf,
}) {
  final hidden = <bool>[];
  var t = type;
  while (hidden.length < count) {
    final f = t is IrPi
        ? t
        : propositionAsFunction(t) ??
              relationAsFunction(t, leanNameOf: leanNameOf);
    if (f is IrPi) {
      hidden.add(f.binder.info != BinderInfo.explicit);
      t = f.body;
      continue;
    }
    final (head, args) = appSpine(t);
    final value = head is IrConst ? unfolding(head.ref) : null;
    if (value == null) return hidden;
    // This ends: a recursive extern's unfolding is a `match`, no constant
    // applied, and any other mentions only earlier definitions.
    t = betaReduce(args.fold(value, IrApp.new));
  }
  return hidden;
}

/// What [extern] unfolds to, as a function of its parameters; null when it
/// is opaque. For [hiddenArguments] (since 0.134.0).
IrTerm? unfoldingAsFunction(IrExtern extern) {
  final value = extern.value;
  if (value == null) return null;
  return extern.params.reversed.fold<IrTerm>(
    value,
    (body, p) => IrLam(p.binder, body),
  );
}

/// What [definition] unfolds to, as a function of its parameters; null when
/// the elaborator does not unfold it: recursive or mutual (it unfolds to
/// itself), or its value holds a hole that is no instance, which would match
/// anything ([valueWithInstances], given each constant's type by [typeOf]).
/// For [hiddenArguments] in the importer's printer (since 0.135.0), which has
/// no environment; the generator is given `Environment.definitionUnfolding`,
/// which decides alike.
IrTerm? definitionAsFunction(
  IrDefinition definition,
  IrTerm? Function(ConstRef) typeOf,
) {
  if (definition.recursive || definition.mutual) return null;
  final value = valueWithInstances(definition, typeOf);
  if (value == null) return null;
  return definition.params.reversed.fold<IrTerm>(
    value,
    (body, p) => IrLam(p.binder, body),
  );
}

/// [definition]'s value as it may be unfolded (since 0.147.0): null when it
/// holds a hole that is no constant's instance argument (a type left to
/// infer), which would match anything; one that is, an instance left to
/// Lean's search, does not stop it:
///
/// - of the type of one of the definition's own instance parameters, and of no
///   other, it is that parameter, as search finds it: `Over.mk {T} [x:
///   Category T] …`'s `[Category T]` is `x`;
/// - any other stays a hole, as it is where the value is written out in the
///   definition's place, and in an extern's unfolding.
///
/// Before, no definition with an instance left to search unfolded, which is
/// most of a module of category theory's. [typeOf] gives a constant's type.
IrTerm? valueWithInstances(
  IrDefinition definition,
  IrTerm? Function(ConstRef) typeOf,
) {
  final value = definition.value;
  if (!holdsHole(value)) return value;
  final params = definition.params;

  // The instance parameter of the type [needed], [depth] binders into the
  // value; null when none or several are. Its type is stated among the
  // parameters before it.
  IrTerm? parameterOf(IrTerm needed, int depth) {
    final wanted = withoutConstantLevels(needed);
    IrTerm? found;
    for (var k = 0; k < params.length; k++) {
      if (params[k].kind != ContextKind.instance) continue;
      final outside = params.length - k + depth;
      final type = shiftLooseBVars(params[k].binder.type, outside);
      if (withoutConstantLevels(type) != wanted) continue;
      if (found != null) return null;
      found = IrBVar(outside - 1, params[k].binder.name);
    }
    return found;
  }

  // Set where a hole is met that is no instance argument.
  var infersOther = false;
  late final IrTerm Function(IrTerm, int) fill;
  IrTerm? rewrite(IrTerm t, int depth) {
    if (t is IrHole) {
      infersOther = true;
      return null;
    }
    if (t is! IrApp) return null;
    final (head, args) = appSpine(t);
    // `transformTerm` rebuilds `f a` from `f`, itself an application: a
    // spine is read whole here, and only its parts are left to it.
    IrTerm? type = head is IrConst ? typeOf(head.ref) : null;
    final filled = <IrTerm>[];
    for (final a in args) {
      final pi = type is IrPi ? type : null;
      final isInstance = pi?.binder.info == BinderInfo.instance;
      final argument = a is IrHole && isInstance
          ? parameterOf(pi!.binder.type, depth) ?? a
          : fill(a, depth);
      filled.add(argument);
      type = pi == null ? null : instantiate(pi.body, argument);
    }
    return mkApps(fill(head, depth), filled);
  }

  fill = (t, depth) => transformTerm(t, rewrite, depth);
  final result = fill(value, 0);
  return infersOther ? null : result;
}

/// Whether [term] holds an `IrHole` (an instance left to Lean, a type left
/// to infer). For [valueWithInstances].
bool holdsHole(IrTerm term) => anySubterm(term, (t, _) => t is IrHole);

/// Whether some implicit parameter of the Π type [type] (a constant's) is
/// fixed by its parameter [i] and by no other (since 0.134.0):
/// `FilterNeBot`'s `{α}` by `f: Filter(α)`, not `Tendsto`'s by its first
/// filter, which its function's type gives too. An argument there that does
/// not say its own type (`atTop`) is then ascribed it, by the importer's
/// printer and the Lean code generator. Told by reading parameter [i] as an
/// instance one, which fixes nothing ([hasUndeterminedImplicit]).
bool fixesImplicitAlone(IrTerm type, int i) {
  var count = 0;
  IrTerm withoutParameter(IrTerm t) {
    if (t is! IrPi) return t;
    final own = count++;
    final binder = own == i
        ? IrBinder(t.binder.name, t.binder.type, info: BinderInfo.instance)
        : t.binder;
    return IrPi(binder, withoutParameter(t.body), span: t.span);
  }

  final others = withoutParameter(type);
  return hasUndeterminedImplicit(others, count) &&
      !hasUndeterminedImplicit(type, count);
}

/// Whether [info] is filled by unification: implicit, or (since 0.77.0)
/// strict implicit. For [hasUndeterminedImplicit].
bool _isImplicit(BinderInfo info) =>
    info == BinderInfo.implicit || info == BinderInfo.strictImplicit;

/// Whether [term] mentions the loose bound variable [index] other than as
/// a function applied to arguments (since 0.71.0). Used by
/// [hasUndeterminedImplicit]: such an occurrence fixes nothing. Given
/// `Exists.intro {p : α → Prop} (w : α) (h : p w)`'s `h : a = a` at `w :=
/// a`, `?p a =?= (a = a)` has many solutions (`λ x ↦ x = a`, `λ x ↦ x = x`,
/// `λ x ↦ a = a`), and the one a checker picks need not be Lean's.
///
/// With [patternsFix], an application to distinct variables bound inside
/// [term] (a Miller pattern: `∃ x: p(x)`, `∀ x y: r(x, y)`) does fix it,
/// uniquely, as Lean's unifier solves it (see [hasUndeterminedImplicit]).
bool _hasRigidLooseBVar(IrTerm term, int index, {bool patternsFix = false}) {
  // Every occurrence as a head is the `fn` of exactly one application (the
  // innermost of its spine): rigid ones are the rest.
  var all = 0;
  var applied = 0;
  var pattern = false;
  // The `fn` of the application visited last, which [visitTerm] visits next:
  // an application there is an inner part of a spine, and only a whole spine
  // is checked for a pattern. (Not told by the object alone: terms share
  // their parts.)
  IrTerm? innerNext;
  visitTerm(term, (t, d) {
    final isInner = identical(t, innerNext);
    innerNext = null;
    if (t is IrBVar && t.index == index + d) all++;
    if (t is! IrApp) return;
    final fn = t.fn;
    if (fn is IrBVar && fn.index == index + d) applied++;
    innerNext = fn;
    if (!patternsFix || isInner) return;
    final (head, args) = appSpine(t);
    if (head is! IrBVar || head.index != index + d) return;
    final seen = <int>{};
    // Each argument a distinct variable bound inside [term] (index < d).
    if (args.every((a) => a is IrBVar && a.index < d && seen.add(a.index))) {
      pattern = true;
    }
  });
  return pattern || all > applied;
}

/// Whether [term] has any loose bound variable.
bool hasLooseBVars(IrTerm term) => term.looseBound > 0;

bool containsMVar(IrTerm term) => term.holdsMVar;

bool containsFVar(IrTerm term) => term.holdsFVar;

/// Every constant [term] refers to, including structures named by
/// projections.
Set<ConstRef> referencedConstants(IrTerm term) {
  final refs = <ConstRef>{};
  visitTerm(term, (t, _) {
    if (t is IrConst) refs.add(t.ref);
    if (t is IrProj) refs.add(t.structure);
  });
  return refs;
}

/// The position of [type]'s motive (since 0.82.0): the implicit parameter
/// named `motive`, a family, whose variable heads its result type, as an
/// eliminator's does (`Eq.rec : {α} → {a} → {motive : (b : α) → a = b →
/// Sort u} → motive a rfl → {b} → (t : a = b) → motive b t`, position 2).
/// Null when there is none.
///
/// The name is Lean's for every eliminator (its recursors, `casesOn`,
/// `recOn`, `Eq.ndrec`), and it is what tells one apart: a family heading
/// the result alone does not, since `Function.update`'s `β` (`… → β a`) is
/// fixed by its argument `f : (a : α) → β a`, and is left to inference.
///
/// Neither ProofLang's checker nor Lean's elaborator (outside an
/// `elab_as_elim` use against a known expected type) infers it: the
/// unification problem `?motive b t =?= T` has no unique solution. So the
/// import printer states it by name (`EqRec{motive := m}`) and the Lean
/// generator writes such a constant's every argument (`@Eq.rec α a m …`).
int? motiveParameter(IrTerm type) {
  final binders = <IrBinder>[];
  var t = type;
  while (t is IrPi) {
    binders.add(t.binder);
    t = t.body;
  }
  if (appSpine(t).$1 case IrBVar(:final index)) {
    final position = binders.length - 1 - index;
    if (position < 0) return null;
    final b = binders[position];
    if (b.name == 'motive' &&
        b.type is IrPi &&
        (b.info == BinderInfo.implicit ||
            b.info == BinderInfo.strictImplicit)) {
      return position;
    }
  }
  return null;
}

/// A proposition as the function type it is, under propositions as types
/// (since 0.79.0), where it is applied: `∀ x: α: P` is `(x: α) → P` (its
/// binder kind kept: `∀ ⦃x⦄:` applies as Lean's `⦃x⦄ →`), `∀ x ∈ S: P` is
/// `(x: α) → x ∈ S → P` (Lean's binder predicate), and `p → q` is `(h: p)
/// → q`. Null for anything else. Lean applies each: `Psup(hx, hy)` with
/// `Psup: ∀ ⦃x, y⦄: P(x) → P(y) → …`. Used by the elaborator's calls, the
/// unifier (an implication against a Π), the IR validator's applications
/// and the import printer (a local's implicit arguments).
IrTerm? propositionAsFunction(IrTerm t) => switch (t) {
  IrQuant(kind: IrQuantKind.forall, :final binder, bound: null, :final body) =>
    IrPi(binder, body, span: t.span),
  IrQuant(
    kind: IrQuantKind.forall,
    :final binder,
    bound: final bound?,
    :final body,
  ) =>
    IrPi(
      binder,
      IrBinary(
        IrBinaryOp.implies,
        IrBinary(
          IrBinaryOp.mem,
          const IrBVar(0, 'x'),
          shiftLooseBVars(bound, 1),
        ),
        body,
      ),
      span: t.span,
    ),
  IrBinary(op: IrBinaryOp.implies, :final left, :final right) => IrPi(
    IrBinder('h', left),
    shiftLooseBVars(right, 1),
    span: t.span,
  ),
  _ => null,
};

/// Mathlib's types of subobjects whose `S ≤ T` is `∀ ⦃x⦄, x ∈ S → x ∈ T` by
/// unfolding alone, by Lean name, each checked in Lean (since 0.140.0). Not
/// `UpperSet`, whose order is reversed (`S ≤ T` is `↑T ⊆ ↑S`). For
/// [relationAsFunction].
const _orderedByMembers = {
  'Set',
  'Subsemigroup',
  'AddSubsemigroup',
  'Submonoid',
  'AddSubmonoid',
  'Subgroup',
  'AddSubgroup',
  'Subsemiring',
  'Subring',
  'NonUnitalSubsemiring',
  'NonUnitalSubring',
  'Subfield',
  'Ideal',
  'TwoSidedIdeal',
  'Submodule',
  'SubMulAction',
  'Subalgebra',
  'NonUnitalSubalgebra',
  'StarSubalgebra',
  'IntermediateField',
  'LowerSet',
  'TopologicalSpace.Opens',
  // Since 0.148.0.
  'SubAddAction',
  'TopologicalSpace.Compacts',
  'TopologicalSpace.NonemptyCompacts',
  'TopologicalSpace.Clopens',
  'OpenSubgroup',
  'LieSubalgebra',
  'Sublattice',
};

/// A relation or a negation as the function type Lean unfolds it to where a
/// proof of it is applied (since 0.140.0); null for anything else:
/// - `s ⊆ t` is `⦃x: α⦄ → x ∈ s → x ∈ t`, so `h(hx)` proves `x ∈ t`;
/// - `S ≤ T` is alike at a type of subobjects ordered so
///   ([_orderedByMembers], told by the relation's own type, `IrBinary.at`,
///   and [leanNameOf]);
/// - `¬p`, `a ∉ s` and `a ≠ b` are `(h: p) → False`.
///
/// The element's type is a hole: a relation does not state it, and the proof
/// given tells the element. Apart from [propositionAsFunction], which reads
/// what is a function type in Lean as it stands and which the unifier uses.
/// For the elaborator's calls, the IR validator's applications and
/// [hiddenArguments].
IrTerm? relationAsFunction(
  IrTerm t, {
  required String? Function(ConstRef ref) leanNameOf,
}) {
  IrTerm refutes(IrTerm p) =>
      IrPi(IrBinder('h', p), const IrBoolProp(false), span: t.span);
  IrTerm inclusion(IrTerm s, IrTerm u) {
    IrTerm member(IrTerm collection) => IrBinary(
      IrBinaryOp.mem,
      const IrBVar(0, 'x'),
      shiftLooseBVars(collection, 1),
    );
    return IrPi(
      const IrBinder('x', IrHole(), info: BinderInfo.strictImplicit),
      IrBinary(IrBinaryOp.implies, member(s), member(u)),
      span: t.span,
    );
  }

  switch (t) {
    case IrUnary(op: IrUnaryOp.not, :final operand):
      return refutes(operand);
    case IrBinary(op: IrBinaryOp.notMem, :final left, :final right):
      return refutes(IrBinary(IrBinaryOp.mem, left, right));
    case IrBinary(op: IrBinaryOp.ne, :final left, :final right):
      return refutes(IrBinary(IrBinaryOp.eq, left, right));
    case IrBinary(op: IrBinaryOp.subset, :final left, :final right):
      return inclusion(left, right);
    case IrBinary(op: IrBinaryOp.le, :final left, :final right, at: final at?):
      final (head, _) = appSpine(at);
      return head is IrConst && _orderedByMembers.contains(leanNameOf(head.ref))
          ? inclusion(left, right)
          : null;
    default:
      return null;
  }
}

/// Splits an application spine `f a b c` into `f` and `[a, b, c]`.
(IrTerm head, List<IrTerm> args) appSpine(IrTerm term) {
  final args = <IrTerm>[];
  var t = term;
  while (t is IrApp) {
    args.add(t.arg);
    t = t.fn;
  }
  return (t, args.reversed.toList());
}

/// What a projection extern projects (`extern … projects field N of Ctor`,
/// since 0.85.0): its structure's constructor, the structure's parameter
/// count (the extern's parameters but its last, the structure value), and
/// the field's index among the constructor's fields, from 0.
typedef ProjectionInfo = ({ConstRef constructor, int params, int field});

/// A constant's [ProjectionInfo], or null when it is no projection extern.
/// Supplied from the environment (`Environment.projection`), or by the
/// importer from Lean's projection functions.
typedef ProjectionLookup = ProjectionInfo? Function(ConstRef ref);

/// [t]'s field when [t] is a projection extern ([projectionOf]) applied to
/// its structure's parameters and to its constructor (`PLiftDown(α,
/// PLiftUp(α', x))` is `x`), the arguments after the structure value
/// applied to it; null otherwise. Lean reduces it so at any transparency
/// (a projection function is reducible, and the kernel's projection of a
/// constructor is its field). The structure value is read through
/// [whnf] when given (the unifier's, which resolves metavariables and
/// β-reduces), as it is otherwise.
///
/// The constructor's own structure parameters (`α'`) are not compared with
/// the projection's (`α`): the term is well typed, so they agree.
///
/// Since 0.100.0 a structure value that is itself a projection of a
/// constructor is reduced first, as often as it is one, as Lean's
/// `whnfCore` reduces it: `SigmaFst(SigmaSnd(SigmaMk(a, SigmaMk(b, c))))`
/// is `b` (`Equiv.sigmaSigmaSubtypeEq_symm_apply`'s `rfl`, typed at the
/// redex where `… = b` is expected). Each step strips a constructor from
/// the term, so it ends.
///
/// For the unifier (since 0.85.0, a reduction it tries once structural
/// unification fails) and the semantic hash (which hashes the field in its
/// place, as a Lean term may keep the redex where an elaboration solves
/// the field: `PLiftUp`'s implicit type `β(PLiftDown(PLiftUp(a.1)))`
/// against `β(a.1)`).
IrTerm? projectionReduct(
  IrTerm t,
  ProjectionLookup projectionOf, {
  IrTerm Function(IrTerm)? whnf,
}) {
  final (head, args) = appSpine(t);
  if (head is! IrConst) return null;
  final p = projectionOf(head.ref);
  if (p == null || args.length <= p.params) return null;
  IrTerm read(IrTerm u) => whnf == null ? u : whnf(u);
  var major = read(args[p.params]);
  // A projection of a constructor as the structure value: its field.
  while (true) {
    final inner = projectionReduct(major, projectionOf, whnf: whnf);
    if (inner == null) break;
    major = read(inner);
  }
  final (ctor, ctorArgs) = appSpine(major);
  if (ctor is! IrConst || ctor.ref != p.constructor) return null;
  final at = p.params + p.field;
  if (at >= ctorArgs.length) return null;
  var reduct = ctorArgs[at];
  for (final a in args.skip(p.params + 1)) {
    reduct = IrApp.indexed(reduct, a, span: t.span);
  }
  return reduct;
}

/// The body of the first arm of [m] whose patterns match its scrutinees
/// (since 0.88.0), its pattern variables instantiated; null when that arm
/// cannot be decided: a scrutinee neither a numeral nor `t + c` where an
/// earlier or this arm's pattern needs one (`k + 1` against a variable
/// `n`), or a pattern other than a variable, a numeral or `p + c` at ℕ
/// (constructor patterns are not reduced yet). Lean's ι-reduction of the
/// match at those patterns, which its unifier performs too.
///
/// [isNat] tells ℕ's type (literal patterns of another type do not reduce
/// here); [whnf], if given, reads each scrutinee first. Used by the
/// unifier to unfold a recursive transparent extern (`Nat.iterate f 0 a`
/// as `a`) only where its match reduces.
IrTerm? matchReduct(
  IrMatch m, {
  required bool Function(IrTerm type) isNat,
  IrTerm Function(IrTerm)? whnf,
}) {
  IrTerm read(IrTerm t) => whnf == null ? t : whnf(t);

  // A scrutinee as `base + offset`, base null for a numeral.
  (IrTerm?, BigInt) decompose(IrTerm s) {
    final x = read(s);
    if (x case IrNatLit(:final value, :final type) when isNat(type)) {
      return (null, value);
    }
    if (x case IrBinary(op: IrBinaryOp.add, :final left, :final right)) {
      if (read(right) case IrNatLit(:final value, :final type)
          when isNat(type)) {
        final (base, offset) = decompose(left);
        return (base, offset + value);
      }
    }
    return (x, BigInt.zero);
  }

  arms:
  for (final arm in m.arms) {
    final n = arm.vars.length;
    final bound = List<IrTerm?>.filled(n, null);
    // True: matches; false: does not; null: undecided (stuck).
    bool? matches(IrTerm pattern, IrTerm scrutinee) {
      switch (pattern) {
        case IrBVar(:final index) when index < n:
          bound[n - 1 - index] = scrutinee;
          return true;
        case IrNatLit(:final value, :final type) when isNat(type):
          final (base, offset) = decompose(scrutinee);
          if (base == null) return offset == value;
          // `t + 2` is never 1, but may be 2.
          return offset > value ? false : null;
        case IrBinary(
              op: IrBinaryOp.add,
              :final left,
              right: IrNatLit(value: final c, :final type),
            )
            when isNat(type):
          final (base, offset) = decompose(scrutinee);
          if (offset < c) return base == null ? false : null;
          final rest = offset - c;
          final IrTerm remainder = base == null
              ? IrNatLit(rest, type)
              : rest == BigInt.zero
              ? base
              : IrBinary(IrBinaryOp.add, base, IrNatLit(rest, type));
          return matches(left, remainder);
        default:
          return null;
      }
    }

    for (var i = 0; i < arm.patterns.length; i++) {
      final r = matches(arm.patterns[i], m.scrutinees[i]);
      if (r == null) return null;
      if (!r) continue arms;
    }
    if (bound.contains(null)) return null;
    // The pattern variables' values may be open: matched under a binder.
    return instantiateTelescope(arm.body, bound.cast<IrTerm>());
  }
  return null;
}

/// `(x₁ : T₁) → … → body` from a telescope (instance entries become
/// instance-implicit binders). In the IR layer (since 0.90.0; in the
/// environment before) so the elaborator and the importer close an
/// extern's type alike, which `Prelude.identityOfExtern` compares.
IrTerm closePi(List<IrContextEntry> entries, IrTerm body) {
  var result = body;
  for (final e in entries.reversed) {
    final info = e.kind == ContextKind.instance
        ? BinderInfo.instance
        : e.binder.info;
    result = IrPi(IrBinder(e.binder.name, e.binder.type, info: info), result);
  }
  return result;
}

/// Builds `head a₁ … aₙ`.
IrTerm mkApps(IrTerm head, Iterable<IrTerm> args) {
  var t = head;
  for (final a in args) {
    t = IrApp.indexed(t, a);
  }
  return t;
}
