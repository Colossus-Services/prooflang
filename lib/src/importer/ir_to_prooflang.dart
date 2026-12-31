// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:collection';

import 'package:collection/collection.dart';

import '../ast/ast.dart';
import '../ast/ast_printer.dart';
import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_same.dart';
import '../ir/ir_term.dart';
import '../ir/recorded_answers.dart';
import '../source/source_file.dart';
import '../std/prelude.dart';
import '../syntax/lexer.dart';
import 'lean_to_ir.dart';

/// Thrown for IR that has no faithful ProofLang spelling.
final class UnprintableIrError extends Error {
  final String message;

  UnprintableIrError(this.message);

  @override
  String toString() => 'UnprintableIrError: $message';
}

/// Prints an [ImportedModule] as ProofLang source: IR → AST → the canonical
/// [AstPrinter], so the output is always valid ProofLang.
///
/// Readability rewrites are applied only where they keep the meaning — and
/// hence the semantic hash — identical (the import command re-elaborates the
/// output and checks):
/// - `∀ x: α, x ∈ S → P` ⇒ `∀ x ∈ S: P`, `∃ x: α, x ∈ S ∧ P` ⇒ `∃ x ∈ S: P`;
/// - `∀ x: α, x > e → P` ⇒ `∀ x > e: P` (and `∃ … ∧`), only when `e` has
///   type `α` (a relation binder takes its bound's type), with `e ≤ x` read
///   as `x ≥ e` — equal in the canonical form;
/// - number types are bound with `∈` (`n ∈ ℕ`), other types with `:`.
final class ImportPrinter {
  /// A synthetic source for AST spans (the printer ignores spans).
  static final SourceFile _origin = SourceFile('<import>', '');
  static final SourceSpan _s = _origin.span(0, 0);

  /// What this printer printed before, to print again only what comes out
  /// otherwise; null to keep nothing.
  final PrintedDeclarations? printed;

  const ImportPrinter({this.printed});

  /// The most characters a declaration may take (since 0.152.0). Naming every
  /// implicit argument repeats terms inside each other, and a few statements
  /// about isomorphisms of Mathlib's grow to millions of characters
  /// (`PreOneHypercover.isoMk_aux`), which nobody reads and Lean takes longer
  /// than its time limit over. For [unprintable].
  static const maxDeclarationLength = 1000000;

  /// The declarations of [m] that have no ProofLang spelling, or one longer
  /// than [maxDeclarationLength], by name, each
  /// with why ([UnprintableIrError.message]): each is printed on its own,
  /// as [print] would. A bulk import drops them, and what depends on them,
  /// instead of writing nothing (since 0.61.0). What belongs to the module
  /// rather than to one declaration (its name, its Lean imports) is not
  /// tried: no drop would help, so [print] still stops the import there.
  Map<String, String> unprintable(ImportedModule m) {
    final facts = _ModuleFacts(m, printed?._recorder);
    final found = <String, String>{};
    for (final d in <IrDecl>[...m.externs, ...m.definitions, ...m.theorems]) {
      switch (_printed(d, facts)) {
        case _Printed(:final unprintable?):
          found[d.ref.name] = unprintable;
        case _Printed(:final statedLength)
            when statedLength > maxDeclarationLength:
          found[d.ref.name] =
              'it would take over $maxDeclarationLength characters';
      }
    }
    return found;
  }

  /// Each of [m]'s declarations as [print] writes it, a theorem with its proof,
  /// by name and in the order written (since 0.156.0).
  Map<String, String> declarationTexts(ImportedModule m) {
    final facts = _ModuleFacts(m, printed?._recorder);
    return {
      for (final d in [...declarationOrder(m), ...m.theorems])
        d.ref.name: _printed(d, facts).textOrThrow,
    };
  }

  /// [d] printed, as [printed] has it or anew. For [unprintable] and
  /// [declarationTexts].
  _Printed _printed(IrDecl d, _ModuleFacts facts) {
    final isStated = facts.module.statedImplicits.containsKey(d.ref.name);
    final stated = facts.module.statedImplicits[d.ref.name];
    if (printed?._find(d, facts, isStated: isStated, stated: stated)
        case final before?) {
      return before;
    }
    facts.recorder?.begin();
    String? text;
    String? unprintable;
    var statedLength = 0;
    try {
      // First, as its proof only cites the Lean theorem but may have no
      // spelling.
      final proof = d is IrTheorem
          ? '\n${const AstPrinter().printDeclaration(_proof(d))}'
          : '';
      final scope = facts.scopeOf(d);
      final statement = const AstPrinter().printDeclaration(switch (d) {
        IrExtern() => _extern(d, scope),
        IrDefinition() => _definition(d, scope),
        IrTheorem() => _theorem(d, scope),
        _ => throw StateError('no declaration of an import: ${d.ref}'),
      });
      statedLength = statement.length;
      text = '$statement$proof';
    } on UnprintableIrError catch (e) {
      unprintable = e.message;
    }
    final now = _Printed(
      d,
      text: text,
      unprintable: unprintable,
      statedLength: statedLength,
      isStated: isStated,
      stated: stated,
      answers: facts.recorder?.end() ?? const [],
    );
    printed?._keep(now);
    return now;
  }

  /// What each extern mentions ([_mentionsOf]), for as long as it is in use: an
  /// import is put in order at every check, and most of its externs are the
  /// same objects as at the last (since 0.156.0).
  static final Expando<Set<ConstRef>> _mentionsCache = Expando();

  /// The constants [e] mentions, its projection clause's constructor (since
  /// 0.85.0) included. For [declarationOrder].
  static Set<ConstRef> _mentionsOf(IrExtern e) => _mentionsCache[e] ??= {
    for (final p in e.params) ...referencedConstants(p.binder.type),
    ...referencedConstants(e.type),
    if (e.value case final v?) ...referencedConstants(v),
    ?e.projection?.constructor,
  };

  /// [m]'s externs and definitions in the order [print] declares them
  /// (since 0.84.0): the definitions in their own order, each extern as
  /// early as the module's declarations it mentions allow. Before, every
  /// extern came first, so none could mention an imported definition (a
  /// rejected definition kept as an extern, `Relation.SymmGen.decidableRel :
  /// DecidableRel (SymmGen r)`). No extern goes inside a mutual group,
  /// whose members are declared together.
  static List<IrDecl> declarationOrder(ImportedModule m) {
    final own = {
      for (final e in m.externs) e.ref,
      for (final d in m.definitions) d.ref,
    };
    // The module's own declarations each extern mentions.
    Set<ConstRef> needs(IrExtern e) =>
        _mentionsOf(e).where((r) => r != e.ref && own.contains(r)).toSet();

    // Kahn's algorithm, linear in the mentions: each extern's count of
    // needs not declared yet, and the externs waiting on each declaration.
    final unmet = <IrExtern, int>{};
    final waiting = <ConstRef, List<IrExtern>>{};
    final ready = ListQueue<IrExtern>();
    for (final e in m.externs) {
      final n = needs(e);
      unmet[e] = n.length;
      for (final r in n) {
        (waiting[r] ??= []).add(e);
      }
      // In the module's order, those needing nothing.
      if (n.isEmpty) ready.add(e);
    }

    final order = <IrDecl>[];
    final declaredExterns = <IrExtern>{};
    void declare(IrDecl d) {
      order.add(d);
      for (final w in waiting[d.ref] ?? const <IrExtern>[]) {
        final left = unmet[w]! - 1;
        unmet[w] = left;
        if (left == 0) ready.add(w);
      }
    }

    // The externs whose needs are all declared, as they become so.
    void declareReady() {
      while (ready.isNotEmpty) {
        final e = ready.removeFirst();
        declaredExterns.add(e);
        declare(e);
      }
    }

    declareReady();
    final defs = m.definitions;
    for (var i = 0; i < defs.length; i++) {
      declare(defs[i]);
      final group = defs[i].mutualGroup;
      final groupContinues =
          group != null &&
          i + 1 < defs.length &&
          defs[i + 1].mutualGroup == group;
      if (!groupContinues) declareReady();
    }
    // An extern mentioning what is never declared: last, in the module's
    // order, as the checker will then report.
    order.addAll(m.externs.where((e) => !declaredExterns.contains(e)));
    return order;
  }

  /// The ProofLang source of [m], headed by [comment] lines.
  String print(ImportedModule m, {List<String> comment = const []}) {
    final facts = _ModuleFacts(m, printed?._recorder);
    final heading = AstModule(
      _s,
      header: ModuleHeader(_s, _qualified(m.module)),
      imports: [
        for (final l in m.leanImports)
          ImportDecl(_s, _qualified(l), isLean: true),
      ],
      declarations: const [],
    );
    return [
      for (final c in comment) '-- $c',
      if (comment.isNotEmpty) '',
      const AstPrinter().printModule(heading),
      for (final d in [...declarationOrder(m), ...m.theorems])
        _printed(d, facts).textOrThrow,
    ].join('\n');
  }

  /// An extern's Lean name: dotted identifiers, or (since 0.64.0) quoted
  /// when a part is no ProofLang identifier (`"Bool.true"`). A name with a
  /// part Lean source cannot write ([isLeanNamePart]) has none (the
  /// importer refuses such a constant before). For [_extern].
  static QualifiedName _leanName(String dotted) {
    final parts = dotted.split('.');
    if (!parts.every(isLeanNamePart)) {
      throw UnprintableIrError("'$dotted' is not a Lean name ProofLang spells");
    }
    return QualifiedName(_s, [
      for (final p in parts) Identifier(_s, p),
    ], quoted: !parts.every(isProofLangIdentifier));
  }

  static QualifiedName _qualified(String dotted) {
    final parts = dotted.split('.');
    for (final p in parts) {
      if (!isProofLangIdentifier(p)) {
        throw UnprintableIrError("'$dotted' is not a ProofLang name");
      }
    }
    return QualifiedName(_s, [for (final p in parts) Identifier(_s, p)]);
  }

  static Identifier _id(String name) => Identifier(_s, name);

  /// `(x₁ : T₁) → … → body`, keeping each binder's implicitness (only the
  /// binder infos are read, to count leading implicit parameters). As in
  /// the elaborator's `closePi`, an instance entry is an instance binder:
  /// its binder info stays explicit, only its kind marks it.
  static IrTerm _pi(List<IrContextEntry> params, IrTerm body) {
    var t = body;
    for (final p in params.reversed) {
      final info = p.kind == ContextKind.instance
          ? BinderInfo.instance
          : p.binder.info;
      t = IrPi(IrBinder(p.binder.name, p.binder.type, info: info), t);
    }
    return t;
  }

  /// `extern name(params) → T = Lean.Name from Module`, and `unfolds to
  /// body` when it is transparent (since 0.65.0): the body is under the
  /// parameters, as the type is.
  ExternDecl _extern(IrExtern e, _Scope scope) {
    // In order: the parameters enter [scope], and only the unfolding may
    // leave a proof out.
    final params = e.params.isEmpty ? null : _params(e.params, scope);
    final type = _expr(e.type, scope);
    scope.leavesProofs = true;
    final unfolding = e.value == null ? null : _expr(e.value!, scope);
    return ExternDecl(
      _s,
      _id(e.ref.name),
      levelParams: e.levelParams.isEmpty
          ? null
          : [for (final u in e.levelParams) _id(u)],
      params: params,
      type: type,
      leanName: _leanName(e.leanName),
      leanModule: e.leanModule == null ? null : _qualified(e.leanModule!),
      isClass: e.isClass,
      unfolding: unfolding,
      // `projects field N of Ctor` (since 0.85.0): fields count from 1.
      projectedField: e.projection == null ? null : e.projection!.field + 1,
      projectedConstructor: e.projection == null
          ? null
          : _id(e.projection!.constructor.name),
    );
  }

  /// `definition name(params) → T: body` (the value converted from Lean's).
  DefinitionDecl _definition(IrDefinition d, _Scope scope) {
    final params = _params(d.params, scope);
    return DefinitionDecl(
      _s,
      _id(d.ref.name),
      params: params.isEmpty ? null : params,
      resultType: _expr(d.type, scope),
      body: _expr(d.value, scope),
    );
  }

  TheoremDecl _theorem(IrTheorem t, _Scope scope) {
    final params = _params(t.context, scope);
    return TheoremDecl(
      _s,
      _id(t.ref.name),
      params: params.isEmpty ? null : params,
      statement: _expr(t.statement, scope),
    );
  }

  ProofDecl _proof(IrTheorem t) =>
      ProofDecl(_s, _id(t.ref.name), switch (t.proof) {
        IrTacticProof(:final text) => TacticStep(
          _s,
          text,
          inline: !text.contains('\n'),
          textSpan: _s,
        ),
        IrStrategyProof(:final name) => StrategyStep(_s, _id(name)),
        // Imports always cite the original Lean theorem (a tactic proof).
        IrStructuredProof() ||
        IrCalcProof() ||
        IrCasesProof() ||
        IrSplitProof() ||
        IrInductionProof() ||
        IrStrongInductionProof() ||
        IrShapeCasesProof() ||
        IrStructuralInductionProof() ||
        IrMutualInductionProof() => throw UnprintableIrError(
          'imported theorem with a structured proof',
        ),
        null => throw UnprintableIrError('imported theorem without a proof'),
      });

  /// A telescope as parameters, pushing each onto [scope] (a telescope's
  /// later entries see the earlier ones).
  ///
  /// A non-instance entry whose type is a class (an extern's explicit
  /// `(s : Setoid α)`, since 0.77.0) is printed explicit, `(s:
  /// Setoid(α))`: bare, it would read back as an instance.
  List<Binder> _params(List<IrContextEntry> entries, _Scope scope) => [
    for (final e in entries)
      _binder(
        e.binder.name,
        e.binder.type,
        scope,
        implicit: e.binder.info == BinderInfo.implicit,
        explicit:
            e.kind != ContextKind.instance &&
            e.binder.info == BinderInfo.explicit &&
            _isClassType(e.binder.type, scope),
      ),
  ];

  /// Whether [type] is a class (applied), or a family of one (`(i: ι) →
  /// C(α(i))`), as the elaborator reads a binder of it as an instance: a
  /// prelude class or an `extern class` of the module. For [_params], and
  /// (since 0.94.0) [_quantifier]'s `∀ (h: C):`.
  static bool _isClassType(IrTerm type, _Scope scope) {
    var t = type;
    while (true) {
      if (t is IrPi) {
        t = t.body;
      } else if (t case IrQuant(kind: IrQuantKind.forall, bound: null)) {
        t = t.body;
      } else if (t case IrBinary(op: IrBinaryOp.implies, :final right)) {
        t = right;
      } else {
        break;
      }
    }
    final (head, _) = appSpine(t);
    return head is IrConst &&
        (Prelude.byRef(head.ref)?.kind == StdKind.typeClass ||
            scope.isClass(head.ref));
  }

  /// One binder, pushed onto [scope]: `n ∈ ℕ` for number types, `x: T`
  /// otherwise, `{α: T}` if [implicit] (`⦃α: T⦄` if [strict] too, since
  /// 0.144.0), `(s: T)` if [explicit] (since 0.77.0). The type is printed in
  /// the scope *before* the push.
  Binder _binder(
    String name,
    IrTerm type,
    _Scope scope, {
    bool implicit = false,
    bool strict = false,
    bool explicit = false,
  }) {
    final domain = _expr(type, scope);
    final names = [_id(scope.push(name, type))];
    if (implicit) {
      return Binder(
        _s,
        names,
        BinderKind.typed,
        domain,
        implicit: true,
        strict: strict,
      );
    }
    if (explicit) {
      return Binder(_s, names, BinderKind.typed, domain, explicit: true);
    }
    final kind = _isNumberType(type) ? BinderKind.membership : BinderKind.typed;
    return Binder(_s, names, kind, domain);
  }

  /// [call] (the printed application of [head] to [args]) with its type
  /// ascribed, `(call: T)`, when an implicit parameter of the extern (or,
  /// since 0.69.0, the module definition: `symm` used bare) [head] is
  /// mentioned by no explicit, non-instance parameter's type (since
  /// 0.63.0): `DFunLike.coe {F α β} [self :
  /// DFunLike F α β] (a : F)`, a coercion `⇑e`, whose `α` and `β` only
  /// instance search finds (Lean's `outParam`s), which ProofLang's
  /// elaborator does not run. The type — the extern's at [args], the
  /// arguments the IR keeps — gives them to unification instead; Lean's
  /// own elaboration is unchanged (the ascription is the term's type).
  /// Null when no ascription is needed, the type is not that of a value
  /// the application's arguments fix (some argument is a hole), or it has
  /// no ProofLang spelling. For [_expr]'s applications: a call, and an
  /// application to implicit arguments only (printed as its head).
  ///
  /// [named] are the positions of the implicit arguments [call] gives by name
  /// (since 0.137.0, [_unfixedAfterExplicit]), fixed as explicit ones are.
  Expr? _ascribed(
    Expr call,
    IrTerm head,
    List<IrTerm> args,
    _Scope scope, {
    Set<int> named = const {},
  }) {
    if (head is! IrConst) return null;
    final declared = _typeForImplicits(head, scope);
    if (declared == null) return null;
    // A stated instance (`f{i}`, since 0.75.0) fixes the implicits its
    // type mentions, as an explicit argument does: `PreorderToLE{x}`'s
    // `α`, from `x: Preorder(α)`.
    final type = _statedAsExplicit(declared, args, named: named);
    if (!hasUndeterminedImplicit(type, args.length)) return null;
    var t = type;
    for (final a in args) {
      // A result family at its argument (`β(a')` at `β := λ _ ↦ γ → δ`)
      // is a function's type when the call is applied further (since
      // 0.69.0: `⇑(conj e) f x`).
      if (t is! IrPi) t = betaReduce(t);
      if (t is! IrPi) return null;
      // A hole is an instance left to Lean: at an instance parameter, or
      // (since 0.104.0) at a class-typed implicit the importer leaves to
      // Lean as one (`InfHomClass.map_inf`'s `{Min α}`).
      if (a is IrHole &&
          t.binder.info != BinderInfo.instance &&
          !_isClassTyped(t.binder.type, scope)) {
        return null;
      }
      t = instantiate(t.body, a);
    }
    // Its bound variables are the scope's, as the arguments' are. Reduced
    // first (since 0.69.0): a constant family at an argument (`(λ _ ↦ δ)
    // (⇑e x)`) drops it, and with it the holes the argument holds (its
    // instance), which the type itself does not mention.
    t = betaReduce(t);
    if (_mentionsHole(t)) return null;
    try {
      return AscriptionExpr(_s, call, _expr(t, scope));
    } on UnprintableIrError {
      // The bare call, as before 0.63.0 (the self-check judges it).
      return null;
    }
  }

  /// The implicit arguments [args] gives [ref], by name (`uniqueElim{ι :=
  /// α, α := β}`, since 0.86.0), when [ref] is applied to implicit and
  /// instance arguments only (since 0.104.0 also with explicit ones,
  /// `PiEvalLatticeHom{α := α}(i)`) and some implicit one is fixed by
  /// nothing (as [_ascribed] tells), for [_expr] to state where [_ascribed] could
  /// not: its type at [args] holds a hole (an instance left to Lean,
  /// `default`'s at `uniqueElim`'s `α(default)`). Unification would then
  /// solve them from the expected type, which may itself depend on
  /// instances left to Lean (`⇑(piUnique β).symm`): nothing fixes them,
  /// and the statement read back means something else. Each implicit
  /// (not instance) parameter with a value is named; empty when none is,
  /// none is needed, two parameters share a name, or a value has no
  /// ProofLang spelling (the bare constant, as before; the self-check
  /// judges it).
  List<NamedArgument> _namedImplicits(
    ConstRef ref,
    List<IrTerm> args,
    _Scope scope,
  ) {
    final declared = _typeForImplicits(IrConst(ref), scope);
    if (declared == null) return const [];
    final type = _statedAsExplicit(declared, args);
    if (!hasUndeterminedImplicit(type, args.length)) return const [];
    final named = <NamedArgument>[];
    final names = <String>{};
    var t = declared;
    var afterExplicit = false;
    for (final a in args) {
      if (t is! IrPi) return const [];
      final b = t.binder;
      // A name given twice could not tell its parameters apart.
      if (!names.add(b.name)) return const [];
      if (b.info == BinderInfo.explicit) afterExplicit = true;
      if (b.info != BinderInfo.explicit &&
          b.info != BinderInfo.instance &&
          a is! IrHole) {
        // Braces name only the implicits before the first explicit
        // parameter (`OrderHomConst(α){β}` could not say its `β`).
        if (afterExplicit) return const [];
        try {
          named.add(NamedArgument(_s, _id(b.name), _expr(a, scope)));
        } on UnprintableIrError {
          return const [];
        }
      }
      t = t.body;
    }
    return named;
  }

  /// The type that tells which implicit arguments of [head] its explicit ones
  /// leave open: a declared constant's at this use, or a big operator's (since 0.132.0:
  /// `finsetSum(s)` without its function does not tell what it sums). The
  /// prelude's other entries are written bare, as before. For [_ascribed]
  /// and [_namedImplicits].
  static IrTerm? _typeForImplicits(IrConst head, _Scope scope) =>
      scope.typeAtUse(head) ??
      (Prelude.isBigOperator(head.ref) ? Prelude.byRef(head.ref)!.type : null);

  /// Whether [type] is a class applied (an extern class's, or the
  /// prelude's): a parameter of it is one whose hole the importer leaves
  /// to Lean (since 0.104.0). For [_ascribed].
  static bool _isClassTyped(IrTerm type, _Scope scope) {
    final (head, _) = appSpine(type);
    return head is IrConst &&
        (scope.isClass(head.ref) ||
            Prelude.byRef(head.ref)?.kind == StdKind.typeClass);
  }

  /// The positions of the implicit [args] of [ref] that neither its other
  /// arguments nor its result type fix and that come after an explicit one
  /// (since 0.137.0): `σ'` of `LinearEquiv(σ){σ' := σ'}(M, M₂)`, which only
  /// an instance's class relates to `σ`. No ascription tells one, so
  /// [_segmented] gives it by name, or the statement read back would leave it
  /// to Lean. Empty when two parameters share a name, which could not tell
  /// them apart. For [_expr]'s applications.
  static Set<int> _unfixedAfterExplicit(
    ConstRef ref,
    List<IrTerm> args,
    _Scope scope,
  ) {
    final declared = scope.declaredType(ref);
    // An eliminator's application states its motive another way ([_motive]).
    if (declared == null || _motiveOf(ref, scope) != null) return const {};
    final unfixed = undeterminedImplicits(
      _statedAsExplicit(declared, args),
      args.length,
      resultFixes: true,
    );
    if (unfixed.isEmpty) return const {};
    final names = <String>{};
    final positions = <int>{};
    var explicitSeen = false;
    var t = declared;
    for (var i = 0; i < args.length && t is IrPi; i++) {
      if (!names.add(t.binder.name)) return const {};
      if (t.binder.info == BinderInfo.explicit) explicitSeen = true;
      if (explicitSeen && unfixed.contains(i) && args[i] is! IrHole) {
        positions.add(i);
      }
      t = t.body;
    }
    return positions;
  }

  /// The positions of the implicit [args] of [ref] to give by name: every one
  /// with a value where the declaration names [ref]'s
  /// ([_Scope.namesImplicits], since 0.140.0), else those nothing fixes
  /// ([_unfixedAfterExplicit]). As there, none of an eliminator's or of a
  /// constant's with two parameters of one name. For [_expr]'s applications.
  static Set<int> _implicitsToName(
    ConstRef ref,
    List<IrTerm> args,
    _Scope scope,
  ) {
    final declared = scope.declaredType(ref);
    if (declared == null || !scope.namesImplicits(ref)) {
      return _unfixedAfterExplicit(ref, args, scope);
    }
    if (_motiveOf(ref, scope) case final motive?) {
      return _untoldByMotive(declared, motive, args);
    }
    final names = <String>{};
    final positions = <int>{};
    var t = declared;
    for (var i = 0; i < args.length && t is IrPi; i++) {
      if (!names.add(t.binder.name)) return const {};
      final info = t.binder.info;
      if ((info == BinderInfo.implicit || info == BinderInfo.strictImplicit) &&
          args[i] is! IrHole) {
        positions.add(i);
      }
      t = t.body;
    }
    return positions;
  }

  /// The positions of the implicit [args] of an eliminator of type [declared]
  /// that its first explicit argument is stated at, and its motive (at
  /// [motive]) does not tell (since 0.150.0): `a` of `Eq.ndrec {α} {a} {motive
  /// : α → Sort u} (m : motive a) {b} (h : a = b)`. `m` is read before `h`,
  /// so at `motive ?a`, which no type of `m`'s meets. `Eq.rec`'s motive has
  /// `a` in its own type. Empty when two parameters share a name. For
  /// [_implicitsToName].
  static Set<int> _untoldByMotive(
    IrTerm declared,
    int motive,
    List<IrTerm> args,
  ) {
    final binders = <IrBinder>[];
    var t = declared;
    while (t is IrPi && binders.length < args.length) {
      binders.add(t.binder);
      t = t.body;
    }
    if ({for (final b in binders) b.name}.length != binders.length) {
      return const {};
    }
    final first = binders.indexWhere((b) => b.info == BinderInfo.explicit);
    if (first < 0 || motive >= binders.length) return const {};
    // Whether the type of binder [of] mentions the earlier binder [i].
    bool mentions(int of, int i) =>
        i < of && hasLooseBVar(binders[of].type, of - 1 - i);
    return {
      for (var i = 0; i < first; i++)
        if (i != motive &&
            binders[i].info != BinderInfo.instance &&
            args[i] is! IrHole &&
            mentions(first, i) &&
            !mentions(motive, i))
          i,
    };
  }

  /// [type] with the instance binders [args] give a value (not a hole), and
  /// the binders at the positions [named], made explicit: what fixes the
  /// implicits for [hasUndeterminedImplicit] when the instances are stated.
  /// For [_ascribed] and [_unfixedAfterExplicit].
  static IrTerm _statedAsExplicit(
    IrTerm type,
    List<IrTerm> args, {
    Set<int> named = const {},
  }) {
    if (args.isEmpty || type is! IrPi) return type;
    final binder = type.binder;
    final body = _statedAsExplicit(
      type.body,
      args.sublist(1),
      named: {
        for (final i in named)
          if (i > 0) i - 1,
      },
    );
    final stated =
        named.contains(0) ||
        binder.info == BinderInfo.instance && args.first is! IrHole;
    return IrPi(
      stated ? IrBinder(binder.name, binder.type) : binder,
      body,
      span: type.span,
    );
  }

  /// The number of parameters of [declared], a constant's declared type,
  /// when every one is implicit or an instance and its result is one of
  /// them that [args] gives a function type (`Bot.bot : {α} → [Bot α] →
  /// α` at `α := ∀ i, β i`: 2); null when it has an explicit parameter,
  /// none is known, or its result is another type (a `Set α`, which only
  /// unfolds to a function: as one call, as before). For [_expr]'s
  /// application of such a constant past its parameters (since 0.120.0).
  static int? _implicitOnlyArity(IrTerm? declared, List<IrTerm> args) {
    if (declared == null) return null;
    var count = 0;
    var t = declared;
    while (t is IrPi) {
      if (t.binder.info == BinderInfo.explicit) return null;
      count++;
      t = t.body;
    }
    // The result, a parameter by its de Bruijn index from the last one.
    if (t is! IrBVar || t.index >= count || args.length <= count) return null;
    final given = args[count - 1 - t.index];
    return given is IrPi ? count : null;
  }

  /// Whether [t] holds a hole (`_`). For [_ascribed].
  static bool _mentionsHole(IrTerm t) {
    var found = false;
    visitTerm(t, (x, _) {
      if (x is IrHole) found = true;
    });
    return found;
  }

  static bool _isNumberType(IrTerm t) =>
      t is IrConst && Prelude.byRef(t.ref)?.numericRank != null;

  /// The type of [term], a coercion's operand (since 0.108.0), as far as
  /// its form tells it: a bound variable's declared type ([_Scope.typeOf]),
  /// a numeral's own, an arithmetic operation's left operand's (its
  /// operands share one type), a coercion's target, or a constant applied
  /// at its declared type ([_declaredTypeAt]); null otherwise. For
  /// [_expr]'s coercions, which ascribe their operand with it.
  IrTerm? _sourceType(IrTerm term, _Scope scope) => switch (term) {
    IrBVar(:final index) => scope.typeOf(index),
    IrNatLit(:final type) => type,
    IrBinary(:final left) => _sourceType(left, scope),
    IrUnary(:final operand) => _sourceType(operand, scope),
    IrCoe(:final targetType) => targetType,
    // A choice's (since 0.136.0): its branches share one type.
    IrIte(:final thenBranch) => _sourceType(thenBranch, scope),
    _ => switch (appSpine(term)) {
      // A local function applied (since 0.136.0): `f(i)` under `∑ i ∈ s`,
      // `f: ι → ℕ`.
      (IrBVar(:final index), final args) => _typeApplied(
        scope.typeOf(index),
        args,
      ),
      // A constant's, the prelude's too (since 0.136.0): `card(s)`, `∑`.
      (IrConst(:final ref), final args) => _typeApplied(
        scope.declaredType(ref) ?? Prelude.byRef(ref)?.type,
        args,
      ),
      _ => null,
    },
  };

  /// Which of the [count] arguments [head] is applied to are not written, as
  /// the elaborator fills them ([hiddenArguments]): a constant's implicit and
  /// instance ones, and those of a local of a `∀` or Π type led by implicit
  /// binders (since 0.79.0: `Psup: ∀ ⦃x, y⦄: P(x) → …` applied to `x y hx
  /// hy`). Since 0.140.0 also those a constant is applied to past its own
  /// parameters: the element of `SubgroupSubset_closure(hx)`, whose type is
  /// `k ⊆ …`. For [_expr]'s applications and [_segmented].
  static List<bool> _hiddenIn(IrTerm head, int count, _Scope scope) {
    List<bool> of(IrTerm type) => hiddenArguments(
      type,
      count,
      scope.unfolding,
      leanNameOf: scope.leanNameOf,
    );
    switch (head) {
      case IrConst(:final ref):
        final own = scope.hiddenParameters(ref);
        final type = count > own.length
            ? scope.declaredType(ref) ?? Prelude.byRef(ref)?.type
            : null;
        return type == null ? own : of(type);
      case IrBVar(:final index):
        return of(scope.typeOf(index));
      default:
        return const [];
    }
  }

  /// `@h`, the local [head] with no argument filled in (since 0.152.0). For
  /// [_expr]'s variables, [_allArgumentsCall] and [_etaReducedLocal].
  static AllArgumentsExpr _withAllArguments(IrBVar head, _Scope scope) =>
      AllArgumentsExpr(_s, NameExpr(_s, scope.nameOf(head.index)));

  /// `@h(a, b)`, the local [head] applied to [args] by position (since
  /// 0.152.0), an instance left to search as `_`. For [_expr], where `h(b)`
  /// would leave out what nothing recovers. Any other hole is unprintable: `_`
  /// is no term elsewhere.
  Expr _allArgumentsCall(IrBVar head, List<IrTerm> args, _Scope scope) {
    final instances = _instanceParameters(
      scope.typeOf(head.index),
      args.length,
    );
    return CallExpr(_s, _withAllArguments(head, scope), [
      for (final (i, a) in args.indexed)
        if (a is! IrHole)
          _expr(a, scope)
        else if (instances.contains(i))
          NameExpr(_s, '_')
        else
          throw UnprintableIrError('a hole among the arguments of a variable'),
    ]);
  }

  /// The positions, among the first [count], of the instance parameters of a
  /// function or `∀` of type [type]. For [_expr]'s applied locals and
  /// [_allArgumentsCall].
  static Set<int> _instanceParameters(IrTerm type, int count) {
    final instances = <int>{};
    var rest = type;
    for (var i = 0; i < count; i++) {
      final IrBinder binder;
      switch (rest) {
        case IrPi(binder: final b, :final body) ||
            IrQuant(
              kind: IrQuantKind.forall,
              bound: null,
              binder: final b,
              :final body,
            ):
          binder = b;
          rest = body;
        default:
          return instances;
      }
      if (binder.info == BinderInfo.instance) instances.add(i);
    }
    return instances;
  }

  /// The λ [t] as the local it applies to its own variables, the last one as a
  /// hidden argument: `@P` for `λ {R S} ↦ λ [_] [_] ↦ P`, equal to it by η, or
  /// `@h(a)` for `λ {x} ↦ h a x` (since 0.152.0). So Lean has a bare `P` given
  /// for a parameter with implicit binders. Null for any other λ, whose body
  /// has a spelling of its own. For [_expr].
  Expr? _etaReducedLocal(IrLam t, _Scope scope) {
    var count = 0;
    IrTerm body = t;
    final inner = scope.copy();
    while (body is IrLam) {
      inner.push(body.binder.name, body.binder.type);
      body = body.body;
      count++;
    }
    final (head, args) = appSpine(body);
    // The arguments but the λs' variables: `P`'s own.
    final own = args.length - count;
    if (head is! IrBVar || head.index < count || own < 0) return null;
    final hidden = _hiddenIn(head, args.length, inner);
    if (hidden.length < args.length || !hidden.last) return null;
    for (var i = 0; i < args.length; i++) {
      final a = args[i];
      final fits = i >= own
          ? a is IrBVar && a.index == args.length - 1 - i
          : a is! IrHole &&
                !Iterable.generate(count).any((j) => hasLooseBVar(a, j));
      if (!fits) return null;
    }
    final local = _withAllArguments(
      IrBVar(head.index - count, head.name),
      scope,
    );
    if (own == 0) return local;
    return CallExpr(_s, local, [
      for (final a in args.take(own)) _expr(shiftLooseBVars(a, -count), scope),
    ]);
  }

  // ===================================================================
  // Terms
  // ===================================================================

  Expr _expr(IrTerm t, _Scope scope) {
    switch (t) {
      case IrBVar(:final index):
        // A function of an implicit or instance argument, given itself (since
        // 0.152.0): a bare `P` reads as `P` at some argument.
        if (scope.typeOf(index) case IrPi(:final binder)
            when binder.info == BinderInfo.implicit ||
                binder.info == BinderInfo.instance) {
          return _withAllArguments(t, scope);
        }
        return NameExpr(_s, scope.nameOf(index));
      case IrConst(:final ref):
        // Bare, an eliminator states no motive (since 0.82.0), which no
        // checker would infer: unprintable. Applied, it is a callee
        // ([_callee]), whose application states it ([_motive]).
        if (_motiveOf(ref, scope) != null) {
          throw UnprintableIrError(
            '${ref.name}, an eliminator, used without its motive',
          );
        }
        return _callee(t, scope);
      case IrSort(:final level):
        return switch (level.concrete) {
          0 => NameExpr(_s, 'Prop'),
          1 => NameExpr(_s, 'Type'),
          // `Type(l)` is `Sort(l + 1)`: prefer it, as Lean does.
          _ => switch (level) {
            LevelSucc(:final of) => CallExpr(_s, NameExpr(_s, 'Type'), [
              _levelExpr(of),
            ]),
            LevelNat(:final value) => CallExpr(_s, NameExpr(_s, 'Type'), [
              NatLiteral(_s, BigInt.from(value - 1)),
            ]),
            _ => CallExpr(_s, NameExpr(_s, 'Sort'), [_levelExpr(level)]),
          },
        };
      case IrNatLit(:final value, :final type):
        final lit = NatLiteral(_s, value);
        return _isNat(type) ? lit : AscriptionExpr(_s, lit, _expr(type, scope));
      // A numeric coercion (since 0.108.0; Lean's `Nat.cast`, `Int.cast`,
      // `↑n`) as an ascription, `(n: ℤ)`, which the elaborator coerces up
      // the number tower to that very term. Any inner term but a variable
      // keeps its own type, `((n - 1: ℕ): ℤ)`, `((3: ℕ): ℝ)`: an ascribed
      // sum or difference is elaborated at the target, its leaves coerced
      // (`↑n - ↑1`, another value at ℕ's truncated subtraction), and a
      // numeral would be the numeral at the target. Only where that type is
      // found ([_sourceType]): otherwise no spelling, refused as before.
      // Off the tower too since 0.136.0 (`(n: R)` at a ring): the
      // elaborator casts there where it finds an instance that gives the
      // cast, and refuses the rest, which the self-check reports.
      case IrCoe(:final term, :final targetType):
        if (term is IrBVar) {
          return AscriptionExpr(
            _s,
            _expr(term, scope),
            _expr(targetType, scope),
          );
        }
        final source = _sourceType(term, scope);
        if (source == null || !_isNumberType(source)) {
          throw UnprintableIrError('a coercion of a term of unknown type');
        }
        return AscriptionExpr(
          _s,
          AscriptionExpr(_s, _expr(term, scope), _expr(source, scope)),
          _expr(targetType, scope),
        );
      case IrStrLit(:final value):
        return StringLiteral(_s, value);
      case IrBoolProp(:final value):
        return BoolLiteral(_s, value);
      case IrApp():
        final (head, args) = appSpine(t);
        // A constant of implicit and instance parameters only applied past
        // them (since 0.120.0: `Pi.bot_apply`'s `(⊥ : ∀ i, α i) i`, `Bot.bot`
        // at a function type, applied to `i`): the constant at its own
        // arguments, which [_ascribed] gives its function type, `(BotBot:
        // (i: ι) → α(i))`, then applied to the rest. Printed as one call,
        // `BotBot(i)`, ascribed at its result `α(i)`, nothing fixed the
        // function type `⊥` is at, and it read back as another term.
        if (head is IrConst) {
          final own = _implicitOnlyArity(scope.declaredType(head.ref), args);
          if (own != null && own > 0 && args.length > own) {
            IrTerm inner = head;
            for (var i = 0; i < own; i++) {
              inner = IrApp(inner, args[i]);
            }
            return CallExpr(_s, _expr(inner, scope), [
              for (var i = own; i < args.length; i++) _expr(args[i], scope),
            ]);
          }
        }
        final mask = _hiddenIn(head, args.length, scope);
        // A local's hidden argument is filled by the elaborator only before
        // an explicit one (`h(a)`; a bare `h` keeps its `⦃x⦄`): one with no
        // explicit argument after it is written as below. One past a
        // constant's own parameters (since 0.140.0) cannot be.
        final ownParameters = switch (head) {
          IrBVar() => 0,
          IrConst(:final ref) => scope.hiddenParameters(ref).length,
          _ => args.length,
        };
        if (args.length > ownParameters) {
          var lastShown = -1;
          for (var i = 0; i < args.length; i++) {
            if (i >= mask.length || !mask[i]) lastShown = i;
          }
          for (var i = lastShown + 1; i < args.length && i < mask.length; i++) {
            if (mask[i] && i >= ownParameters) {
              // A local's can, with every argument by position (since
              // 0.152.0): `@h(x, y)`.
              if (head is IrBVar) return _allArgumentsCall(head, args, scope);
              throw UnprintableIrError(
                'a value applied to an implicit argument no explicit one '
                'follows',
              );
            }
          }
        }
        // Nor can a local's instance that search may not find be left out
        // (since 0.152.0, the importer's `_searchedInstances`).
        if (head is IrBVar) {
          final instances = _instanceParameters(
            scope.typeOf(head.index),
            args.length,
          );
          if (instances.any((i) => args[i] is! IrHole)) {
            return _allArgumentsCall(head, args, scope);
          }
        }
        final shown = [
          for (var i = 0; i < args.length; i++)
            if (i >= mask.length || !mask[i]) args[i],
        ];
        // An instance given after an explicit argument (since 0.80.0):
        // `DecidableLE(α){i}`, each group of arguments and of instances in
        // order. Since 0.137.0 also an implicit after one that nothing fixes,
        // by name: `LinearEquiv(σ){σ' := σ'}(M, M₂)`.
        if (head is IrConst) {
          final named = _implicitsToName(head.ref, args, scope);
          if (_segmented(head, args, scope, named: named)
              case final segmented?) {
            return _ascribed(segmented, head, args, scope, named: named) ??
                segmented;
          }
        }
        // Instances given, not left to search (since 0.75.0): `f{i}`.
        final stated = head is IrConst
            ? _statedInstances(head.ref, args, scope)
            : const <IrTerm>[];
        // An eliminator's motive, which no unification infers, by name
        // (since 0.82.0): `EqRec{motive := λ b, h ↦ C(b)}(c, h)`.
        final motive = head is IrConst ? _motive(head.ref, args, scope) : null;
        var implicits = head is IrConst && stated.isNotEmpty && shown.isEmpty
            ? _implicitsStatedOtherwise(head, args, scope)
            : const <NamedArgument>[];
        if (head is IrConst && stated.isNotEmpty && implicits.isEmpty) {
          implicits = _untoldClassImplicits(head.ref, args, scope);
        }
        final callee = stated.isEmpty && motive == null
            ? _callee(head, scope)
            : InstanceArgsExpr(
                _s,
                _callee(head, scope),
                [for (final i in stated) _expr(i, scope)],
                named: [?motive, ...implicits],
              );
        if (shown.isEmpty) {
          // Only implicit arguments (`OrderDual.toDual {α}`): ascribed too
          // when nothing else would fix them ([_ascribed]), else (since
          // 0.86.0) given by name where no type can be ascribed.
          if (_ascribed(callee, head, args, scope) case final a?) return a;
          if (head is IrConst && stated.isEmpty && motive == null) {
            final named = _namedImplicits(head.ref, args, scope);
            if (named.isNotEmpty) {
              return InstanceArgsExpr(
                _s,
                _callee(head, scope),
                const [],
                named: named,
              );
            }
          }
          return callee;
        }
        // Textbook notation for the prelude's congruence and factorial
        // (they elaborate back to these very constants).
        if (head case IrConst(:final ref) when ref.isStd) {
          if (ref.name == 'ModEq' && shown.length == 3) {
            return CongruenceExpr(
              _s,
              _expr(shown[1], scope),
              _expr(shown[2], scope),
              _expr(shown[0], scope),
            );
          }
          if (ref.name == 'factorial' && shown.length == 1) {
            return FactorialExpr(_s, _expr(shown.single, scope));
          }
          // A pair's projections are `p.1` and `p.2` (since 0.61.0): the
          // prelude's `fst`/`snd` have no name of their own.
          if ((ref == Prelude.fst.ref || ref == Prelude.snd.ref) &&
              shown.length == 1) {
            return FieldAccessExpr(
              _s,
              _expr(shown.single, scope),
              _id(ref == Prelude.fst.ref ? '1' : '2'),
            );
          }
          // Lean's `Finset.filter p s` is `{x ∈ s | P}` (since 0.121.0:
          // `Set.Finite.toFinset_setOf`'s `Finset.filter p univ`), which the
          // elaborator reads back as this very filter, its bound being
          // finite. Only at a written predicate `λ x ↦ P`: an unapplied `p`
          // would read back as `λ x ↦ p(x)`, so it is written by name
          // (`finsetFilter(p, s)`, since 0.130.0; refused before).
          if (shown case [IrLam(:final binder, :final body), final bound]
              when ref == Prelude.filter.ref) {
            final inner = scope.copy();
            final name = inner.push(binder.name, binder.type);
            return SetBuilderExpr(
              _s,
              Binder(
                _s,
                [_id(name)],
                BinderKind.membership,
                _expr(bound, scope),
              ),
              _expr(body, inner),
            );
          }
          // Lean's `Finset.prod s f` and `Finset.sum s f` are `∏ x ∈ s:
          // f(x)` and `∑ x ∈ s: f(x)` (since 0.132.0). Only at a written
          // function `λ x ↦ …`, as for the filter above: an unapplied `f` is
          // written by name (`finsetProd(s, f)`).
          if (shown case [final bound, IrLam(:final binder, :final body)]
              when Prelude.isBigOperator(ref)) {
            final inner = scope.copy();
            final name = inner.push(binder.name, binder.type);
            return BigOperatorExpr(
              _s,
              ref == Prelude.bigProd.ref ? BigOperator.prod : BigOperator.sum,
              Binder(
                _s,
                [_id(name)],
                BinderKind.membership,
                _expr(bound, scope),
              ),
              _expr(body, inner),
            );
          }
        }
        final printedArgs = [
          for (var i = 0; i < args.length; i++)
            if (i >= mask.length || !mask[i]) _argument(head, args, i, scope),
        ];
        final call = CallExpr(_s, callee, printedArgs);
        if (_ascribed(call, head, args, scope) case final a?) return a;
        // Since 0.104.0 also a call with explicit arguments, given its
        // implicit ones by name where no type can be ascribed
        // (`PiEvalLatticeHom{α := α}(i)`, whose `LatticeHom((i': ι) →
        // α(i'), α(i))` holds instance holes, and whose `α` the argument
        // `i: ι` does not fix).
        if (head is IrConst && stated.isEmpty && motive == null) {
          final named = _namedImplicits(head.ref, args, scope);
          if (named.isNotEmpty) {
            return CallExpr(
              _s,
              InstanceArgsExpr(_s, callee, const [], named: named),
              printedArgs,
            );
          }
        }
        return call;
      case IrBinary(:final op, :final left, :final right):
        final printedLeft = _expr(left, scope);
        return BinaryExpr(
          _s,
          _binaryOp(op),
          // `(0: ℕ) < 2` (since 0.150.0): a relation of numerals alone, which
          // read back as real numbers' (`Fin 2`'s `0 < 2`, in a `match`).
          op.opClass == IrOpClass.relation &&
                  _isNaturalNumeral(left) &&
                  _isNaturalNumeral(right)
              ? AscriptionExpr(_s, printedLeft, NameExpr(_s, 'ℕ'))
              : printedLeft,
          _expr(right, scope),
        );
      case IrUnary(op: IrUnaryOp.not, :final operand):
        return UnaryExpr(_s, UnaryOperator.not, _expr(operand, scope));
      case IrUnary(op: IrUnaryOp.neg, :final operand):
        return UnaryExpr(_s, UnaryOperator.neg, _expr(operand, scope));
      case IrUnary(op: IrUnaryOp.abs, :final operand):
        return AbsExpr(_s, _expr(operand, scope));
      case IrQuant():
        return _quantifier(t, scope);
      case IrLam(:final binder, :final body):
        if (_etaReducedLocal(t, scope) case final local?) return local;
        final inner = scope.copy();
        // `λ {x: α} ↦ b` (since 0.144.0), as Lean's `fun {x} => b`.
        final b = _binder(
          binder.name,
          binder.type,
          inner,
          implicit:
              binder.info == BinderInfo.implicit ||
              binder.info == BinderInfo.strictImplicit,
          strict: binder.info == BinderInfo.strictImplicit,
        );
        return LambdaExpr(_s, [b], _expr(body, inner));
      // The set builder (Lean's `{x | P}`, `Set.ofPred`; since 0.61.0):
      // `{x ∈ S | P}` with a bounding set, else `{x: T | P}` (`{n ∈ ℕ |
      // P}` at a number type), as the elaborator reads them back.
      case IrSetOf(:final binder, :final bound, :final predicate):
        final inner = scope.copy();
        final Binder b;
        if (bound != null) {
          final set = _expr(bound, scope);
          final name = inner.push(binder.name, binder.type);
          b = Binder(_s, [_id(name)], BinderKind.membership, set);
        } else {
          b = _binder(binder.name, binder.type, inner);
        }
        return SetBuilderExpr(_s, b, _expr(predicate, inner));
      // An implicit Π binder (kept by the importer since 0.77.0; printed
      // since 0.79.0): `{x: α} → β`, `⦃x: α⦄ → β`, whether or not the body
      // mentions it.
      case IrPi(:final binder, :final body)
          when binder.info == BinderInfo.implicit ||
              binder.info == BinderInfo.strictImplicit:
        final domain = _expr(binder.type, scope);
        final inner = scope.copy();
        final name = inner.push(binder.name, binder.type);
        return DependentTypeExpr(
          _s,
          DependentKind.pi,
          Binder(
            _s,
            [_id(name)],
            BinderKind.typed,
            domain,
            implicit: true,
            strict: binder.info == BinderInfo.strictImplicit,
          ),
          _expr(body, inner),
        );
      // An instance Π binder (since 0.109.0): `[i: C] → β`. Before, it
      // printed as an explicit `(i: C) → β`, which elaborates otherwise.
      case IrPi(:final binder, :final body)
          when binder.info == BinderInfo.instance:
        final domain = _expr(binder.type, scope);
        final inner = scope.copy();
        final name = inner.push(binder.name, binder.type);
        return DependentTypeExpr(
          _s,
          DependentKind.pi,
          Binder(_s, [_id(name)], BinderKind.typed, domain, instance: true),
          _expr(body, inner),
        );
      case IrPi(:final binder, :final body):
        // `P → T` with `P` a proposition reads back as an implication, and
        // the IR's implications are `IrBinary` (the importer makes an `IrPi`
        // of one only when `T` is no proposition: `P → Prop`, an inductive
        // predicate's motive, `c → α`): a function type keeps its binder
        // named, `(x: P) → T` (since 0.52.0), unless its domain is plainly a
        // type, whose arrow reads back as a function type.
        if (!hasLooseBVar(body, 0) && _plainlyAType(binder.type, scope)) {
          return BinaryExpr(
            _s,
            BinaryOperator.implies,
            _expr(binder.type, scope),
            _expr(shiftLooseBVars(body, -1), scope),
          );
        }
        final domain = _expr(binder.type, scope);
        final inner = scope.copy();
        final name = inner.push(binder.name, binder.type);
        return DependentTypeExpr(
          _s,
          DependentKind.pi,
          Binder(_s, [_id(name)], BinderKind.typed, domain),
          _expr(body, inner),
        );
      // A recursive extern's unfolding (since 0.88.0): `match n:` with an
      // arm per Lean equation (`0 ↦ x`, `k + 1 ↦ …`).
      case IrMatch(:final scrutinees, :final arms):
        return MatchExpr(
          _s,
          [for (final x in scrutinees) _expr(x, scope)],
          [for (final arm in arms) _matchArm(arm, scope)],
        );
      // A proof an unfolding leaves to Lean (since 0.148.0). Elsewhere `_` is
      // no expression.
      case IrHole() when scope.leavesProofs:
        return NameExpr(_s, '_');
      default:
        throw UnprintableIrError('no ProofLang spelling for ${t.runtimeType}');
    }
  }

  /// One arm of an [IrMatch] for [_expr]: its variables in scope under
  /// their own names (which the importer keeps apart from the extern's
  /// parameters, `LeanToIr._equationsUnfolding`), bound where its patterns
  /// mention them, as
  /// the elaborator binds a pattern's names; several patterns as a tuple,
  /// one per matched value. The variables must appear in the patterns in
  /// their own order for the arm to read back so, which the self-check
  /// confirms (an importer arm's do: Lean's equation binders).
  MatchArm _matchArm(IrMatchArm arm, _Scope scope) {
    final inner = scope.copy();
    for (final v in arm.vars) {
      inner.push(v.name, v.type);
    }
    final patterns = [for (final p in arm.patterns) _expr(p, inner)];
    return MatchArm(
      _s,
      patterns.length == 1 ? patterns.single : TupleExpr(_s, patterns),
      _expr(arm.body, inner),
    );
  }

  /// Whether [t] is plainly a type, not a proposition, without typing it:
  /// a sort, a function type, a variable whose type is a sort other than
  /// `Prop` (`α`), or a std type (applied: `Set(α)`). For [_expr]'s
  /// printing of a non-dependent `IrPi`: only such a domain gets a bare
  /// arrow; any other keeps its binder named, which reads back the same.
  static bool _plainlyAType(IrTerm t, _Scope scope) {
    if (t is IrSort || t is IrPi) return true;
    if (t is IrBVar) {
      final type = scope.typeOf(t.index);
      return type is IrSort && !type.isProp;
    }
    final (head, _) = appSpine(t);
    return head is IrConst &&
        head.ref.isStd &&
        Prelude.byRef(head.ref)?.kind == StdKind.type;
  }

  /// Whether [argument]'s declared type is a synonym whose head is not
  /// [valueHead] (since 0.98.0): `OrderIso.prodComm : OrderIso(α × β, β ×
  /// α)` passed where Lean's term has the parameter at `RelIso(α × β, β ×
  /// α, ≤, ≤)`, the synonym unfolded (a coercion's `F`, as Lean's instance
  /// for `RelIso` gave it). Read bare, the checker would take `F` from the
  /// argument's own type, the synonym, and the meaning would differ by
  /// the unfolding; ascribed, it is Lean's. Only an argument headed by a
  /// constant whose declared type ends in a synonym applied, or a bound
  /// variable whose binder's type is one (`f: OrderEmbedding(α, β)` where
  /// Lean has `RelEmbedding(α, β, ≤, ≤)`, `OrderIso.ofSurjective_apply`).
  /// A null [valueHead] (since 0.103.0: a value that is a variable) is no
  /// synonym's head, so any synonym counts. For [_argument].
  bool _unfoldsDeclaredSynonym(
    ConstRef? valueHead,
    IrTerm argument,
    _Scope scope,
  ) {
    final (head, _) = appSpine(argument);
    IrTerm? type;
    if (head is IrBVar && head == argument) {
      type = scope.typeOf(head.index);
    } else if (head is IrConst) {
      type = scope.declaredType(head.ref);
    }
    while (type is IrPi) {
      type = type.body;
    }
    if (type == null) return false;
    final (typeHead, _) = appSpine(type);
    return typeHead is IrConst &&
        typeHead.ref != valueHead &&
        scope.isSynonym(typeHead.ref);
  }

  /// Argument [i] of [head]'s application to [args], ascribed (since
  /// 0.81.0) when its parameter's type is an implicit parameter whose
  /// value is a type synonym, a transparent extern (`EquivPerm(α')`): the
  /// elaborator solves that implicit from the argument's own type, the
  /// synonym unfolded (`Equiv(α', α')`), where Lean's instance gives it
  /// as written. `(EquivRefl(α'): EquivPerm(α'))` gives it back. And
  /// (since 0.98.0) the reverse, when the argument's own declared type is a
  /// synonym the value unfolds ([_unfoldsDeclaredSynonym]). For [_expr]'s
  /// applications and [_segmented]'s.
  ///
  /// These where the parameter's type is the implicit itself (`(a: α)`),
  /// the implicit is `{α}` or `⦃α⦄`, and the head a constant of known
  /// type. And (since 0.101.0) where the parameter's type only mentions
  /// earlier implicits (`(f: RelIso(r, s))`, [_mentionsImplicitBefore]) and
  /// the argument's declared type is a synonym of another head: ascribed
  /// at the parameter's type at Lean's arguments ([_parameterTypeAt]).
  /// Elsewhere the argument is bare, as before. A type with no ProofLang
  /// spelling leaves it bare too (the self-check judges it, as before
  /// 0.81.0).
  Expr _argument(IrTerm head, List<IrTerm> args, int i, _Scope scope) {
    final printed = _expr(args[i], scope);
    if (head is! IrConst) return printed;
    final declared =
        scope.declaredType(head.ref) ?? Prelude.byRef(head.ref)?.type;
    var type = declared;
    final infos = <BinderInfo>[];
    for (var k = 0; k < i; k++) {
      if (type is! IrPi) return printed;
      infos.add(type.binder.info);
      type = type.body;
    }
    if (type is! IrPi) return printed;
    // The parameter's type is exactly an earlier, implicit parameter.
    if (type.binder.type case IrBVar(:final index)) {
      final k = i - 1 - index;
      if (k < 0 ||
          (infos[k] != BinderInfo.implicit &&
              infos[k] != BinderInfo.strictImplicit)) {
        return printed;
      }
      final value = args[k];
      final valueHead = appSpine(value).$1;
      // A value that is no constant's application (a variable, `α`), since
      // 0.103.0: ascribed when the argument's declared type is a synonym
      // (`a: OrderDual(α)` passed to `⇑g` of `g: InfHom(α, β)`, whose
      // domain Lean's term has as `α`).
      if ((valueHead is IrConst &&
              (scope.isSynonym(valueHead.ref) ||
                  _unfoldsDeclaredSynonym(valueHead.ref, args[i], scope) ||
                  _declaredOtherwise(value, args[i], scope))) ||
          (valueHead is! IrConst &&
              _unfoldsDeclaredSynonym(null, args[i], scope))) {
        try {
          return AscriptionExpr(_s, printed, _expr(value, scope));
        } on UnprintableIrError {
          return printed;
        }
      }
      return printed;
    }
    // The parameter's type mentions earlier implicit parameters (`RelIso(r,
    // s)`, since 0.101.0) and the argument's declared type is a synonym of
    // another head (`OrderIso(α, β)`): the elaborator would solve `r` and
    // `s` from the synonym's unfolding (`λ x y ↦ x ≤ y`, the operator)
    // where Lean's term has them as written (`le{PreorderToLE{p}}`, at the
    // instance it states: `RelIso.symm (OrderIso.ofUnique α β)`). The
    // argument is ascribed at the parameter's type at Lean's arguments.
    // The cheap test first: the parameter's type is computed (through every
    // earlier parameter) only when it mentions an implicit.
    if (!_mentionsImplicitBefore(type.binder.type, infos)) return printed;
    final parameter = _parameterTypeAt(head, args, i, scope);
    if (parameter != null && !_mentionsHole(parameter)) {
      final (parameterHead, _) = appSpine(parameter);
      // Since 0.103.0 also where the argument's declared type mentions a
      // synonym the parameter's does not, whatever their heads (a function
      // type: `⇑f` at `OrderDual(α) → OrderDual(β)` for `toFun: α → β`).
      if ((parameterHead is IrConst &&
              _unfoldsDeclaredSynonym(parameterHead.ref, args[i], scope)) ||
          _synonymDeclaredOtherwise(parameter, args[i], scope)) {
        try {
          return AscriptionExpr(_s, printed, _expr(parameter, scope));
        } on UnprintableIrError {
          return printed;
        }
      }
      // `FilterNeBot((atTop: Filter(α)))` (since 0.134.0): nothing else
      // tells its type, as the function of `Tendsto(u, atTop, …)` does.
      if (Prelude.isAtTop(args[i]) && fixesImplicitAlone(declared!, i)) {
        try {
          return AscriptionExpr(_s, printed, _expr(parameter, scope));
        } on UnprintableIrError {
          return printed;
        }
      }
    }
    return printed;
  }

  /// [head]'s parameter [i]'s type at [args] (its earlier parameters given
  /// their values), β-reduced; null when its declared type has no such
  /// parameter. For [_argument].
  ///
  /// The arguments are put in at once, in the parameter's type alone (since
  /// 0.152.0): one after the other, each rebuilt the types of all the
  /// parameters after it, for every argument of a long application.
  IrTerm? _parameterTypeAt(
    IrConst head,
    List<IrTerm> args,
    int i,
    _Scope scope,
  ) {
    final declared = scope.typeAtUse(head) ?? Prelude.byRef(head.ref)?.type;
    if (declared == null) return null;
    // The type of [head] at the first arguments, without its Πs so far. It is
    // still under those of the arguments from [putIn] on.
    var type = declared;
    var putIn = 0;
    for (var k = 0; ; k++) {
      // A family at an argument is a Π once reduced, as in [_ascribed].
      if (type is! IrPi) {
        type = betaReduce(instantiateTelescope(type, args.sublist(putIn, k)));
        putIn = k;
      }
      if (type is! IrPi) return null;
      if (k == i) {
        return betaReduce(
          instantiateTelescope(type.binder.type, args.sublist(putIn, k)),
        );
      }
      type = type.body;
    }
  }

  /// Whether [type] (a parameter's, under the [infos] of the parameters
  /// before it, outermost first) mentions one of those that is implicit
  /// (`{r}` in `RelIso(r, s)`). For [_argument].
  static bool _mentionsImplicitBefore(IrTerm type, List<BinderInfo> infos) {
    var found = false;
    visitTerm(type, (x, depth) {
      if (x case IrBVar(:final index) when index >= depth) {
        final k = infos.length - 1 - (index - depth);
        if (k >= 0 &&
            (infos[k] == BinderInfo.implicit ||
                infos[k] == BinderInfo.strictImplicit)) {
          found = true;
        }
      }
    });
    return found;
  }

  /// Whether [argument] is a constant applied whose declared type at its
  /// arguments is not [value] as written (compared canonically, so up to
  /// bound names), since 0.100.0: a coercion's `F` that Lean's `@[simps]`
  /// lemma states reduced (`(Σ a : Σ _ : α, β, γ a.1 a.2) ≃ …`) where the
  /// map's type at its arguments mentions the redex (`γ (⇑e.symm.symm
  /// a).1 …`, `Equiv.sigmaCongrLeft'`'s). Read bare, the checker takes `F`
  /// from the latter, equal but hashed apart; ascribed, it is Lean's. False
  /// when that type cannot be read (a binder is missing). A hole in it (an
  /// instance its coercions leave to Lean) is compared as written: the
  /// ascription states [value], not that type, so a needless one costs
  /// only its length. For [_argument].
  bool _declaredOtherwise(IrTerm value, IrTerm argument, _Scope scope) {
    final declared = _declaredTypeAt(argument, scope);
    return declared != null && _differ(declared, value);
  }

  /// The declared type of [argument], a constant applied, at its arguments,
  /// β-reduced; null when it is no constant's application or a binder is
  /// missing. For [_declaredOtherwise] and [_synonymDeclaredOtherwise].
  IrTerm? _declaredTypeAt(IrTerm argument, _Scope scope) {
    final (head, args) = appSpine(argument);
    if (head is! IrConst) return null;
    return _typeApplied(scope.typeAtUse(head), args);
  }

  /// The type of a term of [type], a function's, applied to [args],
  /// β-reduced; null when a binder is missing or [type] is null. For
  /// [_declaredTypeAt] and [_sourceType].
  static IrTerm? _typeApplied(IrTerm? type, List<IrTerm> args) {
    var rest = type;
    if (rest == null) return null;
    for (final a in args) {
      if (rest is! IrPi) rest = betaReduce(rest!);
      if (rest is! IrPi) return null;
      rest = instantiate(rest.body, a);
    }
    return betaReduce(rest!);
  }

  /// Whether [argument]'s declared type at its arguments
  /// ([_declaredTypeAt]) and [parameter] differ (compared canonically)
  /// where either mentions a type synonym (since 0.103.0; where, not only
  /// which: `OrderDual(α) → β` against `α → OrderDual(β)` differs too):
  /// `⇑f : OrderDual(α) → OrderDual(β)` passed where
  /// Lean's term has `InfHom.mk`'s `toFun : α → β` at its implicits `α`,
  /// `β` (`InfHom.dual`'s inverse, built from `f: SupHom(αᵒᵈ, βᵒᵈ)`), or
  /// `⇑f : α → β` where `SupHom.mk`'s is at `αᵒᵈ`, `βᵒᵈ` (its function).
  /// Read bare, the elaborator would solve those implicits from the
  /// argument's type, at or without the synonym (`OrderDual(α)`, whose
  /// `Min` is `α`'s `Max`); ascribed at the parameter's type, they are
  /// Lean's. A difference that involves no synonym is left bare, as
  /// before. For [_argument].
  bool _synonymDeclaredOtherwise(
    IrTerm parameter,
    IrTerm argument,
    _Scope scope,
  ) {
    final declared = _declaredTypeAt(argument, scope);
    if (declared == null) return false;
    bool mentionsSynonym(IrTerm t) {
      var found = false;
      visitTerm(t, (x, _) {
        if (x is IrConst && scope.isSynonym(x.ref)) found = true;
      });
      return found;
    }

    return (mentionsSynonym(parameter) || mentionsSynonym(declared)) &&
        _differ(parameter, declared);
  }

  /// Whether the types [a] and [b] are not one, compared canonically (up to
  /// bound names) and, since 0.142.0, whatever levels their constants state:
  /// one read off a use that states none has none. For [_declaredOtherwise]
  /// and [_synonymDeclaredOtherwise].
  static bool _differ(IrTerm a, IrTerm b) =>
      Canonical.term(withoutConstantLevels(a)) !=
      Canonical.term(withoutConstantLevels(b));

  /// The implicit arguments of [head]'s application to [args], one of
  /// implicit and instance arguments only, when an instance it states is
  /// declared at another type than Lean's term has (since 0.134.0):
  /// `atTop{SubtypePreorder(…), α := SetElem(SetIci(a))}`, whose instance
  /// is a `Preorder(Subtype(…))`. Read without them, the elaborator takes
  /// the type from the instance, equal but hashed apart. Empty otherwise,
  /// and as [_namedImplicits] where one has no spelling. For [_expr]'s
  /// applications.
  List<NamedArgument> _implicitsStatedOtherwise(
    IrConst head,
    List<IrTerm> args,
    _Scope scope,
  ) {
    var type = scope.declaredType(head.ref) ?? Prelude.byRef(head.ref)?.type;
    final named = <NamedArgument>[];
    var differs = false;
    for (var i = 0; i < args.length; i++) {
      if (type is! IrPi) return const [];
      final b = type.binder;
      if (b.info == BinderInfo.instance) {
        if (args[i] is! IrHole) {
          final parameter = _parameterTypeAt(head, args, i, scope);
          differs |=
              parameter != null &&
              _declaredOtherwise(parameter, args[i], scope);
        }
      } else if (args[i] is! IrHole) {
        try {
          named.add(NamedArgument(_s, _id(b.name), _expr(args[i], scope)));
        } on UnprintableIrError {
          return const [];
        }
      }
      type = type.body;
    }
    return differs ? named : const [];
  }

  /// The implicit arguments of [ref]'s application to [args], one that
  /// states instances by position, at class-typed parameters before the first
  /// explicit one that neither a stated instance's type nor an explicit
  /// parameter's mentions (since 0.137.0): `LinearEquivInstEquivLike{x, x,
  /// x', i, modM := x'', modM₂ := …}`. Read without them, each is left to
  /// Lean's search, where the import found that search may miss it. Empty
  /// where a name is given twice or one has no spelling. For [_expr]'s
  /// applications.
  List<NamedArgument> _untoldClassImplicits(
    ConstRef ref,
    List<IrTerm> args,
    _Scope scope,
  ) {
    var type = scope.declaredType(ref);
    final params = <IrBinder>[];
    for (var i = 0; i < args.length; i++) {
      if (type is! IrPi) return const [];
      params.add(type.binder);
      type = type.body;
    }
    if ({for (final p in params) p.name}.length != params.length) {
      return const [];
    }
    final named = <NamedArgument>[];
    for (var i = 0; i < args.length; i++) {
      final p = params[i];
      if (p.info == BinderInfo.explicit) break;
      if (p.info == BinderInfo.instance ||
          args[i] is IrHole ||
          !_isClassTyped(p.type, scope)) {
        continue;
      }
      final told = [
        for (var j = i + 1; j < args.length; j++)
          if ((params[j].info == BinderInfo.explicit ||
                  params[j].info == BinderInfo.instance &&
                      args[j] is! IrHole) &&
              hasLooseBVar(params[j].type, j - 1 - i))
            j,
      ].isNotEmpty;
      if (told) continue;
      try {
        named.add(NamedArgument(_s, _id(p.name), _expr(args[i], scope)));
      } on UnprintableIrError {
        return const [];
      }
    }
    return named;
  }

  /// [Prelude.instanceForms]' constants → their ProofLang names (`LE.le`
  /// → `le`), and the finite filter's (since 0.130.0) and big operators'
  /// (since 0.132.0), whose names in the source are not their constants'.
  /// For [_expr]'s constants and [_callee].
  static final Map<ConstRef, String> _writtenNames = {
    for (final MapEntry(key: name, value: e) in Prelude.instanceForms.entries)
      e.ref: name,
    for (final e in [Prelude.filter, Prelude.bigProd, Prelude.bigSum])
      e.ref: e.aliases.single,
  };

  /// The instance arguments of [ref]'s application to [args] that are
  /// given, not holes (since 0.75.0), printed as `f{i₁, …}`: those of its
  /// leading instance parameters, which the braces fill in order
  /// (`doc/language_spec.md` §5.3). Empty when every instance is a hole.
  ///
  /// Throws [UnprintableIrError] where braces cannot say it: a given
  /// instance after an explicit parameter, or after a hole (the braces
  /// would fill that one first). For [_expr]'s applications.
  static List<IrTerm> _statedInstances(
    ConstRef ref,
    List<IrTerm> args,
    _Scope scope,
  ) {
    var type = scope.declaredType(ref) ?? Prelude.byRef(ref)?.type;
    final stated = <IrTerm>[];
    var leading = true;
    var holeBefore = false;
    for (final a in args) {
      if (type is! IrPi) break;
      final info = type.binder.info;
      if (info == BinderInfo.explicit) leading = false;
      if (info == BinderInfo.instance) {
        if (a is IrHole) {
          holeBefore = true;
        } else if (!leading || holeBefore) {
          throw UnprintableIrError(
            'an instance of ${ref.name} given where braces cannot state it',
          );
        } else {
          stated.add(a);
        }
      }
      type = type.body;
    }
    return stated;
  }

  /// The motive [ref]'s application to [args] gives (since 0.82.0), as the
  /// named argument `motive := m` (`EqRec{motive := m}`), when [ref] is an
  /// eliminator ([motiveParameter]) applied that far. Null otherwise. For
  /// [_expr]'s applications whose braces come first; [_segmented] writes a
  /// motive among its groups itself.
  ///
  /// Throws [UnprintableIrError] when the application does not reach the
  /// motive (`@Eq.rec α a`): no braces could state it, and no checker
  /// infers it.
  NamedArgument? _motive(ConstRef ref, List<IrTerm> args, _Scope scope) {
    final position = _motiveOf(ref, scope);
    if (position == null) return null;
    if (position >= args.length) {
      throw UnprintableIrError(
        '${ref.name}, an eliminator, applied short of its motive',
      );
    }
    return NamedArgument(_s, _id('motive'), _expr(args[position], scope));
  }

  /// [ref]'s motive position ([motiveParameter]), or null when it is no
  /// eliminator. For [_motive] and [_expr]'s bare constants.
  static int? _motiveOf(ConstRef ref, _Scope scope) {
    final type = scope.declaredType(ref) ?? Prelude.byRef(ref)?.type;
    return type == null ? null : motiveParameter(type);
  }

  /// [head], the head of an application, as its callee: a constant by its
  /// name (an operator's form at an instance by the operator's, `le`,
  /// `max`, which reads back as it with braces), unchecked for a motive
  /// (its application states it, [_motive]) and at the levels it states
  /// (`Cardinal.{u}`, since 0.142.0); anything else as itself.
  Expr _callee(IrTerm head, _Scope scope) {
    if (head is IrBVar) return NameExpr(_s, scope.nameOf(head.index));
    if (head is! IrConst) return _expr(head, scope);
    final name = NameExpr(_s, _writtenNames[head.ref] ?? head.ref.name);
    return head.levels.isEmpty
        ? name
        : UniverseLevelsExpr(_s, name, [
            for (final l in head.levels) _levelExpr(l),
          ]);
  }

  /// [head] applied to [args] written in groups (since 0.80.0), when one
  /// of its given instances (not a hole) comes after an explicit argument:
  /// `f{i}(a, b){j}(c)` — the explicit arguments as calls, each run of
  /// given instances as braces after what precedes it; implicit arguments
  /// unwritten (inferred), trailing holes dropped (search finds them).
  /// Null when every given instance is a leading one (`f{i}(a)`, printed
  /// as before).
  ///
  /// The implicit arguments at the positions [named] are given by name in the
  /// braces of their run (since 0.137.0, [_unfixedAfterExplicit]). So is an
  /// eliminator's motive (since 0.147.0), which is written in groups too when
  /// it comes after an explicit argument: `isPredLimitRecOn(b){motive :=
  /// m}(isMax, …)`. Named before `b`, it did not read back.
  ///
  /// Throws [UnprintableIrError] where braces cannot say it: a hole before
  /// a given instance of the same run (the braces would fill it first).
  /// For [_expr]'s applications.
  Expr? _segmented(
    IrConst head,
    List<IrTerm> args,
    _Scope scope, {
    Set<int> named = const {},
  }) {
    var type = scope.declaredType(head.ref) ?? Prelude.byRef(head.ref)?.type;
    final infos = <BinderInfo>[];
    final names = <String>[];
    for (var i = 0; i < args.length; i++) {
      if (type is! IrPi) break;
      infos.add(type.binder.info);
      names.add(type.binder.name);
      type = type.body;
    }
    // Past the constant's own parameters, an argument the elaborator fills
    // (the element of an applied `s ⊆ t`, since 0.140.0) is left out.
    final hidden = _hiddenIn(head, args.length, scope);
    BinderInfo infoAt(int i) => i < infos.length
        ? infos[i]
        : i < hidden.length && hidden[i]
        ? BinderInfo.implicit
        : BinderInfo.explicit;
    final motive = _motiveOf(head.ref, scope);
    var explicitSeen = false;
    var trailing = named.isNotEmpty;
    for (var i = 0; i < args.length; i++) {
      final info = infoAt(i);
      if (info == BinderInfo.explicit) explicitSeen = true;
      if (explicitSeen &&
          (i == motive || info == BinderInfo.instance && args[i] is! IrHole)) {
        trailing = true;
      }
    }
    if (!trailing) return null;
    if (motive != null && motive >= args.length) {
      throw UnprintableIrError(
        '${head.ref.name}, an eliminator, applied short of its motive',
      );
    }
    Expr current = _callee(head, scope);
    final call = <Expr>[];
    final braces = <Expr>[];
    final namedBraces = <NamedArgument>[];
    var holeInRun = false;
    void flushCall() {
      if (call.isEmpty) return;
      current = CallExpr(_s, current, [...call]);
      call.clear();
    }

    void flushBraces() {
      if (braces.isEmpty && namedBraces.isEmpty) return;
      current = InstanceArgsExpr(
        _s,
        current,
        [...braces],
        named: [...namedBraces],
      );
      braces.clear();
      namedBraces.clear();
    }

    for (var i = 0; i < args.length; i++) {
      switch (infoAt(i)) {
        case BinderInfo.explicit:
          flushBraces();
          holeInRun = false;
          call.add(_argument(head, args, i, scope));
        case BinderInfo.instance:
          if (args[i] is IrHole) {
            holeInRun = true;
          } else {
            if (holeInRun) {
              throw UnprintableIrError(
                'an instance of ${head.ref.name} given after a hole in the '
                'same run',
              );
            }
            flushCall();
            braces.add(_expr(args[i], scope));
          }
        case BinderInfo.implicit || BinderInfo.strictImplicit
            when named.contains(i) || i == motive:
          flushCall();
          namedBraces.add(
            NamedArgument(_s, _id(names[i]), _expr(args[i], scope)),
          );
        case BinderInfo.implicit:
          break;
        // Filled by the elaborator only before an explicit argument: one
        // with none after it would be lost (`f(a){i}` keeps its `⦃x⦄`).
        case BinderInfo.strictImplicit:
          final explicitAfter = [
            for (var j = i + 1; j < args.length; j++) infoAt(j),
          ].contains(BinderInfo.explicit);
          if (!explicitAfter) {
            throw UnprintableIrError(
              '${head.ref.name} applied to a strict-implicit argument no '
              'explicit one follows',
            );
          }
      }
    }
    flushCall();
    flushBraces();
    return current;
  }

  /// A level as the elaborator reads it back: `u`, `n`, `l + n`,
  /// `max(a, b)`.
  static Expr _levelExpr(IrLevel l) {
    switch (l) {
      case LevelNat(:final value):
        return NatLiteral(_s, BigInt.from(value));
      case LevelParam(:final name):
        return NameExpr(_s, name);
      case LevelMax(:final a, :final b):
        return CallExpr(_s, NameExpr(_s, 'max'), [
          _levelExpr(a),
          _levelExpr(b),
        ]);
      case LevelSucc():
        // Count the successors over a non-successor base: `u + 2`.
        var n = 0;
        IrLevel base = l;
        while (base is LevelSucc) {
          n++;
          base = base.of;
        }
        return BinaryExpr(
          _s,
          BinaryOperator.add,
          _levelExpr(base),
          NatLiteral(_s, BigInt.from(n)),
        );
    }
  }

  static bool _isNat(IrTerm type) =>
      type is IrConst && type.ref == Prelude.nat.ref;

  /// Whether [t] is a natural number written in numerals alone (`2`, `0 + 1`),
  /// which printed bare says nothing of its type. For [_expr]'s relations.
  static bool _isNaturalNumeral(IrTerm t) => switch (t) {
    IrNatLit(:final type) => _isNat(type),
    IrBinary(:final op, :final left, :final right) =>
      op.opClass == IrOpClass.arithmetic &&
          _isNaturalNumeral(left) &&
          _isNaturalNumeral(right),
    _ => false,
  };

  /// A quantifier, with the readability rewrites described on the class.
  Expr _quantifier(IrQuant q, _Scope scope) {
    final quantifier = switch (q.kind) {
      IrQuantKind.forall => Quantifier.forall,
      IrQuantKind.exists => Quantifier.exists,
      IrQuantKind.existsUnique => Quantifier.existsUnique,
    };
    final inner = scope.copy();
    // The name every form of the binder below is printed by.
    final name = inner.push(q.binder.name, q.binder.type);
    // `∀ {x: α}:` / `∀ ⦃x: α⦄:` (since 0.77.0): Lean's binder information,
    // typed always, and never a binder predicate (`∀ x > 0` is explicit).
    final info = q.binder.info;
    if (q.kind == IrQuantKind.forall &&
        q.bound == null &&
        (info == BinderInfo.implicit || info == BinderInfo.strictImplicit)) {
      return QuantifierExpr(_s, quantifier, [
        Binder(
          _s,
          [_id(name)],
          BinderKind.typed,
          _expr(q.binder.type, scope),
          implicit: true,
          strict: info == BinderInfo.strictImplicit,
        ),
      ], _expr(q.body, inner));
    }
    // A condition on the bound variable, folded into the body by `→` (∀)
    // or `∧` (∃), can move into the binder.
    final join = q.kind == IrQuantKind.forall
        ? IrBinaryOp.implies
        : IrBinaryOp.and;
    if (q.bound == null && q.kind != IrQuantKind.existsUnique) {
      if (q.body case IrBinary(:final op, left: final cond, right: final rest)
          when op == join) {
        final sugar = _conditionBinder(name, q.binder.type, cond, scope);
        if (sugar != null) {
          return QuantifierExpr(_s, quantifier, [sugar], _expr(rest, inner));
        }
      }
    }
    // An explicit `∀` over a class (Lean's `∀ (h : Nonempty α), P`, since
    // 0.94.0) is printed `∀ (h: Nonempty(α)):`: bare, it would read back
    // as an instance binder, another binder information (and hash).
    final binder = q.bound == null
        ? _binder(
            q.binder.name,
            q.binder.type,
            scope.copy(),
            explicit:
                q.kind == IrQuantKind.forall &&
                info == BinderInfo.explicit &&
                _isClassType(q.binder.type, scope),
          )
        : Binder(
            _s,
            [_id(name)],
            BinderKind.membership,
            _expr(q.bound!, scope),
          );
    return QuantifierExpr(_s, quantifier, [binder], _expr(q.body, inner));
  }

  /// `x ∈ S` or `x ⋈ e` — with `x` the variable just bound (BVar 0 in
  /// [cond]), printed as [name], of type [type], and S/e not mentioning it —
  /// as a binder, or null if [cond] is not of that shape or the rewrite
  /// would change `x`'s type. For [_quantifier].
  Binder? _conditionBinder(
    String name,
    IrTerm type,
    IrTerm cond,
    _Scope outer,
  ) {
    if (cond is! IrBinary) return null;
    bool isX(IrTerm t) => t is IrBVar && t.index == 0;

    var op = cond.op;
    var xSide = cond.left;
    var eSide = cond.right;
    if (!isX(xSide) && isX(eSide)) {
      // `e ≤ x` is `x ≥ e` (equal in the canonical form).
      final flipped = switch (op) {
        IrBinaryOp.le => IrBinaryOp.ge,
        IrBinaryOp.lt => IrBinaryOp.gt,
        IrBinaryOp.ge => IrBinaryOp.le,
        IrBinaryOp.gt => IrBinaryOp.lt,
        _ => null,
      };
      if (flipped == null) return null;
      op = flipped;
      (xSide, eSide) = (eSide, xSide);
    }
    if (!isX(xSide) || hasLooseBVar(eSide, 0)) return null;
    // The other side, moved out from under x's binder.
    final e = shiftLooseBVars(eSide, -1);

    if (op == IrBinaryOp.mem) {
      return Binder(_s, [_id(name)], BinderKind.membership, _expr(e, outer));
    }
    final relation = switch (op) {
      IrBinaryOp.lt => BinaryOperator.lt,
      IrBinaryOp.le => BinaryOperator.le,
      IrBinaryOp.gt => BinaryOperator.gt,
      IrBinaryOp.ge => BinaryOperator.ge,
      IrBinaryOp.ne => BinaryOperator.neq,
      _ => null,
    };
    if (relation == null) return null;
    // A relation binder takes the bound's type, so rewrite only when the
    // bound provably has x's type: a typed literal, or a variable whose
    // binder has that type.
    final boundType = switch (e) {
      IrNatLit(:final type) => type,
      IrBVar(:final index) => outer.typeOf(index),
      _ => null,
    };
    if (boundType == null || boundType != type) return null;
    return Binder(
      _s,
      [_id(name)],
      BinderKind.relation,
      _expr(e, outer),
      relation: relation,
    );
  }

  static BinaryOperator _binaryOp(IrBinaryOp op) => switch (op) {
    IrBinaryOp.and => BinaryOperator.and,
    IrBinaryOp.or => BinaryOperator.or,
    IrBinaryOp.implies => BinaryOperator.implies,
    IrBinaryOp.iff => BinaryOperator.iff,
    IrBinaryOp.eq => BinaryOperator.eq,
    IrBinaryOp.ne => BinaryOperator.neq,
    IrBinaryOp.lt => BinaryOperator.lt,
    IrBinaryOp.le => BinaryOperator.le,
    IrBinaryOp.gt => BinaryOperator.gt,
    IrBinaryOp.ge => BinaryOperator.ge,
    IrBinaryOp.mem => BinaryOperator.mem,
    IrBinaryOp.notMem => BinaryOperator.notMem,
    IrBinaryOp.subset => BinaryOperator.subset,
    IrBinaryOp.dvd => BinaryOperator.divides,
    IrBinaryOp.add => BinaryOperator.add,
    IrBinaryOp.sub => BinaryOperator.sub,
    IrBinaryOp.mul => BinaryOperator.mul,
    IrBinaryOp.div => BinaryOperator.div,
    IrBinaryOp.mod => BinaryOperator.mod,
    IrBinaryOp.pow => BinaryOperator.pow,
    IrBinaryOp.union => BinaryOperator.union,
    IrBinaryOp.inter => BinaryOperator.inter,
    IrBinaryOp.setMinus => BinaryOperator.setMinus,
    IrBinaryOp.compose => BinaryOperator.compose,
    IrBinaryOp.prod => BinaryOperator.product,
  };
}

/// What an [ImportPrinter] printed each declaration as the last times, to print
/// again only what comes out otherwise (since 0.156.0): an import is printed as
/// often as it is checked, each time with little changed.
///
/// A declaration is printed the same while it is the same, names the same
/// implicit arguments, and what was looked up of the rest of the module on the
/// way ([_ModuleFacts]) is.
final class PrintedDeclarations {
  /// Each declaration's latest forms, the latest first, by name: at most
  /// [_kept], as `ElaborationMemory` keeps.
  final Map<String, List<_Printed>> _formsCache = {};

  static const _kept = 2;

  /// Writes down what is looked up while a declaration is printed.
  final AnswerRecorder _recorder = AnswerRecorder();

  /// What [d] is printed as in the module of [facts], with the implicit
  /// arguments [isStated] and [stated] name (`ImportedModule.statedImplicits`),
  /// or null where that is not known.
  _Printed? _find(
    IrDecl d,
    _ModuleFacts facts, {
    required bool isStated,
    required Set<ConstRef>? stated,
  }) {
    final latest = _formsCache[d.ref.name];
    if (latest == null) return null;
    for (final printed in latest) {
      if (!printed._isOf(d, isStated: isStated, stated: stated) ||
          !printed.answers.every(facts.stillHolds)) {
        continue;
      }
      if (!identical(printed, latest.first)) {
        latest
          ..remove(printed)
          ..insert(0, printed);
      }
      return printed;
    }
    return null;
  }

  void _keep(_Printed printed) {
    final latest = _formsCache[printed._declaration.ref.name] ??= [];
    latest.insert(0, printed);
    if (latest.length > _kept) latest.removeLast();
  }
}

/// One declaration as it was printed. For [PrintedDeclarations].
final class _Printed {
  /// The declaration. Replaced by a later object found the same, as
  /// [RecordedAnswer] replaces its answers.
  IrDecl _declaration;

  /// Its text, a theorem's with its proof; null when it has no spelling, for
  /// the reason [unprintable].
  final String? text;
  final String? unprintable;

  /// The length of [text] without the proof.
  final int statedLength;

  /// Whose implicit arguments it names: none's unless [isStated], and then
  /// those of the constants [stated], or (null) all.
  final bool isStated;
  final Set<ConstRef>? stated;

  /// What was looked up of the module on the way.
  final List<RecordedAnswer> answers;

  _Printed(
    this._declaration, {
    required this.text,
    required this.unprintable,
    required this.statedLength,
    required this.isStated,
    required this.stated,
    required this.answers,
  });

  /// [text], or why there is none.
  String get textOrThrow => text ?? (throw UnprintableIrError(unprintable!));

  /// Whether this is [d] printed with the implicit arguments told so.
  bool _isOf(
    IrDecl d, {
    required bool isStated,
    required Set<ConstRef>? stated,
  }) {
    if (isStated != this.isStated || !_sameConstants(stated, this.stated)) {
      return false;
    }
    if (!sameDecl(d, _declaration)) return false;
    _declaration = d;
    return true;
  }

  static bool _sameConstants(Set<ConstRef>? a, Set<ConstRef>? b) =>
      identical(a, b) ||
      (a != null && b != null && a.length == b.length && a.containsAll(b));
}

/// What the printer looks up of a constant of the module, as
/// [PrintedDeclarations] writes it down.
enum _ModuleQuestion { type, isClass, isSynonym, unfolding, leanName, levels }

/// What a declaration's printing reads of the rest of its module: which
/// parameters of its externs and definitions, and of std constants, are
/// non-explicit — wherever they are (an instance parameter may follow explicit
/// ones) — and what they are. Each lookup is noted in [recorder], but for a
/// prelude constant's. For [ImportPrinter].
final class _ModuleFacts {
  final ImportedModule module;
  final AnswerRecorder? recorder;

  final Map<ConstRef, IrExtern> _externs;
  final Map<ConstRef, IrDefinition> _definitions;

  /// The types of [module]'s externs and (since 0.69.0) definitions, as Πs over
  /// their parameters, each made when first asked for. A definition used bare
  /// (`Bijective(symm)`, `plift`) has implicit parameters nothing else fixes, as
  /// a coercion's.
  final Map<ConstRef, IrTerm?> _typesCache = {};

  /// What they unfold to, each made when first asked for.
  final Map<ConstRef, IrTerm?> _unfoldingsCache = {};

  _ModuleFacts(this.module, this.recorder)
    : _externs = {for (final e in module.externs) e.ref: e},
      _definitions = {for (final d in module.definitions) d.ref: d};

  /// [answer], noted as the one to [question] of [ref]. For the lookups below.
  T _noted<T>(_ModuleQuestion question, ConstRef ref, T answer) {
    final recorder = this.recorder;
    if (recorder != null && !ref.isStd) recorder.note(question, ref, answer);
    return answer;
  }

  /// Whether [asked] has the same answer in this module. For
  /// [PrintedDeclarations].
  bool stillHolds(RecordedAnswer asked) {
    final ref = asked.subject as ConstRef;
    return asked.holds(switch (asked.question as _ModuleQuestion) {
      _ModuleQuestion.type => _type(ref),
      _ModuleQuestion.isClass => _externs[ref]?.isClass ?? false,
      _ModuleQuestion.isSynonym => _isSynonym(ref),
      _ModuleQuestion.unfolding => _unfolding(ref),
      _ModuleQuestion.leanName => _externs[ref]?.leanName,
      _ModuleQuestion.levels => _externs[ref]?.levelParams,
    }, _sameAnswer);
  }

  /// For [stillHolds].
  static bool _sameAnswer(Object? a, Object? b) => switch ((a, b)) {
    (final IrTerm a, final IrTerm b) => sameTerm(a, b),
    (final List<String> a, final List<String> b) =>
      const ListEquality<String>().equals(a, b),
    _ => a == b,
  };

  /// The type of [ref], unnoted.
  IrTerm? _type(ConstRef ref) => _typesCache.putIfAbsent(ref, () {
    if (_externs[ref] case final e?) return ImportPrinter._pi(e.params, e.type);
    if (_definitions[ref] case final d?) {
      return ImportPrinter._pi(d.params, d.type);
    }
    return null;
  });

  /// What [ref] unfolds to, unnoted.
  IrTerm? _unfolding(ConstRef ref) => _unfoldingsCache.putIfAbsent(ref, () {
    if (_externs[ref] case final e?) return unfoldingAsFunction(e);
    if (_definitions[ref] case final d?) {
      return definitionAsFunction(
        d,
        (ref) => _type(ref) ?? Prelude.byRef(ref)?.type,
      );
    }
    return null;
  });

  /// Whether [ref] is a transparent extern whose result is a type, unnoted.
  bool _isSynonym(ConstRef ref) {
    final e = _externs[ref];
    final type = e?.type;
    return e?.value != null && type is IrSort && !type.isProp;
  }

  IrTerm? _declaredType(ConstRef ref) =>
      _noted(_ModuleQuestion.type, ref, _type(ref));

  /// Which parameters of [ref] a call never writes.
  List<bool> _hiddenParameters(ConstRef ref) {
    var t = _declaredType(ref) ?? Prelude.byRef(ref)?.type;
    final mask = <bool>[];
    while (t is IrPi) {
      mask.add(t.binder.info != BinderInfo.explicit);
      t = t.body;
    }
    return mask;
  }

  /// A fresh printing scope for [decl], with the constants whose implicit
  /// arguments it names ([ImportedModule.statedImplicits]): none unless the
  /// self-check asked for it, and then those it told, or (null) all.
  _Scope scopeOf(IrDecl decl) {
    final stated = module.statedImplicits;
    final name = decl.ref.name;
    return _Scope(
      _hiddenParameters,
      _declaredType,
      (ref) =>
          _noted(_ModuleQuestion.isClass, ref, _externs[ref]?.isClass ?? false),
      (ref) => _noted(_ModuleQuestion.isSynonym, ref, _isSynonym(ref)),
      (ref) => _noted(_ModuleQuestion.unfolding, ref, _unfolding(ref)),
      (ref) =>
          _noted(_ModuleQuestion.leanName, ref, _externs[ref]?.leanName) ??
          Prelude.byRef(ref)?.leanName,
      stated.containsKey(name)
          ? stated[name]?.contains ?? (_) => true
          : (_) => false,
      (ref) =>
          _noted(_ModuleQuestion.levels, ref, _externs[ref]?.levelParams) ??
          const [],
    );
  }
}

/// Names and types of the binders in scope (innermost last). Types are
/// stored as they were when pushed; [typeOf] shifts them into the current
/// scope.
final class _Scope {
  final List<String> _names;
  final List<IrTerm> _types;

  /// For each parameter of a constant, whether it is implicit/instance: a
  /// ProofLang call never writes those (they are inferred). The IR keeps
  /// those arguments for hashing; the printed call drops them.
  final List<bool> Function(ConstRef ref) hiddenParameters;

  /// The type of an extern or (since 0.69.0) a definition of the module
  /// (its parameters as Πs, instance ones with instance binder info), for
  /// [ImportPrinter._ascribed]; null for any other constant.
  final IrTerm? Function(ConstRef ref) declaredType;

  /// Whether [ref] is an `extern class` of the module (since 0.77.0), for
  /// [ImportPrinter._isClassType].
  final bool Function(ConstRef ref) isClass;

  /// Whether [ref] is a type synonym of the module (since 0.81.0): a
  /// transparent extern (`extern … unfolds to …`) whose result is a type,
  /// not a proposition (`EquivPerm`, not `Function.RightInverse`, whose
  /// proofs need no ascription). For [ImportPrinter._argument].
  final bool Function(ConstRef ref) isSynonym;

  /// What an extern of the module (since 0.134.0) or a definition of it
  /// (since 0.135.0) unfolds to, as a function of its parameters; null when
  /// it does not, or for any other constant. For [hiddenArguments].
  final IrTerm? Function(ConstRef ref) unfolding;

  /// The Lean name of an extern of the module or of a prelude constant
  /// (since 0.140.0), null for any other. For [hiddenArguments].
  final String? Function(ConstRef ref) leanNameOf;

  /// Whether the declaration printed names the implicit arguments of [ref]
  /// (since 0.140.0, [ImportedModule.statedImplicits]). For
  /// [ImportPrinter._implicitsToName].
  final bool Function(ConstRef ref) namesImplicits;

  /// The universe parameters an extern of the module declares (since
  /// 0.142.0); empty for any other constant. For [typeAtUse].
  final List<String> Function(ConstRef ref) levelParams;

  /// Whether an explicit hole may be written `_` (since 0.148.0): in an
  /// extern's unfolding only, where it stands for a proof. Set by
  /// [ImportPrinter._extern] once the signature is printed.
  bool leavesProofs = false;

  _Scope(
    this.hiddenParameters,
    this.declaredType,
    this.isClass,
    this.isSynonym,
    this.unfolding,
    this.leanNameOf,
    this.namesImplicits,
    this.levelParams, [
    List<String>? names,
    List<IrTerm>? types,
  ]) : _names = names ?? [],
       _types = types ?? [];

  /// Adds a binder and returns the name it is printed by: [name], primed
  /// while an outer binder has it (since 0.122.0), so the printed ProofLang
  /// never shadows. The importer's names are unique within a declaration
  /// already; but a type [ImportPrinter._ascribed] prints is the extern's
  /// own, whose binders may be named as the theorem's are (`bddAbove_pi`'s
  /// `(FunctionEval(a): ((x: α) → π(x)) → π(a))` under its `x`). Every
  /// binder the printer writes takes its name from here, as [nameOf] gives
  /// its uses. `_` names nothing, so it stays.
  String push(String name, IrTerm type) {
    var fresh = name;
    while (fresh != '_' && _names.contains(fresh)) {
      fresh = "$fresh'";
    }
    _names.add(fresh);
    _types.add(type);
    return fresh;
  }

  _Scope copy() => _Scope(
    hiddenParameters,
    declaredType,
    isClass,
    isSynonym,
    unfolding,
    leanNameOf,
    namesImplicits,
    levelParams,
    [..._names],
    [..._types],
  )..leavesProofs = leavesProofs;

  /// [constant]'s [declaredType] at the levels this use of it has
  /// ([typeAtStatedLevels], since 0.142.0): what is written of it, or compared
  /// with another type, is at the use.
  IrTerm? typeAtUse(IrConst constant) {
    final type = declaredType(constant.ref);
    return type == null
        ? null
        : typeAtStatedLevels(type, levelParams(constant.ref), constant);
  }

  String nameOf(int index) => _names[_names.length - 1 - index];

  /// The type of bound variable [index], valid in the current scope.
  IrTerm typeOf(int index) =>
      shiftLooseBVars(_types[_types.length - 1 - index], index + 1);
}
