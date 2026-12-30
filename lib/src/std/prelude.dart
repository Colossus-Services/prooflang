// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';

/// What a prelude entry is.
enum StdKind {
  /// A type, e.g. `ℝ`.
  type,

  /// A function from types to types, e.g. `Set`.
  typeFormer,

  /// An ordinary function, e.g. `sqrt`.
  function,

  /// A typeclass, e.g. `Group`. A binder whose type is a class application
  /// becomes an instance binder (`[Group G]` in Lean).
  typeClass,
}

/// One constant of the implicit prelude (`std/Prelude`, `doc/semantic_model.md`
/// §4). Its [ref] name is the canonical ProofLang display name; [aliases]
/// are every name that resolves to it; [leanName] is what Phase 3 emits.
@immutable
final class StdEntry {
  final ConstRef ref;
  final List<String> aliases;
  final IrTerm type;
  final String leanName;
  final StdKind kind;

  /// Position in the numeric coercion tower ℕ → ℤ → ℚ → ℝ → ℂ, if numeric.
  final int? numericRank;

  /// Mathlib modules a generated Lean file must import to use this entry.
  /// Generated files import only what they use, because `import Mathlib`
  /// costs ~40 s per Lean run against ~1.5 s for a targeted set (measured,
  /// `doc/lean_backend.md` §7). Empty for Lean-core entries.
  final List<String> leanImports;

  /// Lean's definition of this entry, closed as `λ params, body` (since
  /// 0.73.0), as a transparent extern's unfolding (`Environment.unfolding`):
  /// what the checker unfolds a hypothesis's type to where it needs a
  /// shape (`h: Surjective(f)` applied, `hf: Bijective(f)` taken apart),
  /// or two types that do not unify as they are. Null: opaque, as most
  /// entries are. Lean unfolds whatever this does, and the backend's
  /// `leanName` is the very constant, so the checker accepts nothing Lean
  /// rejects.
  final IrTerm? unfolding;

  /// Lean's definition of this entry where it is a plain `def` that
  /// instance search does not see through (since 0.136.0), as a ProofLang
  /// definition's (`Environment.definitionUnfolding`): a [Prelude.matrix] is
  /// a function of its indices, so `M(i, j)` is its entry, but its `+` is no
  /// function type's. Null for any other entry.
  final IrTerm? definition;

  const StdEntry({
    required this.ref,
    required this.aliases,
    required this.type,
    required this.leanName,
    required this.kind,
    this.numericRank,
    this.leanImports = const [],
    this.unfolding,
    this.definition,
  });

  /// The Lean *constant* behind [leanName]: the number types are written
  /// with Mathlib notation (`ℝ`), whose constants are `Nat`, `Int`, `Rat`,
  /// `Real` and `Complex`. What kernel terms and exported `Expr`s use.
  String get leanConstant => leanConstantOf(leanName);

  /// [leanConstant] for a Lean name.
  static String leanConstantOf(String leanName) => switch (leanName) {
    'ℕ' => 'Nat',
    'ℤ' => 'Int',
    'ℚ' => 'Rat',
    'ℝ' => 'Real',
    'ℂ' => 'Complex',
    // Exported from their classes (`export Max (max)`): the constants are
    // the class fields.
    'max' => 'Max.max',
    'min' => 'Min.min',
    _ => leanName,
  };

  IrConst get term => IrConst(ref);
}

/// The edition-1 prelude. Deliberately small: each entry is a commitment
/// that Phase 3 must map faithfully to Mathlib, and the `lean`-tagged CI job
/// checks every [StdEntry.leanName] with `#check` (`doc/lean_backend.md` §7).
abstract final class Prelude {
  static const _type = IrSort.type;

  /// `Type(u)`, `Type(v)` and `Type(w)`: the element types of the functions
  /// over [set] and [finset] (`card`, `filter`, the images and big
  /// operators), at any universe as the collections are (since 0.60.0), and
  /// a [matrix]'s indices and entries. Their `u`, `v` and `w` are flexible at
  /// each use, as a used constant's.
  static const _typeU = IrSort(LevelSucc(LevelParam('u')));
  static const _typeV = IrSort(LevelSucc(LevelParam('v')));
  static const _typeW = IrSort(LevelSucc(LevelParam('w')));

  /// `{α : Type} → α → … → α` with [arity] explicit arguments.
  static IrTerm _polymorphic(int arity) {
    IrTerm result = IrBVar(arity, 'α');
    for (var i = arity - 1; i >= 0; i--) {
      result = IrPi(IrBinder('_', IrBVar(i, 'α')), result);
    }
    return IrPi(const IrBinder('α', _type, info: BinderInfo.implicit), result);
  }

  static StdEntry _numeric(
    String name,
    List<String> aliases,
    String lean,
    int rank, {
    List<String> imports = const [],
  }) => StdEntry(
    ref: ConstRef.std(name),
    aliases: [name, ...aliases],
    type: _type,
    leanName: lean,
    kind: StdKind.type,
    numericRank: rank,
    leanImports: imports,
  );

  /// `(α: Type(u)) → Type(u)`: a class over a type of any universe, as
  /// Mathlib's are (`LinearOrder.{u} (α : Type u)`, since 0.57.0; `Type →
  /// Type` before). Its `u` is a used constant's own universe variable,
  /// flexible at each use, so `LinearOrder(β)` at `β: Type(u_3)` checks.
  static const _classType = IrPi(
    IrBinder('α', IrSort(LevelSucc(LevelParam('u')))),
    IrSort(LevelSucc(LevelParam('u'))),
  );

  static StdEntry _class(String name, String import) => StdEntry(
    ref: ConstRef.std(name),
    aliases: [name],
    type: _classType,
    leanName: name,
    kind: StdKind.typeClass,
    leanImports: [import],
  );

  static final StdEntry nat = _numeric('ℕ', ['NaturalNumbers', 'Nat'], 'ℕ', 0);
  static final StdEntry int_ = _numeric('ℤ', ['Integers', 'Int'], 'ℤ', 1);
  static final StdEntry rat = _numeric(
    'ℚ',
    ['RationalNumbers', 'Rat'],
    'ℚ',
    2,
    imports: ['Mathlib.Data.Rat.Defs'],
  );
  static final StdEntry real = _numeric(
    'ℝ',
    ['RealNumbers', 'Real'],
    'ℝ',
    3,
    // `Mathlib.Data.Real.Basic` still exists in v4.36.0 but is deprecated
    // in favour of this path (Lean warns on every import of it).
    imports: ['Mathlib.Basic.Real.Basic'],
  );
  static final StdEntry complex = _numeric(
    'ℂ',
    ['ComplexNumbers', 'Complex'],
    'ℂ',
    4,
    // The path Mathlib v4.36.0 itself points to from the deprecated
    // `Mathlib.Data.Complex.Basic`.
    imports: ['Mathlib.Basic.Complex.Basic'],
  );

  static final StdEntry set = StdEntry(
    ref: const ConstRef.std('Set'),
    aliases: const ['Set'],
    // At any universe, as Mathlib's `Set.{u} (α : Type u)` (since 0.60.0;
    // `Type → Type` before, so `Set(α)` at `α: Type(u)` was a mismatch).
    type: _classType,
    leanName: 'Set',
    kind: StdKind.typeFormer,
    leanImports: const ['Mathlib.Data.Set.Basic'],
  );

  /// `Finset(α)`: finite sets, with membership, `card`, filters
  /// `{x ∈ S | P}` and big operators `∏`/`∑` over them.
  static final StdEntry finset = StdEntry(
    ref: const ConstRef.std('Finset'),
    aliases: const ['Finset'],
    // At any universe, as Mathlib's `Finset.{u}` (since 0.60.0).
    type: _classType,
    leanName: 'Finset',
    kind: StdKind.typeFormer,
    leanImports: const ['Mathlib.Data.Finset.Defs'],
  );

  static IrTerm _finsetOf(IrTerm element) => IrApp(finset.term, element);

  /// `range(n) = {0, …, n - 1}`.
  static final StdEntry range = StdEntry(
    ref: const ConstRef.std('range'),
    aliases: const ['range'],
    type: IrPi(IrBinder('n', nat.term), _finsetOf(nat.term)),
    leanName: 'Finset.range',
    kind: StdKind.function,
    leanImports: const ['Mathlib.Data.Finset.Range'],
  );

  /// `card : {α} → Finset α → ℕ`.
  static final StdEntry card = StdEntry(
    ref: const ConstRef.std('card'),
    aliases: const ['card'],
    type: IrPi(
      const IrBinder('α', _typeU, info: BinderInfo.implicit),
      IrPi(IrBinder('s', _finsetOf(const IrBVar(0, 'α'))), nat.term),
    ),
    leanName: 'Finset.card',
    kind: StdKind.function,
    leanImports: const ['Mathlib.Data.Finset.Card'],
  );

  /// The filter behind `{x ∈ S | P}` for a finite S:
  /// `{α} → (α → Prop) → Finset α → Finset α`. Lean's `Finset.filter`
  /// also takes a decidability instance, which Lean infers at each use.
  /// Written `finsetFilter(p, s)` (since 0.130.0) where no builder can be:
  /// at a predicate that is no λ, `Finset.filter p`. Its [StdEntry.ref]
  /// keeps the name `filter`, which every builder's semantic hash holds.
  static final StdEntry filter = StdEntry(
    ref: const ConstRef.std('filter'),
    aliases: const ['finsetFilter'],
    type: IrPi(
      const IrBinder('α', _typeU, info: BinderInfo.implicit),
      IrPi(
        const IrBinder('p', IrPi(IrBinder('_', IrBVar(0, 'α')), IrSort.prop)),
        IrPi(
          IrBinder('s', _finsetOf(const IrBVar(1, 'α'))),
          _finsetOf(const IrBVar(2, 'α')),
        ),
      ),
    ),
    leanName: 'Finset.filter',
    kind: StdKind.function,
    leanImports: const ['Mathlib.Data.Finset.Filter'],
  );

  /// `∏`/`∑`: `{α} → {β} → Finset α → (α → β) → β`, written
  /// `∏ x ∈ S: f(x)`. Under the binders α(0) β(1) s(2) f(3): s's type sees
  /// α as BVar 1; f's type `α → β` sees α as BVar 2 and, inside its own
  /// binder, β as BVar 2; the result sees β as BVar 2.
  ///
  /// Its [alias] (`finsetProd`, `finsetSum`, since 0.132.0) is its spelling
  /// as a function, `finsetProd(S, f)`: what an import prints for Lean's
  /// `Finset.prod S f` with `f` no λ, which the notation cannot say. The
  /// [StdEntry.ref] keeps the symbol [name], which every semantic hash of a
  /// big operator holds.
  static StdEntry _bigOperator(String name, String alias, String lean) =>
      StdEntry(
        ref: ConstRef.std(name),
        aliases: [alias],
        type: IrPi(
          const IrBinder('α', _typeU, info: BinderInfo.implicit),
          IrPi(
            const IrBinder('β', _typeV, info: BinderInfo.implicit),
            IrPi(
              IrBinder('s', _finsetOf(const IrBVar(1, 'α'))),
              const IrPi(
                IrBinder(
                  'f',
                  IrPi(IrBinder('_', IrBVar(2, 'α')), IrBVar(2, 'β')),
                ),
                IrBVar(2, 'β'),
              ),
            ),
          ),
        ),
        leanName: lean,
        kind: StdKind.function,
        leanImports: const ['Mathlib.Algebra.BigOperators.Group.Finset.Defs'],
      );

  /// The image behind `{f(x) | x ∈ S}`: `{α} → {β} → (α → β) → C α → C β`
  /// for the collection former C (`Finset` or `Set`). Under α(0) β(1) f(2)
  /// s(3): f's type sees α as BVar 1 and, inside its binder, β as BVar 1;
  /// s's type sees α as BVar 2; the result sees β as BVar 2. Lean's
  /// `Finset.image` also takes `DecidableEq β`, inferred at each use.
  ///
  /// Since 0.89.0 its [name] (`setImage`, `finsetImage`) is also its
  /// spelling as a function, `setImage(f, s)`: what an import prints for
  /// Lean's `Set.image f s` with `f` no λ (`Equiv.image`'s `⇑e '' s`),
  /// which before had no ProofLang spelling that read back.
  static StdEntry _image(
    String name,
    StdEntry former,
    String lean,
    List<String> imports,
  ) {
    IrTerm of(IrTerm element) => IrApp(former.term, element);
    return StdEntry(
      ref: ConstRef.std(name),
      aliases: [name],
      type: IrPi(
        const IrBinder('α', _typeU, info: BinderInfo.implicit),
        IrPi(
          const IrBinder('β', _typeV, info: BinderInfo.implicit),
          IrPi(
            const IrBinder(
              'f',
              IrPi(IrBinder('_', IrBVar(1, 'α')), IrBVar(1, 'β')),
            ),
            IrPi(
              IrBinder('s', of(const IrBVar(2, 'α'))),
              of(const IrBVar(2, 'β')),
            ),
          ),
        ),
      ),
      leanName: lean,
      kind: StdKind.function,
      leanImports: imports,
    );
  }

  static final StdEntry finsetImage = _image(
    'finsetImage',
    finset,
    'Finset.image',
    const ['Mathlib.Data.Finset.Image'],
  );

  static final StdEntry setImage = _image('setImage', set, 'Set.image', const [
    'Mathlib.Data.Set.Image',
  ]);

  static final StdEntry bigProd = _bigOperator(
    '∏',
    'finsetProd',
    'Finset.prod',
  );
  static final StdEntry bigSum = _bigOperator('∑', 'finsetSum', 'Finset.sum');

  /// Whether [ref] is `∏` or `∑`.
  static bool isBigOperator(ConstRef ref) =>
      ref == bigProd.ref || ref == bigSum.ref;

  /// Whether [t] is `atTop`, at an instance or not: the prelude's one name
  /// for a value that no argument tells the type of, so where nothing else
  /// does it is ascribed it ([fixesImplicitAlone], since 0.134.0). An
  /// extern of the kind (`atBot`) always is.
  static bool isAtTop(IrTerm t) {
    final (head, _) = appSpine(t);
    return head is IrConst && head.ref == const ConstRef.std('atTop');
  }

  /// Whether [t] is a value of the prelude that says nothing of its own type:
  /// `atTop` ([isAtTop]) or, since 0.140.0, the empty list `nil`. Its only
  /// constants with no explicit parameter and an implicit one. The Lean
  /// generator states such an argument's type where nothing else tells it:
  /// `List.rotate ([] : List α) n`, whose `α` the ProofLang may have given by
  /// name (`ListRotate{α := α}(nil, n)`), which the Lean text leaves out.
  static bool hidesItsType(IrTerm t) =>
      isAtTop(t) || appSpine(t).$1 == listNil.term;

  /// `ℕ → … → T` with [arity] natural-number arguments.
  static IrTerm _natFunction(int arity, IrTerm result) {
    var type = result;
    for (var i = 0; i < arity; i++) {
      type = IrPi(IrBinder('_', nat.term), type);
    }
    return type;
  }

  /// Number theory over ℕ (Phase 6 `NumberTheory`), each one Mathlib's
  /// definition, so statements written with them are Mathlib's statements.
  static final List<StdEntry> numberTheory = [
    StdEntry(
      ref: const ConstRef.std('Prime'),
      aliases: const ['Prime'],
      type: _natFunction(1, IrSort.prop),
      leanName: 'Nat.Prime',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Data.Nat.Prime.Defs'],
    ),
    StdEntry(
      ref: const ConstRef.std('Coprime'),
      aliases: const ['Coprime'],
      type: _natFunction(2, IrSort.prop),
      leanName: 'Nat.Coprime',
      kind: StdKind.function,
    ),
    StdEntry(
      ref: const ConstRef.std('ModEq'),
      aliases: const ['ModEq'],
      type: _natFunction(3, IrSort.prop),
      leanName: 'Nat.ModEq',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Data.Nat.ModEq'],
    ),
    StdEntry(
      ref: const ConstRef.std('totient'),
      aliases: const ['totient', 'φ'],
      type: _natFunction(1, nat.term),
      leanName: 'Nat.totient',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Data.Nat.Totient'],
    ),
    StdEntry(
      ref: const ConstRef.std('divisors'),
      aliases: const ['divisors'],
      type: _natFunction(1, _finsetOf(nat.term)),
      leanName: 'Nat.divisors',
      kind: StdKind.function,
      leanImports: const ['Mathlib.NumberTheory.Divisors'],
    ),
    StdEntry(
      ref: const ConstRef.std('factorial'),
      aliases: const ['factorial'],
      type: _natFunction(1, nat.term),
      leanName: 'Nat.factorial',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Data.Nat.Factorial.Basic'],
    ),
  ];

  static final StdEntry preorder = _class(
    'Preorder',
    'Mathlib.Order.Defs.PartialOrder',
  );
  static final StdEntry topologicalSpace = _class(
    'TopologicalSpace',
    'Mathlib.Topology.Defs.Basic',
  );

  /// `Filter(α)`: Mathlib's filters, the language of limits. At a type of
  /// any universe since 0.130.0, as are [analysis]'s constants (before,
  /// `Type` alone: Mathlib's own theorems about filters did not import).
  static final StdEntry filterType = StdEntry(
    ref: const ConstRef.std('Filter'),
    aliases: const ['Filter'],
    type: const IrPi(IrBinder('α', _typeU), _typeU),
    leanName: 'Filter',
    kind: StdKind.typeFormer,
    leanImports: const ['Mathlib.Order.Filter.Defs'],
  );

  static IrTerm _filterOf(IrTerm element) => IrApp(filterType.term, element);

  /// Analysis (Phase 6 `Analysis`/`Sequences`): limits as Mathlib states
  /// them. `Tendsto(a, atTop, nhds(L))` is "a(n) → L as n → ∞".
  static final List<StdEntry> analysis = [
    // atTop : {α} → [Preorder α] → Filter α
    StdEntry(
      ref: const ConstRef.std('atTop'),
      aliases: const ['atTop'],
      type: IrPi(
        const IrBinder('α', _typeU, info: BinderInfo.implicit),
        IrPi(
          IrBinder(
            'inst',
            IrApp(preorder.term, const IrBVar(0, 'α')),
            info: BinderInfo.instance,
          ),
          _filterOf(const IrBVar(1, 'α')),
        ),
      ),
      leanName: 'Filter.atTop',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Order.Filter.AtTopBot.Defs'],
    ),
    // nhds : {X} → [TopologicalSpace X] → X → Filter X
    StdEntry(
      ref: const ConstRef.std('nhds'),
      aliases: const ['nhds'],
      type: IrPi(
        const IrBinder('X', _typeU, info: BinderInfo.implicit),
        IrPi(
          IrBinder(
            'inst',
            IrApp(topologicalSpace.term, const IrBVar(0, 'X')),
            info: BinderInfo.instance,
          ),
          IrPi(
            const IrBinder('x', IrBVar(1, 'X')),
            _filterOf(const IrBVar(2, 'X')),
          ),
        ),
      ),
      leanName: 'nhds',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Topology.Defs.Filter'],
    ),
    // Tendsto : {α β} → (α → β) → Filter α → Filter β → Prop. Under α(0)
    // β(1): f sees α, β as BVar 1, 0 and, inside its own binder, β as 1;
    // l₁ sees α as BVar 2; l₂ sees β as BVar 2.
    StdEntry(
      ref: const ConstRef.std('Tendsto'),
      aliases: const ['Tendsto'],
      type: IrPi(
        const IrBinder('α', _typeU, info: BinderInfo.implicit),
        IrPi(
          const IrBinder('β', _typeV, info: BinderInfo.implicit),
          IrPi(
            const IrBinder(
              'f',
              IrPi(IrBinder('_', IrBVar(1, 'α')), IrBVar(1, 'β')),
            ),
            IrPi(
              IrBinder('l₁', _filterOf(const IrBVar(2, 'α'))),
              IrPi(
                IrBinder('l₂', _filterOf(const IrBVar(2, 'β'))),
                IrSort.prop,
              ),
            ),
          ),
        ),
      ),
      leanName: 'Filter.Tendsto',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Order.Filter.Defs'],
    ),
  ];

  static IrTerm _app(IrTerm f, List<IrTerm> args) {
    var t = f;
    for (final a in args) {
      t = IrApp(t, a);
    }
    return t;
  }

  static const _implicitType = BinderInfo.implicit;

  /// `{α β : Type} → (α → β) → Prop`: under α, β the function's type sees
  /// α, β as BVar 1, 0 and, inside its own binder, β as BVar 1.
  static StdEntry _functionProperty(
    String name,
    String lean,
    List<String> imports, {
    IrTerm? unfolding,
  }) => StdEntry(
    unfolding: unfolding,
    ref: ConstRef.std(name),
    aliases: [name],
    type: IrPi(
      const IrBinder('α', _type, info: _implicitType),
      IrPi(
        const IrBinder('β', _type, info: _implicitType),
        const IrPi(
          IrBinder('f', IrPi(IrBinder('_', IrBVar(1, 'α')), IrBVar(1, 'β'))),
          IrSort.prop,
        ),
      ),
    ),
    leanName: lean,
    kind: StdKind.function,
    leanImports: imports,
  );

  /// `λ {α β} (f: α → β) ↦ body`, [_functionProperty]'s binders around a
  /// definition's [body] (under them: `f` is BVar 0, `β` 1, `α` 2). For
  /// [_surjectiveUnfolding], [_bijectiveUnfolding] and (since 0.94.0)
  /// [_injectiveUnfolding].
  static IrTerm _functionPropertyLambda(IrTerm body) => IrLam(
    const IrBinder('α', _type, info: _implicitType),
    IrLam(
      const IrBinder('β', _type, info: _implicitType),
      IrLam(
        const IrBinder(
          'f',
          IrPi(IrBinder('_', IrBVar(1, 'α')), IrBVar(1, 'β')),
        ),
        body,
      ),
    ),
  );

  /// Lean's `Function.Surjective f := ∀ b, ∃ a, f a = b` (since 0.73.0).
  static final IrTerm _surjectiveUnfolding = _functionPropertyLambda(
    const IrQuant(
      IrQuantKind.forall,
      IrBinder('b', IrBVar(1, 'β')),
      null,
      IrQuant(
        IrQuantKind.exists,
        IrBinder('a', IrBVar(3, 'α')),
        null,
        IrBinary(
          IrBinaryOp.eq,
          IrApp(IrBVar(2, 'f'), IrBVar(0, 'a')),
          IrBVar(1, 'b'),
        ),
      ),
    ),
  );

  /// Lean's `Function.Injective f := ∀ ⦃a₁ a₂⦄, f a₁ = f a₂ → a₁ = a₂`
  /// (since 0.94.0), its binders strictly implicit as Lean's are: a
  /// hypothesis `h: Injective(f)` then meets an expected `(x, y: α) →
  /// f(x) = f(y) → x = y`, as Lean unfolds it
  /// (`Equiv.ofLeftInverse_eq_ofInjective`'s `λ h ↦ (hf h).injective`).
  static final IrTerm _injectiveUnfolding = _functionPropertyLambda(
    const IrQuant(
      IrQuantKind.forall,
      IrBinder('a₁', IrBVar(2, 'α'), info: BinderInfo.strictImplicit),
      null,
      IrQuant(
        IrQuantKind.forall,
        IrBinder('a₂', IrBVar(3, 'α'), info: BinderInfo.strictImplicit),
        null,
        IrBinary(
          IrBinaryOp.implies,
          IrBinary(
            IrBinaryOp.eq,
            IrApp(IrBVar(2, 'f'), IrBVar(1, 'a₁')),
            IrApp(IrBVar(2, 'f'), IrBVar(0, 'a₂')),
          ),
          IrBinary(IrBinaryOp.eq, IrBVar(1, 'a₁'), IrBVar(0, 'a₂')),
        ),
      ),
    ),
  );

  /// Lean's `Function.Bijective f := Injective f ∧ Surjective f` (since
  /// 0.73.0).
  static final IrTerm _bijectiveUnfolding = _functionPropertyLambda(
    IrBinary(
      IrBinaryOp.and,
      _app(const IrConst(ConstRef.std('Injective')), const [
        IrBVar(2, 'α'),
        IrBVar(1, 'β'),
        IrBVar(0, 'f'),
      ]),
      _app(const IrConst(ConstRef.std('Surjective')), const [
        IrBVar(2, 'α'),
        IrBVar(1, 'β'),
        IrBVar(0, 'f'),
      ]),
    ),
  );

  /// `{α : Type} → (α → α → α) → Prop`: an algebraic law of an operation. A
  /// class, as in Lean (since 0.153.0; a plain predicate before, so an
  /// instance argument `[Std.Commutative op]`, as `Finset.fold`'s, could not
  /// be written).
  static StdEntry _operationLaw(String name, String lean) => StdEntry(
    ref: ConstRef.std(name),
    aliases: [name],
    type: IrPi(
      const IrBinder('α', _type, info: _implicitType),
      const IrPi(
        IrBinder(
          'op',
          IrPi(
            IrBinder('_', IrBVar(0, 'α')),
            IrPi(IrBinder('_', IrBVar(1, 'α')), IrBVar(2, 'α')),
          ),
        ),
        IrSort.prop,
      ),
    ),
    leanName: lean,
    kind: StdKind.typeClass,
  );

  static final StdEntry fintype = _class(
    'Fintype',
    'Mathlib.Data.Fintype.Defs',
  );

  /// `outParam(α: Sort(u)) → Sort(u)` (since 0.95.0): Lean's mark on a
  /// class's output parameter (`DFunLike(F: Sort(u), α: outParam(Sort(v)),
  /// …)`), which unfolds to its argument. An `extern class` keeps it in its
  /// parameters' types, so the elaborator gives a stated instance once the
  /// class's inputs, the parameters without it, are known, as Lean's
  /// instance search does (`Elaborator._isReady`). The semantic hash erases
  /// it (`Canonical`).
  static final StdEntry outParam = StdEntry(
    ref: const ConstRef.std('outParam'),
    aliases: const ['outParam'],
    type: const IrPi(
      IrBinder('α', IrSort(LevelParam('u'))),
      IrSort(LevelParam('u')),
    ),
    leanName: 'outParam',
    kind: StdKind.function,
    unfolding: const IrLam(
      IrBinder('α', IrSort(LevelParam('u'))),
      IrBVar(0, 'α'),
    ),
  );

  /// `Decidable(p: Prop) → Type` (since 0.80.0): Lean's class of decision
  /// procedures, what [decidableEq] unfolds to. An `extern class` in
  /// imports before.
  static final StdEntry decidable = StdEntry(
    ref: const ConstRef.std('Decidable'),
    aliases: const ['Decidable'],
    type: const IrPi(IrBinder('p', IrSort.prop), _type),
    leanName: 'Decidable',
    kind: StdKind.typeClass,
  );

  /// `DecidableEq(α)`, unfolding (since 0.80.0) to Lean's definition, `(a,
  /// b: α) → Decidable(a = b)`: a decision procedure written as one
  /// (`Function.Injective.decidableEq`'s `λ a b ↦ …`) meets it.
  static final StdEntry decidableEq = StdEntry(
    ref: const ConstRef.std('DecidableEq'),
    aliases: const ['DecidableEq'],
    type: _classType,
    leanName: 'DecidableEq',
    kind: StdKind.typeClass,
    leanImports: const ['Mathlib.Order.Basic'],
    unfolding: IrLam(
      const IrBinder('α', _typeU),
      IrPi(
        const IrBinder('a', IrBVar(0, 'α')),
        IrPi(
          const IrBinder('b', IrBVar(1, 'α')),
          IrApp(
            decidable.term,
            const IrBinary(IrBinaryOp.eq, IrBVar(1, 'a'), IrBVar(0, 'b')),
          ),
        ),
      ),
    ),
  );

  /// `Matrix(m, n, α)`: m × n matrices over α, indexed by the types m, n,
  /// each at a universe of its own (since 0.136.0; all in `Type` before), as
  /// Mathlib's `Type u → Type v → Type w → Type (max u v w)`.
  static final StdEntry matrix = StdEntry(
    ref: const ConstRef.std('Matrix'),
    aliases: const ['Matrix'],
    type: const IrPi(
      IrBinder('m', _typeU),
      IrPi(
        IrBinder('n', _typeV),
        IrPi(
          IrBinder('α', _typeW),
          IrSort(
            LevelSucc(
              LevelMax(
                LevelMax(LevelParam('u'), LevelParam('v')),
                LevelParam('w'),
              ),
            ),
          ),
        ),
      ),
    ),
    leanName: 'Matrix',
    kind: StdKind.typeFormer,
    leanImports: const ['Mathlib.LinearAlgebra.Matrix.Defs'],
    // λ m n α ↦ m → n → α.
    definition: const IrLam(
      IrBinder('m', _typeU),
      IrLam(
        IrBinder('n', _typeV),
        IrLam(
          IrBinder('α', _typeW),
          IrPi(
            IrBinder('_', IrBVar(2, 'm')),
            IrPi(IrBinder('_', IrBVar(2, 'n')), IrBVar(2, 'α')),
          ),
        ),
      ),
    ),
  );

  /// Combinatorics, functions and laws, topology, linear algebra (Phase 6).
  static final List<StdEntry> moreLibrary = [
    StdEntry(
      ref: const ConstRef.std('choose'),
      aliases: const ['choose'],
      type: _natFunction(2, nat.term),
      leanName: 'Nat.choose',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Data.Nat.Choose.Basic'],
    ),
    // Transparent since 0.94.0 ([_injectiveUnfolding]); opaque before,
    // when ProofLang had no strict-implicit binders (0.77.0 added them).
    _functionProperty(
      'Injective',
      'Function.Injective',
      const [],
      unfolding: _injectiveUnfolding,
    ),
    _functionProperty(
      'Surjective',
      'Function.Surjective',
      const [],
      unfolding: _surjectiveUnfolding,
    ),
    _functionProperty('Bijective', 'Function.Bijective', const [
      'Mathlib.Logic.Function.Defs',
    ], unfolding: _bijectiveUnfolding),
    _operationLaw('Associative', 'Std.Associative'),
    _operationLaw('Commutative', 'Std.Commutative'),
    // Continuous : {X Y} [TopologicalSpace X] [TopologicalSpace Y] →
    // (X → Y) → Prop. Under X(0) Y(1) iX(2) iY(3): f's type sees X as
    // BVar 3 and, inside its binder, Y as BVar 3; iY's type sees Y as
    // BVar 1 (under X, Y, iX).
    StdEntry(
      ref: const ConstRef.std('Continuous'),
      aliases: const ['Continuous'],
      type: IrPi(
        const IrBinder('X', _type, info: _implicitType),
        IrPi(
          const IrBinder('Y', _type, info: _implicitType),
          IrPi(
            IrBinder(
              'iX',
              IrApp(topologicalSpace.term, const IrBVar(1, 'X')),
              info: BinderInfo.instance,
            ),
            IrPi(
              IrBinder(
                'iY',
                IrApp(topologicalSpace.term, const IrBVar(1, 'Y')),
                info: BinderInfo.instance,
              ),
              const IrPi(
                IrBinder(
                  'f',
                  IrPi(IrBinder('_', IrBVar(3, 'X')), IrBVar(3, 'Y')),
                ),
                IrSort.prop,
              ),
            ),
          ),
        ),
      ),
      leanName: 'Continuous',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Topology.Defs.Basic'],
    ),
    // ContinuousAt : … → (X → Y) → X → Prop; the point sees X as BVar 4.
    StdEntry(
      ref: const ConstRef.std('ContinuousAt'),
      aliases: const ['ContinuousAt'],
      type: IrPi(
        const IrBinder('X', _type, info: _implicitType),
        IrPi(
          const IrBinder('Y', _type, info: _implicitType),
          IrPi(
            IrBinder(
              'iX',
              IrApp(topologicalSpace.term, const IrBVar(1, 'X')),
              info: BinderInfo.instance,
            ),
            IrPi(
              IrBinder(
                'iY',
                IrApp(topologicalSpace.term, const IrBVar(1, 'Y')),
                info: BinderInfo.instance,
              ),
              const IrPi(
                IrBinder(
                  'f',
                  IrPi(IrBinder('_', IrBVar(3, 'X')), IrBVar(3, 'Y')),
                ),
                IrPi(IrBinder('x', IrBVar(4, 'X')), IrSort.prop),
              ),
            ),
          ),
        ),
      ),
      leanName: 'ContinuousAt',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Topology.Defs.Filter'],
    ),
    // transpose : {m n α} → Matrix m n α → Matrix n m α. Under m(0) n(1)
    // α(2) M(3): M's type is Matrix BVar2 BVar1 BVar0; the result is
    // Matrix BVar2(n) BVar3(m) BVar1(α).
    StdEntry(
      ref: const ConstRef.std('transpose'),
      aliases: const ['transpose'],
      type: IrPi(
        const IrBinder('m', _typeU, info: _implicitType),
        IrPi(
          const IrBinder('n', _typeV, info: _implicitType),
          IrPi(
            const IrBinder('α', _typeW, info: _implicitType),
            IrPi(
              IrBinder(
                'M',
                _app(matrix.term, const [
                  IrBVar(2, 'm'),
                  IrBVar(1, 'n'),
                  IrBVar(0, 'α'),
                ]),
              ),
              _app(matrix.term, const [
                IrBVar(2, 'n'),
                IrBVar(3, 'm'),
                IrBVar(1, 'α'),
              ]),
            ),
          ),
        ),
      ),
      leanName: 'Matrix.transpose',
      kind: StdKind.function,
      leanImports: const ['Mathlib.LinearAlgebra.Matrix.Defs'],
    ),
    // det : {n} [DecidableEq n] [Fintype n] {R} [CommRing R] → Matrix n n R
    // → R, in Lean's order (since 0.136.0; `R` came second before, so `det`
    // took no braces). Binders n(0) dec(1) fin(2) R(3) ring(4) M(5).
    StdEntry(
      ref: const ConstRef.std('det'),
      aliases: const ['det'],
      type: IrPi(
        const IrBinder('n', _typeU, info: _implicitType),
        IrPi(
          IrBinder(
            'dec',
            IrApp(decidableEq.term, const IrBVar(0, 'n')),
            info: BinderInfo.instance,
          ),
          IrPi(
            IrBinder(
              'fin',
              IrApp(fintype.term, const IrBVar(1, 'n')),
              info: BinderInfo.instance,
            ),
            IrPi(
              const IrBinder('R', _typeV, info: _implicitType),
              IrPi(
                const IrBinder(
                  'ring',
                  IrApp(IrConst(ConstRef.std('CommRing')), IrBVar(0, 'R')),
                  info: BinderInfo.instance,
                ),
                IrPi(
                  IrBinder(
                    'M',
                    _app(matrix.term, const [
                      IrBVar(4, 'n'),
                      IrBVar(4, 'n'),
                      IrBVar(1, 'R'),
                    ]),
                  ),
                  const IrBVar(2, 'R'),
                ),
              ),
            ),
          ),
        ),
      ),
      leanName: 'Matrix.det',
      kind: StdKind.function,
      leanImports: const ['Mathlib.LinearAlgebra.Matrix.Determinant.Basic'],
    ),
  ];

  /// `{α β} → α × β → α` (or `β`): the projections behind `p.1` / `p.2`.
  /// Under α(0) β(1): the pair's type sees α, β as BVar 1, 0; the result
  /// (under the pair too) sees α as BVar 2, β as BVar 1.
  static StdEntry _projection(
    String name,
    String lean, {
    required bool first,
  }) => StdEntry(
    ref: ConstRef.std(name),
    aliases: const [],
    // At any universes, as Lean's `Prod.fst.{u, v}` (since 0.61.0).
    type: IrPi(
      const IrBinder('α', _typeU, info: BinderInfo.implicit),
      IrPi(
        const IrBinder('β', _typeV, info: BinderInfo.implicit),
        IrPi(
          const IrBinder(
            'p',
            IrBinary(IrBinaryOp.prod, IrBVar(1, 'α'), IrBVar(0, 'β')),
          ),
          first ? const IrBVar(2, 'α') : const IrBVar(1, 'β'),
        ),
      ),
    ),
    leanName: lean,
    kind: StdKind.function,
  );

  static final StdEntry fst = _projection('fst', 'Prod.fst', first: true);
  static final StdEntry snd = _projection('snd', 'Prod.snd', first: false);

  static final StdEntry string = StdEntry(
    ref: const ConstRef.std('String'),
    aliases: const ['String'],
    type: _type,
    leanName: 'String',
    kind: StdKind.type,
  );

  /// The order and lattice operators' classes (since 0.75.0): what an
  /// explicit instance of `≤`, `<`, `max` or `min` is
  /// ([instanceForms]). Lean's own, `LE.{u} (α : Type u)`.
  static final List<StdEntry> operatorClasses = [
    for (final c in const ['LE', 'LT', 'Max', 'Min'])
      _class(c, 'Mathlib.Order.Basic'),
  ];

  /// The ProofLang name of an operator → its form at an explicit instance
  /// (since 0.75.0, `doc/language_spec.md` §5.3): Lean's class field with
  /// its own binders, `LE.le {α : Type u} [self : LE α] (a b : α) : Prop`,
  /// so `le{i}(a, b)` is `@LE.le _ i a b` by position. Reached only with
  /// braces (no alias: `le(a, b)` is no second spelling of `a ≤ b`, and
  /// `max(a, b)` stays the prelude's [max] at the instance search finds).
  static final Map<String, StdEntry> instanceForms = {
    for (final (name, cls, relation) in const [
      ('le', 'LE', true),
      ('lt', 'LT', true),
      ('max', 'Max', false),
      ('min', 'Min', false),
    ])
      name: StdEntry(
        ref: ConstRef.std('$cls.${name.toLowerCase()}'),
        aliases: const [],
        type: _classFieldType(cls, relation: relation),
        leanName: '$cls.$name',
        kind: StdKind.function,
        leanImports: const ['Mathlib.Order.Basic'],
      ),
  };

  /// The functions that take an explicit instance under their own name
  /// (since 0.130.0): `nhds{t}(x)`, at one of two topologies. Their
  /// parameters are the Lean constant's, in its order, so the generated
  /// `@nhds _ t x` gives each by position. `det` too since 0.136.0, whose
  /// order differed from Lean's before. For [takesInstance].
  static final Set<ConstRef> _instanceFunctions = {
    for (final name in const [
      'atTop',
      'nhds',
      'Continuous',
      'ContinuousAt',
      'det',
    ])
      ConstRef.std(name),
  };

  /// Whether the prelude's [ref] may be given its instance in braces: one of
  /// [_instanceFunctions] or [instanceForms]' forms.
  static bool takesInstance(ConstRef ref) =>
      _instanceFunctions.contains(ref) ||
      instanceForms.values.any((e) => e.ref == ref);

  /// `{α: Type(u)} → [self: cls(α)] → α → α → R`, `R` `Prop` for a
  /// [relation], else `α`: a binary operator's class field. For
  /// [instanceForms].
  static IrTerm _classFieldType(String cls, {required bool relation}) => IrPi(
    const IrBinder('α', _typeU, info: BinderInfo.implicit),
    IrPi(
      IrBinder(
        'self',
        IrApp(IrConst(ConstRef.std(cls)), const IrBVar(0, 'α')),
        info: BinderInfo.instance,
      ),
      IrPi(
        const IrBinder('a', IrBVar(1, 'α')),
        IrPi(
          const IrBinder('b', IrBVar(2, 'α')),
          relation ? IrSort.prop : const IrBVar(3, 'α'),
        ),
      ),
    ),
  );

  static final List<StdEntry> entries = List.unmodifiable([
    nat,
    int_,
    rat,
    real,
    complex,
    set,
    finset,
    range,
    card,
    filter,
    finsetImage,
    setImage,
    bigProd,
    bigSum,
    ...numberTheory,
    preorder,
    topologicalSpace,
    filterType,
    ...analysis,
    fst,
    snd,
    fintype,
    decidable,
    decidableEq,
    outParam,
    matrix,
    ...moreLibrary,
    string,
    StdEntry(
      ref: const ConstRef.std('gcd'),
      aliases: const ['gcd'],
      type: IrPi(
        IrBinder('a', nat.term),
        IrPi(IrBinder('b', nat.term), nat.term),
      ),
      leanName: 'Nat.gcd',
      kind: StdKind.function,
    ),
    StdEntry(
      ref: const ConstRef.std('List'),
      aliases: const ['List'],
      // At any universe, as Lean's `List.{u}` (since 0.61.0), with its
      // constructors and inductive declaration below.
      type: _classType,
      leanName: 'List',
      kind: StdKind.typeFormer,
    ),
    listNil,
    listCons,
    StdEntry(
      ref: const ConstRef.std('Fin'),
      aliases: const ['Fin'],
      type: IrPi(IrBinder('n', nat.term), _type),
      leanName: 'Fin',
      kind: StdKind.typeFormer,
    ),
    StdEntry(
      ref: const ConstRef.std('sqrt'),
      aliases: const ['sqrt'],
      type: IrPi(IrBinder('x', real.term), real.term),
      leanName: 'Real.sqrt',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Analysis.Real.Sqrt'],
    ),
    StdEntry(
      ref: const ConstRef.std('max'),
      aliases: const ['max'],
      type: _polymorphic(2),
      leanName: 'max',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Order.Basic'],
    ),
    StdEntry(
      ref: const ConstRef.std('min'),
      aliases: const ['min'],
      type: _polymorphic(2),
      leanName: 'min',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Order.Basic'],
    ),
    StdEntry(
      ref: const ConstRef.std('inv'),
      aliases: const ['inv'],
      type: _polymorphic(1),
      leanName: 'Inv.inv',
      kind: StdKind.function,
      leanImports: const ['Mathlib.Algebra.Group.Basic'],
    ),
    for (final (c, import) in const [
      ('Monoid', 'Mathlib.Algebra.Group.Basic'),
      ('CommMonoid', 'Mathlib.Algebra.Group.Basic'),
      ('AddMonoid', 'Mathlib.Algebra.Group.Basic'),
      ('AddCommMonoid', 'Mathlib.Algebra.Group.Basic'),
      ('Group', 'Mathlib.Algebra.Group.Basic'),
      ('CommGroup', 'Mathlib.Algebra.Group.Basic'),
      ('AddGroup', 'Mathlib.Algebra.Group.Basic'),
      ('AddCommGroup', 'Mathlib.Algebra.Group.Basic'),
      ('Ring', 'Mathlib.Algebra.Ring.Basic'),
      ('CommRing', 'Mathlib.Algebra.Ring.Basic'),
      ('Field', 'Mathlib.Algebra.Field.Basic'),
      ('PartialOrder', 'Mathlib.Order.Basic'),
      ('LinearOrder', 'Mathlib.Order.Basic'),
    ])
      _class(c, import),
    ...operatorClasses,
    ...instanceForms.values,
  ]);

  /// `List(α)` at the bound variable [index]: a constructor's types below.
  static IrTerm _listAt(int index) =>
      IrApp(const IrConst(ConstRef.std('List')), IrBVar(index, 'α'));

  /// `nil: {α: Type(u)} → List(α)`, Lean's `List.nil` (`[]`).
  static final listNil = StdEntry(
    ref: const ConstRef.std('List.nil'),
    aliases: const ['nil', 'List.nil'],
    type: IrPi(
      const IrBinder('α', _typeU, info: BinderInfo.implicit),
      _listAt(0),
    ),
    leanName: 'List.nil',
    kind: StdKind.function,
  );

  /// `cons: {α: Type(u)} → (head: α) → (tail: List(α)) → List(α)`, Lean's
  /// `List.cons` (`head :: tail`).
  static final listCons = StdEntry(
    ref: const ConstRef.std('List.cons'),
    aliases: const ['cons', 'List.cons'],
    type: IrPi(
      const IrBinder('α', _typeU, info: BinderInfo.implicit),
      IrPi(
        const IrBinder('head', IrBVar(0, 'α')),
        IrPi(IrBinder('tail', _listAt(1)), _listAt(2)),
      ),
    ),
    leanName: 'List.cons',
    kind: StdKind.function,
  );

  /// The prelude's inductive types, by their type's ref: what `match`, the
  /// nested-type machinery and the native build read from an inductive
  /// declaration (since 0.59.0 `List`, whose constructors are [listNil]
  /// and [listCons]). Lean's own types: nothing is generated for them.
  static final Map<ConstRef, IrInductive> inductives = {
    const ConstRef.std('List'): IrInductive(
      const ConstRef.std('List'),
      params: const [
        IrContextEntry(IrBinder('α', _typeU), ContextKind.variable),
      ],
      type: _typeU,
      constructors: [
        IrConstructor('nil', const []),
        IrConstructor('cons', [
          const IrContextEntry(
            IrBinder('head', IrBVar(0, 'α')),
            ContextKind.variable,
          ),
          IrContextEntry(IrBinder('tail', _listAt(1)), ContextKind.variable),
        ]),
      ],
    ),
  };

  /// The constructors of [inductives] → their type (`List.cons` → `List`),
  /// each a std entry ([listNil], [listCons]). The one place that names
  /// them: the environment's constructor owners, and the native
  /// compilation of their terms and of `match`es through them, read it.
  static final Map<ConstRef, ConstRef> inductiveConstructors = {
    for (final MapEntry(key: type, value: d) in inductives.entries)
      for (final c in d.constructors)
        ConstRef.std('${type.name}.${c.name}'): type,
  };

  /// `Prop` and `Type` are sorts, not constants.
  static const Map<String, IrSort> sorts = {
    'Prop': IrSort.prop,
    'Type': IrSort.type,
  };

  static final Map<String, StdEntry> _byAlias = {
    for (final e in entries)
      for (final a in e.aliases) a: e,
  };

  static final Map<ConstRef, StdEntry> _byRef = {
    for (final e in entries) e.ref: e,
  };

  static StdEntry? lookup(String name) => _byAlias[name];

  static StdEntry? byRef(ConstRef ref) => _byRef[ref];

  /// Whether [name] is provided by the prelude (as a constant or a sort).
  static bool provides(String name) =>
      _byAlias.containsKey(name) || sorts.containsKey(name);

  /// The identity (`std:name`) of an extern naming the Lean constant
  /// [leanName] at [type] (its parameters closed over its result, instance
  /// entries as instance binders) when a prelude entry is that constant at
  /// that type, else null: such an extern *is* the entry, so `extern
  /// NatPrime(p ∈ ℕ) → Prop = Nat.Prime` and `Prime` hash alike. Not the
  /// operators' forms at an explicit instance ([instanceForms]), which the
  /// importer hashes as externs.
  ///
  /// Shared (since 0.90.0) by the elaborator, for every extern it reads,
  /// and the importer, for an extern it creates for a constant a prelude
  /// entry stands for (`Set.image` applied short, `SetImage(f)`), so the
  /// self-check compares like with like.
  static String? identityOfExtern(String leanName, IrTerm type) {
    for (final e in entries) {
      if (instanceForms.containsValue(e)) continue;
      if (e.leanName == leanName && e.type == type) return 'std:${e.ref.name}';
    }
    return null;
  }
}
