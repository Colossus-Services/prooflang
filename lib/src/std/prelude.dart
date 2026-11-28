// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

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

  const StdEntry({
    required this.ref,
    required this.aliases,
    required this.type,
    required this.leanName,
    required this.kind,
    this.numericRank,
    this.leanImports = const [],
  });

  IrConst get term => IrConst(ref);
}

/// The edition-1 prelude. Deliberately small: each entry is a commitment
/// that Phase 3 must map faithfully to Mathlib, and the `lean`-tagged CI job
/// checks every [StdEntry.leanName] with `#check` (`doc/lean_backend.md` §7).
abstract final class Prelude {
  static const _type = IrSort.type;

  static const _typeToType = IrPi(IrBinder('α', _type), _type);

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

  static StdEntry _class(String name, String import) => StdEntry(
    ref: ConstRef.std(name),
    aliases: [name],
    type: _typeToType,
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
    type: _typeToType,
    leanName: 'Set',
    kind: StdKind.typeFormer,
    leanImports: const ['Mathlib.Data.Set.Basic'],
  );

  /// `Finset(α)`: finite sets, with membership, `card`, filters
  /// `{x ∈ S | P}` and big operators `∏`/`∑` over them.
  static final StdEntry finset = StdEntry(
    ref: const ConstRef.std('Finset'),
    aliases: const ['Finset'],
    type: _typeToType,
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
      const IrBinder('α', _type, info: BinderInfo.implicit),
      IrPi(IrBinder('s', _finsetOf(const IrBVar(0, 'α'))), nat.term),
    ),
    leanName: 'Finset.card',
    kind: StdKind.function,
    leanImports: const ['Mathlib.Data.Finset.Card'],
  );

  /// The filter behind `{x ∈ S | P}` for a finite S:
  /// `{α} → (α → Prop) → Finset α → Finset α`. Lean's `Finset.filter`
  /// also takes a decidability instance, which Lean infers at each use.
  static final StdEntry filter = StdEntry(
    ref: const ConstRef.std('filter'),
    aliases: const [],
    type: IrPi(
      const IrBinder('α', _type, info: BinderInfo.implicit),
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
  static StdEntry _bigOperator(String name, String lean) => StdEntry(
    ref: ConstRef.std(name),
    aliases: const [],
    type: IrPi(
      const IrBinder('α', _type, info: BinderInfo.implicit),
      IrPi(
        const IrBinder('β', _type, info: BinderInfo.implicit),
        IrPi(
          IrBinder('s', _finsetOf(const IrBVar(1, 'α'))),
          const IrPi(
            IrBinder('f', IrPi(IrBinder('_', IrBVar(2, 'α')), IrBVar(2, 'β'))),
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
  static StdEntry _image(
    String name,
    StdEntry former,
    String lean,
    List<String> imports,
  ) {
    IrTerm of(IrTerm element) => IrApp(former.term, element);
    return StdEntry(
      ref: ConstRef.std(name),
      aliases: const [],
      type: IrPi(
        const IrBinder('α', _type, info: BinderInfo.implicit),
        IrPi(
          const IrBinder('β', _type, info: BinderInfo.implicit),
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

  static final StdEntry bigProd = _bigOperator('∏', 'Finset.prod');
  static final StdEntry bigSum = _bigOperator('∑', 'Finset.sum');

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

  /// `Filter(α)`: Mathlib's filters, the language of limits.
  static final StdEntry filterType = StdEntry(
    ref: const ConstRef.std('Filter'),
    aliases: const ['Filter'],
    type: _typeToType,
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
        const IrBinder('α', _type, info: BinderInfo.implicit),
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
        const IrBinder('X', _type, info: BinderInfo.implicit),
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
        const IrBinder('α', _type, info: BinderInfo.implicit),
        IrPi(
          const IrBinder('β', _type, info: BinderInfo.implicit),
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
    type: IrPi(
      const IrBinder('α', _type, info: BinderInfo.implicit),
      IrPi(
        const IrBinder('β', _type, info: BinderInfo.implicit),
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
      type: _typeToType,
      leanName: 'List',
      kind: StdKind.typeFormer,
    ),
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
  ]);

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
}
