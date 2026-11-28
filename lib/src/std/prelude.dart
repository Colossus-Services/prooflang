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
    string,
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
