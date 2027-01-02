// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Where Lean's instance search finds a cast from ℕ (`NatCast`) or from ℤ
/// (`IntCast`), so `(n: R)` is Lean's `↑n` (since 0.136.0). Read off Lean
/// itself: each class of one type in Mathlib was asked for `NatCast R` and
/// `IntCast R`, and `(↑n : T)` elaborated at each type below. For the
/// elaborator's ascriptions.
///
/// Closed lists, by Lean name: a class or a type missing here refuses the
/// cast, which Lean would accept, and never the other way round.
abstract final class NumberCasts {
  /// The classes over one type that give it `NatCast` but not `IntCast`.
  static const _naturalOnlyClasses = {
    'NatCast',
    'AddMonoidWithOne',
    'AddCommMonoidWithOne',
    'NonAssocSemiring',
    'NonAssocCommSemiring',
    'Semiring',
    'CommSemiring',
    'IdemSemiring',
    'IdemCommSemiring',
    'KleeneAlgebra',
    'DivisionSemiring',
    'Semifield',
  };

  /// The classes over one type that give it `IntCast`; all but `IntCast`
  /// itself give it `NatCast` too.
  static const _integerClasses = {
    'IntCast',
    'AddGroupWithOne',
    'AddCommGroupWithOne',
    'NonAssocRing',
    'NonAssocCommRing',
    'Ring',
    'CommRing',
    'BooleanRing',
    'EuclideanDomain',
    'DivisionRing',
    'Field',
    'SeminormedRing',
    'SeminormedCommRing',
    'NormedRing',
    'NormedCommRing',
    'NormedDivisionRing',
    'NormedField',
    'NontriviallyNormedField',
    'DenselyNormedField',
    'CStarAlgebra',
    'CommCStarAlgebra',
    'RCLike',
  };

  static final Set<String> _naturalClasses = {
    ..._naturalOnlyClasses,
    ..._integerClasses.where((c) => c != 'IntCast'),
  };

  /// The classes that give their type a cast from ℤ ([fromInteger]), else
  /// from ℕ.
  static Set<String> classes({required bool fromInteger}) =>
      fromInteger ? _integerClasses : _naturalClasses;

  /// The types with a cast from ℕ, whatever their arguments; of these, only
  /// [_integerTypes] have one from ℤ.
  static const _naturalTypes = {
    'ENat',
    'NNReal',
    'ENNReal',
    'EReal',
    'NNRat',
    'ZMod',
    'Cardinal',
    'Ordinal',
    // Since 0.162.0.
    'Num',
    'ZNum',
    'NumberField.RingOfIntegers',
  };

  static const _integerTypes = {'ZMod', 'ZNum', 'NumberField.RingOfIntegers'};

  /// The types with a cast wherever their last argument has one, from ℕ and
  /// from ℤ (`OrderDual.instNatCast`, `MulOpposite.instIntCast`).
  static const _wrappers = {'OrderDual', 'MulOpposite'};

  /// The types with a cast from ℕ, but none from ℤ, wherever their argument
  /// has one from ℕ (since 0.138.0, `WithBot.instNatCast`): a polynomial's
  /// degree is a `WithBot ℕ`.
  static const _naturalWrappers = {'WithBot', 'WithTop'};

  /// The types over a semiring that have a cast from ℕ, and one from ℤ where it
  /// is a ring ([ringClasses]), since 0.138.0: at which of their arguments that
  /// semiring's type is, its instance being the last. The [exponents] of some
  /// must be of a class too.
  static const _algebras = {
    'Polynomial': (coefficients: 0, arguments: 2),
    // Since 0.162.0.
    'MvPolynomial': (coefficients: 1, arguments: 3),
    'AddMonoidAlgebra': (coefficients: 0, arguments: 3),
    'MonoidAlgebra': (coefficients: 0, arguments: 3),
  };

  /// The classes one of which the exponents, the second argument, of each of
  /// these [_algebras] must be of, for its `1` (since 0.162.0): a zero that adds,
  /// or a `1` that multiplies.
  static const _exponentClasses = {
    'AddMonoidAlgebra': {
      'AddZeroClass',
      'AddMonoid',
      'AddCommMonoid',
      'AddGroup',
      'AddCommGroup',
    },
    'MonoidAlgebra': {
      'MulOneClass',
      'Monoid',
      'CommMonoid',
      'Group',
      'CommGroup',
    },
  };

  /// The types with both casts where their first argument is a ring, and none
  /// where it is only a semiring (since 0.162.0, `Quaternion.instRing`).
  static const _overRings = {'Quaternion'};

  /// The [_integerClasses] that give their type a `Ring`, which the cast from
  /// ℤ to the [_algebras] needs: with a `Semiring` and one of the others
  /// (`[Semiring R] [IntCast R]`), Lean finds none.
  static final Set<String> ringClasses = _integerClasses.difference(const {
    'IntCast',
    'AddGroupWithOne',
    'AddCommGroupWithOne',
    'NonAssocRing',
    'NonAssocCommRing',
  });

  /// The classes that give their type a `Semiring` but no `Ring`: beside one
  /// of the [ringClasses], either may be the semiring a polynomial is over.
  static final Set<String> semiringOnlyClasses = _naturalOnlyClasses.difference(
    const {
      'NatCast',
      'AddMonoidWithOne',
      'AddCommMonoidWithOne',
      'NonAssocSemiring',
      'NonAssocCommSemiring',
    },
  );

  /// The classes over one type, beside [_naturalClasses] and
  /// [_integerClasses] but the bare `NatCast` and `IntCast`, that give it a
  /// zero.
  static const _zeroClasses = {
    'Zero',
    'AddZeroClass',
    'AddMonoid',
    'AddCommMonoid',
    'AddGroup',
    'AddCommGroup',
    'MulZeroClass',
    'NonUnitalNonAssocSemiring',
  };

  /// The classes that give their type a zero, which a matrix's cast needs of
  /// its entries (`Matrix.instNatCastOfZero`).
  static final Set<String> zeroClasses = {
    ..._zeroClasses,
    ..._naturalClasses.where((c) => c != 'NatCast'),
  };

  /// The classes that give their type decidable equality, which a matrix's
  /// cast needs of its indices.
  static const decidableClasses = {'DecidableEq', 'LinearOrder'};

  /// The type constants with decidable equality, but the number types.
  static const decidableTypes = {'Fin', 'Bool'};

  /// The Mathlib modules of the cast instances of the types that are no
  /// class's: a matrix, a function type (`''`), the [_wrappers] and the
  /// [_naturalWrappers], by the Lean name of the type. The generated Lean
  /// imports them for a cast there. A polynomial's is in its own module.
  static const instanceModules = {
    'Matrix': ['Mathlib.Data.Matrix.Diagonal'],
    '': ['Mathlib.Data.Int.Cast.Pi', 'Mathlib.Data.Nat.Cast.Pi'],
    'OrderDual': ['Mathlib.Algebra.Order.Ring.Synonym'],
    'MulOpposite': ['Mathlib.Algebra.Ring.Opposite'],
    'WithBot': ['Mathlib.Algebra.Order.Monoid.Unbundled.WithTop'],
    'WithTop': ['Mathlib.Algebra.Order.Monoid.Unbundled.WithTop'],
    'MvPolynomial': ['Mathlib.Algebra.MvPolynomial.CommRing'],
    'Num': ['Mathlib.Data.Num.Lemmas'],
    'ZNum': ['Mathlib.Data.Num.ZNum'],
  };

  /// Whether the type constant [lean] has a cast of its own.
  static bool isCastType(String? lean, {required bool fromInteger}) =>
      (fromInteger ? _integerTypes : _naturalTypes).contains(lean);

  /// Whether the type constant [lean] has the cast from ℤ ([fromInteger]),
  /// else from ℕ, that its argument has.
  static bool isCastWrapper(String? lean, {required bool fromInteger}) =>
      _wrappers.contains(lean) ||
      !fromInteger && _naturalWrappers.contains(lean);

  /// How the type constant [lean] is over its semiring, when it is one of the
  /// [_algebras]: null for any other.
  static ({int coefficients, int arguments})? algebra(String? lean) =>
      _algebras[lean];

  /// The classes of [_exponentClasses] for the type constant [lean]; null where
  /// its other arguments may be anything.
  static Set<String>? exponents(String? lean) => _exponentClasses[lean];

  /// Whether the type constant [lean] is one of those [_overRings].
  static bool isOverRing(String? lean) => _overRings.contains(lean);
}
