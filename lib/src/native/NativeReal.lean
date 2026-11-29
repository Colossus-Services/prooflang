/-
Copyright © 2026 Graciliano M. P. All rights reserved.
This code is governed by the Apache License, Version 2.0.
Please refer to the LICENSE and AUTHORS files for details.

The ℝ facts `build --native` proves with, as theorems Lean elaborates once,
when `tool/native_snapshot.dart --mathlib` writes
`mathlib_snapshot.plcert.gz`. Its imports also bring the sets and `sqrt`
that snapshot carries.

Each one is a Mathlib lemma instantiated at ℝ. Lean's instance search
fills in the lemma's many class arguments (`Semiring ℝ`, `PosMulMono ℝ`,
…) here, so the native prover can apply the fact by first-order matching
against goals stated with ℝ's own instances (`Real.instLE`, `Real.instMul`,
…), the way the native elaborator writes them.

Nothing here is trusted: the snapshot carries the proofs, and ProofLang's
kernel re-checks them on every native build. They are theorems, so they
add no meaning to a statement: offline verification needs no pins for
them.
-/
-- The path the code generator imports ℝ by (`Prelude.real`); the old
-- `Mathlib.Data.Real.Basic` is deprecated in Mathlib v4.36.0.
import Mathlib.Basic.Real.Basic
-- Sets and `Real.sqrt`, as `Prelude.set` and `sqrt` import them.
import Mathlib.Data.Set.Basic
import Mathlib.Analysis.Real.Sqrt
-- `Nat.Prime`, for projects naming it (`extern NatPrime = Nat.Prime`),
-- with factorials and the infinitude of primes.
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic
-- Finite sets, their products, congruences and the totient, as Euler's
-- proof imports them.
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace ProofLang.Native.Real

theorem sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := _root_.sq_nonneg x

theorem mul_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  _root_.mul_nonneg hx hy

theorem le_trans {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  _root_.le_trans h1 h2

theorem le_refl (x : ℝ) : x ≤ x := _root_.le_refl x

theorem add_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y :=
  _root_.add_nonneg hx hy

theorem mul_self_nonneg (x : ℝ) : 0 ≤ x * x := _root_.mul_self_nonneg x

theorem mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  _root_.mul_pos hx hy

theorem add_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x + y :=
  _root_.add_pos hx hy

theorem lt_trans {x y z : ℝ} (h1 : x < y) (h2 : y < z) : x < z :=
  _root_.lt_trans h1 h2

theorem lt_of_lt_of_le {x y z : ℝ} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  _root_.lt_of_lt_of_le h1 h2

theorem lt_of_le_of_lt {x y z : ℝ} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  _root_.lt_of_le_of_lt h1 h2

end ProofLang.Native.Real
