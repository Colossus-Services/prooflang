// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// The Lean → ProofLang → Lean round trip (`doc/lean_backend.md` §6), over
/// whole Mathlib modules: every theorem and definition `import-lean --all`
/// can express is imported (its printed ProofLang self-checked against
/// Lean's terms), and then `verify` compiles the ProofLang back to Lean,
/// where each statement must be the original's — the proofs cite the
/// originals, so the kernel confirms it.
///
/// The counts are pinned (Mathlib is pinned too): a change means the
/// importer gained or lost coverage, which a reviewer should see.
void main() {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  Future<(int, String)> run(List<String> args) async {
    final out = StringBuffer();
    final err = StringBuffer();
    final code = await runCli(args, out: out, err: err);
    return (code, '$out$err');
  }

  const modules = <String, ({int theorems, int definitions})>{
    // Includes `eq_of_dist_eq_zero`: only Lean's generated `eq_<n>` names
    // are skipped, not every theorem starting with `eq_`. All 21 theorems:
    // `dist_eq_max_sub_min` needs the classes `Max`/`Min` as `extern class`.
    'Mathlib.Data.Nat.Dist': (theorems: 21, definitions: 1),
    // Two definitions: `ascFactorialBinary` (well-founded, `._unary` helper
    // skipped) joins `descFactorialBinary`'s family.
    'Mathlib.Data.Nat.Factorial.Basic': (theorems: 71, definitions: 2),
    // Universe-polymorphic throughout (`Sort u_1`, `Type u`); the rest of
    // the module is dropped by the bulk import's self-check and reported.
    // 100 until 0.51.0: since 0.52.0 a dependent implicit argument solved by
    // pattern unification (`Function.swap`'s `φ`), and universe-polymorphic
    // constants used at other levels. 154 since 0.57.0: implicit arguments
    // after the explicit ones, and prelude classes flexible in universe.
    // 157 and 6 definitions since 0.60.0: `Set` at any universe, and
    // instances of classes outside the prelude as `extern class`. 159 and
    // 8 since 0.61.0: pairs as `α × β`, `List` at any universe. 163 since
    // 0.63.0: applications whose implicit arguments only instance search
    // fixes print with their type. 165 since 0.64.0: quoted Lean names
    // (`Bool.true`), `autoParam` erased. 183 since 0.65.0: the
    // definitions statements use where Lean unfolds them are transparent
    // externs (`extern … unfolds to body`), and a pattern over parameters
    // (`?β x` against `α`) solves a coercion's dependent result type. 7
    // definitions: `Function.eval`, reducible, is such an extern; not
    // `Function.extend`, whose `dite` takes a classical instance.
    // 186 since 0.69.0: the checker backtracks, has η, and solves a
    // coercion's result family at a value (constant approximation). 201
    // since 0.71.0, as Logic.Basic, and 8 definitions. 205 and 9 since
    // 0.73.0: a hypothesis whose type unfolds to a function's is applied
    // (`h: Surjective(f)` to `b`, so `surjInv` and what uses it), and
    // `Bijective` meets `∧`; Lean's generated `congr_simp` and `hcongr_N`
    // lemmas are skipped. 206 since 0.75.0: an instance search may miss is
    // stated (`invFun{⟨a⟩}`, `apply_invFun_apply`). 210 since 0.76.0: a
    // bare `Not` is `λ p ↦ ¬p` (`Function.not_injective` and siblings).
    // 211 since 0.79.0: an implicit Π type, `{a: α} → …`
    // (`Function.pred_update`).
    // 14 definitions since 0.80.0: `DecidableEq(α)` unfolds to a decision
    // procedure (`Function.Injective.decidableEq` and others).
    // 216 since 0.82.0: eliminators, their motive stated (`EqRec{motive :=
    // …}`: `LeftInverse.eq_rec_eq`, `eq_rec_on_eq`, `eq_rec_inj`,
    // `eq_rec_on_bijective`, `Option.rec_update`); `Function.update`, whose
    // body now converts but does not check, stays an extern.
    // 217 since 0.83.0: `∈` at Lean's `Option` instance
    // (`injective_of_isPartialInv_right`).
    'Mathlib.Logic.Function.Basic': (theorems: 217, definitions: 14),
    // Since 0.52.0 (0.51.0 imported 139 of its theorems):
    // inductive predicates' motives (`(x: α) → … → Prop`), partially
    // applied `Eq` and `Ne`, and the two above. Not: what uses an eliminator
    // (`casesOn`, `recOn`) or takes a premise with implicit binders.
    // 167 since 0.60.0, as Function.Basic.
    // 171 since 0.77.0: a premise with implicit binders, `∀ {a}:`
    // (`Relation.TransGen.head_induction_on`, `Acc.of_downward_closed`).
    // 173 since 0.79.0: implicit Π types (both `trans_induction_on`).
    // 5 definitions since 0.112.0: `SymmGen`, which the module's own
    // instances are keyed on, is the Lean constant, an extern.
    'Mathlib.Logic.Relation': (theorems: 173, definitions: 5),
    // Since 0.57.0 (0.56.0 imported 33 of its theorems): the prelude's
    // classes at any universe (`LinearOrder(β)`, `β: Type(u)`), instance
    // arguments after the explicit ones, η-expansion binders named apart.
    // Not: a premise with implicit binders, an operator two instances in
    // scope may provide, or one at an instance built from the arguments.
    // 195 since 0.60.0: an explicit binder of a class (`(x : LE α)`) is an
    // instance entry, as it reads back. 199 since 0.61.0, as Function.Basic.
    // Not (since 0.63.0, with the reason): an extern at one of two instance
    // binders (`Preorder.toLE_injective_iff`'s `@Preorder.toLE α a₁`).
    // 213 and 2 definitions since 0.71.0, as Logic.Basic. 233 since 0.75.0:
    // an instance search may miss is stated, `le{x}(a, b)`, `toLE{a₁}`
    // (`LE.ext`, `Preorder.toLE_injective_iff`), and a theorem named `le`
    // (`LT.lt.le`) is `lt_le`, no longer shadowing `le{x}`.
    // 234 since 0.77.0: implicit `∀` binders and implicit class
    // parameters.
    // 237 and 3 since 0.78.0: a constant used as a function of its
    // instance is `λ i ↦ PreorderToLE{i}` (`Preorder.toLE_injective` and
    // siblings), and a definition unfolds in the checker
    // (`Order.Preimage.decidable`).
    // 238 since 0.80.0: an instance after an explicit parameter, stated
    // after the call (`compare_of_injective_eq_compareOfLessAndEq`;
    // `Function.Injective.linearOrder`, no longer refused, is an extern:
    // its body does not convert).
    // 240 since 0.83.0: a pointwise `\` at a function type, with Lean's
    // `Pi.instSDiff` (`Pi.sdiff_def`, `Pi.sdiff_apply`).
    // 2 definitions since 0.112.0: `Order.Preimage`, which the module's own
    // instances are keyed on, is the Lean constant, an extern.
    'Mathlib.Order.Basic': (theorems: 240, definitions: 2),
    // Since 0.60.0 (0.59.0 imported 13 of its theorems): an instance of a
    // class outside the prelude (`SemilatticeSup α`) is an `extern class`,
    // so `max` (Mathlib's `⊔`) finds it by Lean's search; a theorem named
    // like a prelude constant (`Monotone.max`) keeps its namespace; `Set`
    // at any universe. Not: `max`/`min` at an instance built from the
    // arguments (`Subtype.semilatticeSup`). 97 since 0.61.0 (pairs). 99
    // since 0.65.0, as Function.Basic. 103 since 0.69.0, as Function.Basic.
    // 107 since 0.71.0, as Logic.Basic. 111 since 0.74.0: a coercion's
    // result family solved by approximation is the other side as written
    // (`toDual_sup`'s `⇑toDual (a ⊔ b) : αᵒᵈ`), not unfolded first. 119
    // since 0.75.0: `max{i}(a, b)` at an instance built from the arguments
    // (`Function.update_sup`) or one of two (the `ext` lemmas).
    // 121 since 0.77.0: a premise `∀ ⦃x, y: α⦄:` (`Subtype.coe_sup`,
    // `coe_inf`).
    // 123 since 0.79.0: a hypothesis `Psup: ∀ ⦃x, y⦄: …` applied,
    // `Psup(hx, hy)` (`Subtype.mk_sup_mk`, `mk_inf_mk`).
    'Mathlib.Order.Lattice': (theorems: 123, definitions: 0),
    // Since 0.61.0 (0.60.0 wrote nothing: one set builder had no ProofLang
    // spelling, which stopped the whole import): `{x: T | P}` prints, a
    // declaration that cannot be printed is dropped on its own, `p.1`
    // and `p.2` of a pair, `List` at any universe, `outParam` erased. 123
    // since 0.63.0 (90 before): the order dual's coercions (`DFunLike.coe`,
    // whose types only instance search fixes) print with their type. 139
    // since 0.65.0: a set at `α` used at `OrderDual(α)`, equal by unfolding
    // `OrderDual`, now a transparent extern (`unfolds to α`).
    'Mathlib.Order.Monotone.Basic': (theorems: 139, definitions: 0),
    // Since 0.61.0: Lean's `Prod α β` is ProofLang's `α × β`. 41 since
    // 0.63.0, as Function.Basic. 49 since 0.74.0: an unapplied `Prod.fst`
    // (`Injective Prod.fst`, `Prod.fst ∘ f`) is `λ p ↦ p.1`, not an extern.
    'Mathlib.Data.Prod.Basic': (theorems: 49, definitions: 1),
    // Since 0.64.0 (0.63.0 imported 9 of its theorems): a Lean name with
    // a part that is no ProofLang identifier is quoted (`extern BoolTrue →
    // Bool = "Bool.true"`).
    // 63 since 0.73.0: Lean's generated `Decidable.decide.hcongr_2` is
    // skipped, as every generated congruence lemma.
    // 64 since 0.77.0: implicit `∀` binders and implicit class
    // parameters.
    'Mathlib.Data.Bool.Basic': (theorems: 64, definitions: 3),
    // Since 0.64.0: linear orders' definitions (`min`, `max`, `compare`).
    // Not: their eliminators (`casesOn`), nor an order two instances may
    // provide.
    // 2 definitions since 0.73.0: Lean's generated `LinOrd.noConfusion`,
    // `noConfusionType` and `ctorIdx` are skipped.
    'Mathlib.Order.Defs.LinearOrder': (theorems: 73, definitions: 2),
    // Since 0.65.0 (0.64.0 imported 56 of its theorems, and verified none
    // of them): `Function.RightInverse` and `LeftInverse` unfold (`symm`
    // passes `right_inv` as `left_inv`), `Equiv.Perm` (an `abbrev`) stays
    // the Lean constant so instance search sees through it, a `∀` meets a
    // theorem's `Π`, and coercions' dependent result types solve at
    // parameters. Not: what cites a theorem whose universe level its use
    // loses (`ULift.down_up`, so `Equiv.ulift`), an instance built from
    // the arguments, or an eliminator.
    // 167 theorems and 18 definitions since 0.69.0: a coercion's result
    // family at a value (`e.symm (e x)`) solved by constant approximation,
    // a failed unification rolled back before the next way, η (in the
    // checker and the hash), an implicit argument's type from its value's
    // (`Eq.trans`'s `α`), a value of unknown type applied (`default x`),
    // and ascriptions for a definition used bare (`Bijective(symm)`) and
    // for coercions applied further or nested. 25 definitions since
    // 0.71.0, as Logic.Basic. 172 and 26 since 0.72.0: a class projection
    // at an instance derived from a local one unfolds to that one's
    // projection (`⇑f`, at `EquivLike.toFunLike x`, is `EquivLike.coe f`),
    // so `EquivLike.toEquiv` checks, and the five theorems about it. 170
    // and 25 since 0.73.0: Lean's generated `Equiv.cast.congr_simp`,
    // `DFunLike.coe.hcongr_6`, `noConfusion` and `ctorIdx` are skipped.
    // 178 since 0.75.0: an instance built from the arguments is stated
    // (`Equiv.le_def`'s `le{…}(a, b)`, `Equiv.ord_def`). 179 since 0.76.0:
    // a composition applied further, `(f ∘ g)(x)` (`Equiv.arrowCongr_apply`).
    // 184 and 26 since 0.77.0: `∀ {a, b}:` premises (`Equiv.forall₂_congr`
    // and siblings), and `Quotient`'s explicit `(s: Setoid(α))` and
    // implicit `{ra: Setoid(α)}` (`Quotient.congr`, `congr_mk`).
    // 27 definitions since 0.80.0: the prelude's `Decidable` and
    // `DecidableEq`'s unfolding.
    // 186 and 28 since 0.81.0: an argument at a type synonym is ascribed
    // with it (`Equiv.permCongr_refl`'s `(EquivRefl(α'): EquivPerm(α'))`,
    // `permCongr_trans`, `permUnique`).
    // 29 definitions since 0.82.0: `Quotient.congrRight`, once
    // `Quot.congrRight`, whose body does not check, is an extern.
    // 187 since 0.85.0: a projection at its constructor reduces
    // (`PLift.down (PLift.up x)`, `psigmaEquivSigmaPLift_apply`).
    // 188 since 0.86.0, every theorem of the module: implicits nothing
    // fixes are named where no type can be ascribed
    // (`piUnique_symm_apply`'s `uniqueElim{ι := α, α := β}`).
    // 30 definitions since 0.94.0: `Quotient.congrRight`'s body checks
    // (a λ outrunning its expected type is elaborated after the call's
    // type meets the expected one, as Lean postpones it).
    // 31 definitions since 0.112.0 (`Equiv.sigmaCongrRight`): it checks once
    // a definition it mentions is the Lean constant, not a copy.
    'Mathlib.Logic.Equiv.Defs': (theorems: 188, definitions: 31),
    // Since 0.71.0 (0.70.0 imported 288 of its theorems): a set builder or
    // `∃` over a predicate that is no λ (`setOf p`, `Exists p`) and a bare
    // `setOf` η-expand; `a ∈ {x | p x}` unifies with `p a` (a decidability
    // instance's type); `(e: T) →` keeps its left side parenthesized, not
    // read back as a Π binder. Not: a definition of a Π type with implicit
    // or instance binders (`Set.decidableSetOf`), eliminators.
    // 3 definitions since 0.79.0: an implicit Π type
    // (`Set.decidableSetOf`).
    // 299 since 0.82.0: an eliminator, its motive stated (`set_coe_cast`).
    // 4 definitions since 0.93.0: `?p(x)` against `x ∈ s` is `λ x ↦ x ∈
    // s` (`Set.Nonempty.some`'s `Classical.choose h`).
    // 300 since 0.114.0, every theorem: a kernel projection is exported as
    // its function's application (`h.1` as `Exists.fst h`), and a bounded
    // `∀` meets the Π of a λ proving it (`Equiv.setSubtypeComm_apply`).
    'Mathlib.Data.Set.Basic': (theorems: 300, definitions: 4),
    // Mathlib's `Logic.Basic`, at `Mathlib.Basic.Logic.Basic` in this
    // version. Since 0.71.0 (0.70.0 imported 211 of its theorems, and
    // verified none: `hidden {α} {a : α} : α`'s extern check left `a` to
    // Lean): `∈` over any collection with a `Membership` instance in
    // scope; classes of propositions (`Fact p`, `Nonempty α`) and families
    // of instances (`∀ x h, Decidable (P x h)`) as instances; the expected
    // type before the arguments where an implicit is applied (`Exists.intro`
    // 's `p` in `h : p w`); an implicit fixed by a value's type at a
    // theorem's own parameters (`rfl`'s `α`). Not: what needs universe
    // levels to agree (`DecidablePred`'s `Sort (max 1 u)`, and what uses
    // it), an instance two may provide (`BEq`), eliminators. 232 since
    // 0.75.0: an instance search may miss is stated (`f{i}`). 233 since
    // 0.76.0: a bare `Not` is `λ p ↦ ¬p` (`xor_true`).
    // 6 definitions since 0.78.0: `¬p` meets `p → False`
    // (`Classical.choice_of_byContradiction'`).
    // 7 definitions since 0.79.0: implicit λs against `∀ {a, b}:`
    // (`Iff.eq`, `propext`).
    // 234 and 9 since 0.80.0: an instance stated after the call
    // (`lawful_beq_subsingleton`), and `DecidableEq`'s unfolding
    // (`decidableEq_of_subsingleton`).
    // 235 since 0.82.0: an eliminator, its motive stated
    // (`rec_heq_of_heq`).
    'Mathlib.Basic.Logic.Basic': (theorems: 235, definitions: 9),
    // Since 0.87.0 (0.86.0 imported 39 of its theorems): `∈` at an
    // `Option` is `x = some a` (`Option.pmap_bind`, `pbind_eq_none`, the
    // `join` ones), and a bounded quantifier its unbounded form
    // (`Option.mem_pmem`). Every theorem of the module.
    'Mathlib.Data.Option.Basic': (theorems: 44, definitions: 0),
    // Since 0.87.0: every theorem of the module, as 0.86.0 imported it.
    'Mathlib.Data.Sum.Basic': (theorems: 52, definitions: 0),
    // Since 0.87.0: 40 of its 41 theorems. Not `Function.Iterate.rec_zero`:
    // `f^[0] a` is `a` only by unfolding `Nat.iterate`'s recursion.
    // 41 since 0.88.0, every theorem of the module: a structurally
    // recursive definition is an extern unfolding to its equations
    // (`NatIterate … unfolds to match n: 0 ↦ a'; k + 1 ↦ …`).
    'Mathlib.Logic.Function.Iterate': (theorems: 41, definitions: 0),
    // Since 0.87.0: every theorem and definition of the module.
    'Mathlib.Data.Sigma.Basic': (theorems: 35, definitions: 4),
    // Since 0.89.0 (0.88.0 imported 33 of its theorems): `Set.image f s`
    // with `f` no λ prints as `setImage(f, s)`, which now reads back, and
    // membership in Lean's set operations is their predicate (`a ∈
    // insert b s` meets `a = b ∨ a ∈ s`; `SetRange(f)` unfolded under
    // `∈`). Not (27): an instance built from the arguments at `∈` (4),
    // and mismatches each needing its own look (`roadmap.md`).
    // 69 since 0.91.0: `∪`, `∩`, `\` of sets are their predicates
    // (`sumDiffSubset_symm_apply_of_notMem`'s `x ∈ t \ s`).
    // 77 since 0.92.0: stated instances are given once their class's
    // inputs are known, not before the call's arguments
    // (`Equiv.image_monotone`'s `Monotone{SubtypePreorder(p)}(f)`), and a
    // constant family solved by a pattern is typed by its metavariable
    // (`Equiv.Set.univ_apply`'s coercion family at `SetElem(univ)`).
    // 84 and 9 definitions since 0.94.0: parameters hash canonically
    // (`union'`), `∀ (h: C):` keeps an explicit binder over a class
    // (`ofLeftInverse`), a coercion of `Equiv.refl` (or its inverse) is
    // the identity (`equivOfEq_apply`, `congr_apply` and their inverses),
    // and `Injective` unfolds (`ofLeftInverse_eq_ofInjective`).
    // 86 since 0.96.0: a type family applied to bound variables (`β i`)
    // builds no other instance (`univPi_apply_coe`'s `∈` at
    // `Set.instMembership (β i)`).
    // 87 and 10 definitions since 0.97.0: an over-applied coercion's
    // family is `Equiv`'s, or a dependent function's
    // (`self_comp_ofInjective_symm`), and a call's argument substituted
    // into a later parameter's type is β-reduced (`Equiv.Set.sep`).
    // 89 since 0.99.0: a comparison's right side is elaborated at its left
    // side's type, so `Subtype.mk ↑b h`'s predicate is the expected
    // subtype's, as Lean's postponed constraint makes it
    // (`insert_symm_apply_inl`, `_inr`).
    // 91 since 0.103.0: two proofs of one proposition meet, and an
    // argument whose declared type is a synonym is ascribed at a variable
    // implicit too (`sigmaPreimageEquiv_symm_apply_fst`, `_snd_coe`). Not
    // (2): `rangeSplittingImageEquiv`'s, `∈` at an instance built from the
    // arguments.
    'Mathlib.Logic.Equiv.Set': (theorems: 91, definitions: 10),
    // Since 0.90.0 (0.88.0 imported 152 of its theorems): as Equiv.Set
    // (`setImage`, membership in set operations), and a constant a prelude
    // entry stands for, declared as an extern where it is applied short
    // (`Set.image f`, so `Injective(SetImage(f))`), has the entry's
    // identity, as the elaborator gives it. Not (4): a subtype's coercion
    // ascribed at `Subtype` where Lean has `Set.Elem`, `Quotient.mk'`'s
    // range, an instance at a subtype of a range.
    // 309 since 0.92.0, as Equiv.Set.
    // 312 since 0.103.0, every theorem of the module: as Equiv.Set
    // (`Subtype.coe_image_of_subset`,
    // `preimage_val_subset_preimage_val_iff`), and an argument whose type
    // puts a synonym elsewhere than its parameter's is ascribed with the
    // parameter (`range_quotient_mk'`).
    'Mathlib.Data.Set.Image': (theorems: 312, definitions: 0),
    // Since 0.93.0 (0.92.0 imported 298 of its theorems): every theorem
    // of the module. An operator constant applied short is η-expanded
    // (`Membership.mem s`, a predicate), and `?p(f(a))` against `f(a) ∈ s`
    // is solved as Lean's first-order approximation solves it, `?p := λ x
    // ↦ x ∈ s` (`Subtype.coind_surjective`, `coind_bijective`).
    'Mathlib.Data.Set.Function': (theorems: 300, definitions: 1),
    // Since 0.96.0 (0.95.0 imported 198 of its theorems): a type family
    // applied to bound variables builds no other instance, so `x i ∈ t i
    // a` at `Set.instMembership (β i)` imports (`Set.univ_pi_update` and
    // the other `pi` lemmas, 8). Not (2): `toPullbackDiag`'s, self-check
    // mismatches.
    'Mathlib.Data.Set.Prod': (theorems: 206, definitions: 2),
    // Since 0.97.0 (0.96.0 imported 116 of its theorems and 15
    // definitions): an over-applied coercion of an equivalence takes its
    // family from `Equiv`'s instance (`piCongr_apply_apply`), a family not
    // known yet, applied further, is a dependent function's solved as a
    // pattern (`piComm_apply`, `piCongrRight_apply`), `e.symm.symm` meets
    // `e` (`piCongrLeft`), and instantiation β-reduces as Lean's
    // (`piCongrLeft_sumInl`).
    // Since 0.100.0 (0.99.0 imported 127): a projection of a projection of
    // a constructor reduces (`sigmaSigmaSubtypeEq_symm_apply`,
    // `sigmaSigmaSubtype_symm_apply`, `piCongrSigmaFiber_apply`), and an
    // equivalence written out unfolds, its coercion reduced to its function
    // (`sigmaAssocProd_apply_fst`). Not (6): `sigmaAssocProd`'s other 3 (a
    // β-redex Lean's term keeps; an unfolding through `Equiv.trans`),
    // `sigmaSubtype_symm_apply_coe_snd` (its function is a `match`),
    // `ofFiberEquiv_apply` (two proofs of one proposition, which no
    // irrelevance equates), and `sigmaSigmaSubtype_apply`.
    // 17 definitions since 0.104.0: a named implicit is β-reduced where
    // its parameter is applied, as an explicit argument is
    // (`sigmaAssocProd`'s body).
    'Mathlib.Logic.Equiv.Basic': (theorems: 131, definitions: 17),
    // Since 0.98.0 (0.97.0 imported 216 of its theorems and 16
    // definitions): a coercion of any bundled map (`OrderHom`, `RelIso`,
    // `OrderIso`, …) takes its family from the map's instance, at each
    // argument and after the last (`OrderHom.const_coe_coe`, `apply_coe`),
    // and a map whose declared type is a synonym (`OrderIso`) is ascribed
    // at the unfolded type Lean's coercion has (`RelIso(…, ≤, ≤)`:
    // `OrderIso.prodComm_apply`, `ofSurjective_apply`).
    // 258 since 0.99.0: as Equiv.Set, and a coercion of a forgetful map's
    // image meets the coercion of its argument
    // (`equivEmbeddingSurjective_apply`'s `⇑f.toRelEmbedding`). Not (5):
    // `ofSurjective_symm_apply` (`surjInv`'s function solved at
    // `⇑f.toEmbedding`, Lean's `⇑f`), `ofUnique`'s 3 at
    // `Preorder.toLE`'s `≤`, and `OrderHom.mk.sizeOf_spec`.
    // 259 since 0.100.0 (`OrderHom.mk.sizeOf_spec`).
    // 262 since 0.101.0: `a ≤ b` meets `le{i}(a, b)` at any stated
    // instance, and a synonym-typed argument at a parameter mentioning
    // implicits (`RelIso(r, s)`) is ascribed with it (`OrderIso.ofUnique`'s
    // 3). Not (1): `ofSurjective_symm_apply`.
    // 21 definitions since 0.112.0 (`OrderHom.comp`, `OrderEmbedding`'s and
    // `OrderIso`'s `id`, `orderEmbeddingCongr`, `orderIsoCongr`): they check
    // once a definition they mention is the Lean constant, not a copy.
    'Mathlib.Order.Hom.Basic': (theorems: 262, definitions: 21),
    // Since 0.102.0, the 24th module: `min{i}(a, b)` and `max{i}(a, b)`
    // meet the prelude's `min`, `max` at an instance search finds (the
    // `mk.sizeOf_spec` lemmas of `InfHom`, `SupHom`, `LatticeHom`). Its
    // definitions are all externs (their bodies build structures). Not
    // (9): the `dual_symm_apply_toFun` lemmas (3: `OrderDual`'s instance
    // swaps `min` and `max`), `LatticeHom.coe_comp_inf_hom`, `_sup_hom` and
    // their primed forms (4), and `Pi.evalLatticeHom`'s 2.
    // 118 since 0.103.0: `max` at `OrderDual(α)` meets `min` at `α`, a
    // bundled map's coercion meets its `toFun`, two proofs of one
    // proposition meet, and a function passed at another synonym than its
    // parameter's is ascribed with the parameter (the
    // `dual_symm_apply_toFun` lemmas, 3). Not (6): the 4 composition
    // lemmas and `Pi.evalLatticeHom`'s 2.
    // 122 since 0.104.0: a class-typed implicit nothing explicit fixes is
    // left to Lean as an instance is (`InfHomClass.map_inf`'s `{Min α}`:
    // `LatticeHom.coe_comp_inf_hom`, `_sup_hom`), and a call's implicits
    // are named where no type can be ascribed (`Pi.evalLatticeHom{α :=
    // α}(i)`: `Pi.evalLatticeHom_apply`, `coe_evalLatticeHom`). Not (2):
    // the primed composition lemmas, `⇑(f.comp g)` against `⇑f ∘ ⇑g`.
    'Mathlib.Order.Hom.Lattice': (theorems: 122, definitions: 0),
    // Since 0.105.0, the 25th module: equivalences of `Fin`. A numeral's
    // instance built only from what its type mentions is the one search
    // builds again (`(0 : Fin (n + 1))` at `Fin.instOfNat (n + 1) …`:
    // `finSuccEquiv_zero` and 5 more). Since 0.107.0 `Nat.succ` of a
    // numeral is its value, and a call whose type has `Nat.succ` of an
    // unsolved length meets the expected type first, as Lean's does
    // (`![x.1, x.2]` against `Fin 2 → α`: `finTwoArrowEquiv_symm_apply`).
    // Since 0.108.0 a numeric coercion prints as an ascription (`(n: ℤ)`):
    // `Int.divModEquiv_apply` and `_symm_apply`. Since 0.110.0 `Nat.succ(?n)`
    // against `Nat.succ(…)` meets it part by part, as Lean's does:
    // `Fin.preimage_apply_01_prod'`. Not (4): `Fin 2`'s (`prodEquivPiFinTwo`,
    // an extern in the bulk import, and its lemmas, `Fin.cons` at a numeral
    // and `Fin.elim0`; `Fin.preimage_apply_01_prod`, a motive's `Fin(0 +
    // 1)` where Lean's has `Fin 1`), self-check mismatches.
    'Mathlib.Logic.Equiv.Fin.Basic': (theorems: 67, definitions: 4),
    // Since 0.111.0, the 26th module: disjointness, codisjointness and
    // complements in lattices. Since 0.112.0, every theorem: a definition
    // the module's own instances are keyed on (`IsComplemented`, under
    // `Complementeds.instBoundedOrder`) is the Lean constant, an extern
    // with its unfolding, not a ProofLang copy at whose types Lean's search
    // finds no instance; `Complementeds` then unfolds to its subtype, so
    // the 12 coercion lemmas (`coe_inf`, `mk_sup_mk`, …) and `mk_bot`,
    // `mk_top` read back. 2 definitions (3): `IsComplemented` is that
    // extern.
    'Mathlib.Order.Disjoint': (theorems: 154, definitions: 2),
    // Since 0.113.0, the 27th module: injective functions bundled
    // (`α ↪ β`), their maps on products, sums, sigma and Π types, options
    // and subtypes, and equivalences seen as embeddings. Every theorem (Lean
    // has 71: not its 2 `congr_simp` lemmas, nor 2 instances that are
    // theorems, `instEmbeddingLikeEmbedding` and the `CanLift` one).
    'Mathlib.Logic.Embedding.Basic': (theorems: 67, definitions: 12),
    // Since 0.116.0, the 28th module: order isomorphisms of sets and
    // subtypes (`Set.memOrderIso`, `OrderIso.setCongr`,
    // `StrictMono.orderIso`). Every theorem: `≤` at `Set(α)`, what
    // `OrderIso(Set(α), β)` unfolds to, meets the `⊆` the importer reads
    // `Set.instLE` as; and `≤` at `Set.Elem s` by `Subtype.instLE` of the
    // sole `Preorder α` is `≤`, which search builds again, not
    // `le{SubtypeInstLE}`. 1 definition (`StrictMono.orderIsoOfSurjective`);
    // the module's other isomorphisms are externs.
    'Mathlib.Order.Hom.Set': (theorems: 38, definitions: 1),
    // Since 0.116.0, the 29th module: `cmp` and `Ordering.Compares`.
    // Every theorem (Lean has 39: not its 3 `eq_1` equation lemmas). 1
    // definition (`cmpLE`).
    'Mathlib.Order.Compare': (theorems: 36, definitions: 1),
    // Since 0.118.0, the 30th module: indexed unions and intersections of
    // sets (`Set.iUnion`, `Set.iInter`, `⋃ i, s i`). Every theorem
    // (`Data.Set.Lattice` itself only imports its parts now).
    'Mathlib.Data.Set.Lattice.Indexed': (theorems: 160, definitions: 0),
    // Since 0.118.0, the 31st module: images and preimages of indexed
    // unions and intersections. Every theorem (Lean has 121: not its 3
    // equation lemmas).
    'Mathlib.Data.Set.Lattice.Image': (theorems: 118, definitions: 0),
    // Since 0.119.0, the 32nd module: upper and lower bounds, least and
    // greatest elements, `IsLUB`, `IsGLB`. Every theorem
    // (`isLeast_sdiff`'s co-Heyting `\` stays `SDiff.sdiff`).
    'Mathlib.Order.Bounds.Basic': (theorems: 306, definitions: 3),
    // Since 0.119.0, the 33rd module: maximal and minimal elements,
    // `NoMaxOrder`. Every theorem written (Lean has 104: 4 generated
    // `inst…` instances of proposition classes, which the exporter leaves
    // out).
    'Mathlib.Order.Max': (theorems: 100, definitions: 4),
    // Since 0.120.0, the 34th module: `⊥` and `⊤`, `OrderBot`, `OrderTop`,
    // `BoundedOrder`. Every theorem written, 116 (Lean has 119: 3 generated
    // `inst…` instances); `Pi.bot_apply`'s `(⊥ : ∀ i, α i) i` ascribed at
    // its function type. Since 0.123.0 also `OrderBot.ext_bot`,
    // `OrderTop.ext_top`: two `OrderBot α`, at two orders, each `⊥` stating
    // its own (`BotBot{(OrderBotToBot{A}: Bot(α))}`). Its definitions
    // `IsBot.rec`, `IsTop.rec` have no ProofLang spelling.
    'Mathlib.Order.BoundedOrder.Basic': (theorems: 116, definitions: 0),
    // Since 0.120.0, the 35th module: bounded order homomorphisms
    // (`TopHom`, `BotHom`, `BoundedOrderHom`). 96 of Lean's 97 written
    // (100 with 3 generated `inst…` instances): not
    // `BoundedOrderHom.mk.sizeOf_spec`, whose proof fields' sizes do not
    // read back.
    'Mathlib.Order.Hom.Bounded': (theorems: 96, definitions: 4),
    // Since 0.121.0, the 36th module: intervals (`Set.Icc`, `Set.Ico`,
    // `Set.Ioi`, …) and their membership, emptiness and inclusions. Every
    // theorem written (Lean's 10 more are generated `inst…` instances,
    // `Set.instNoMaxOrderElemIci` and the like).
    'Mathlib.Order.Interval.Set.Basic': (theorems: 277, definitions: 8),
    // Since 0.121.0, the 37th module: finite sets (`Set.Finite`,
    // `Set.Infinite`, `Set.toFinset`); `toFinset_setOf`'s `Finset.filter`
    // printed as `{x ∈ univ | p(x)}`. Since 0.127.0 also
    // `Multiset.finite_toSet` and `Multiset.finite_toSet_toFinset` (`{x |
    // x ∈ s}` at a multiset `s`). Not `Set.Finite.
    // subtypeEquivToFinset_apply_coe` and its `symm` (an `Equiv` between
    // subtypes, coerced).
    'Mathlib.Data.Set.Finite.Basic': (theorems: 157, definitions: 10),
    // Since 0.122.0, the 38th module: bounds of images under monotone and
    // antitone maps, of binary images, products and Π types. Every theorem.
    'Mathlib.Order.Bounds.Image': (theorems: 101, definitions: 0),
    // Since 0.122.0, the 39th module: `sSup`, `sInf`, `iSup`, `iInf` and
    // complete lattices. Every theorem.
    'Mathlib.Order.CompleteLattice.Defs': (theorems: 58, definitions: 6),
    // Since 0.124.0, the 40th module: the lemmas of complete lattices
    // (`le_iSup`, `iSup_comm`, `sSup_image`, …). No theorem refused.
    'Mathlib.Order.CompleteLattice.Basic': (theorems: 294, definitions: 4),
    // Since 0.124.0, the 41st module: `WithBot α` and `WithTop α`, an order
    // with a bottom or top added. No theorem refused; `WithTop.le_coe`'s
    // `o ≤ ↑a`, `o : Option α` compared at `WithTop α`, states that order's
    // instance.
    'Mathlib.Order.WithBot': (theorems: 310, definitions: 12),
    // Since 0.125.0, the 42nd to 44th modules: Galois connections and their
    // lemmas, and the further lemmas of complete lattices. No theorem
    // refused.
    'Mathlib.Order.GaloisConnection.Defs': (theorems: 62, definitions: 1),
    'Mathlib.Order.GaloisConnection.Basic': (theorems: 71, definitions: 0),
    'Mathlib.Order.CompleteLattice.Lemmas': (theorems: 44, definitions: 2),
    // Since 0.126.0, the 45th to 48th modules: Heyting and Boolean algebras
    // and the symmetric difference. No theorem refused, `symmDiff_def`
    // (`\` at a local `[SDiff α]` beside a `[Max α]`) included.
    'Mathlib.Order.Heyting.Basic': (theorems: 215, definitions: 2),
    'Mathlib.Order.SymmDiff': (theorems: 168, definitions: 2),
    'Mathlib.Order.BooleanAlgebra.Defs': (theorems: 11, definitions: 1),
    'Mathlib.Order.BooleanAlgebra.Basic': (theorems: 100, definitions: 0),
    // Since 0.127.0, the 49th to 53rd modules: intervals of linear orders,
    // insertion and singletons (`List.cons(a, List.nil)` included), functions
    // that vary together, subsingleton sets, directed orders. No theorem
    // refused.
    'Mathlib.Order.Interval.Set.LinearOrder': (theorems: 159, definitions: 0),
    'Mathlib.Data.Set.Insert': (theorems: 107, definitions: 1),
    'Mathlib.Order.Monotone.Monovary': (theorems: 88, definitions: 4),
    'Mathlib.Data.Set.Subsingleton': (theorems: 80, definitions: 2),
    'Mathlib.Order.Directed': (theorems: 74, definitions: 2),
  };

  group('round trip', skip: skip, () {
    modules.forEach((module, expected) {
      test(module, () async {
        final tmp = Directory.systemTemp.createTempSync('prooflang_rt_');
        addTearDown(() => tmp.deleteSync(recursive: true));
        final file = '${tmp.path}/Imported.prooflang';
        final (importCode, importOut) = await run([
          'import-lean',
          module,
          '--all',
          '-o',
          file,
        ]);
        expect(importCode, 0, reason: importOut);
        expect(
          importOut,
          contains(
            'Imported ${expected.theorems} theorem(s), '
            '${expected.definitions} definition(s)',
          ),
        );
        expect(importOut, contains('(self-check: meanings match)'));
        // Lean's generated declarations are skipped, not reported as not
        // imported (since 0.73.0 `noConfusion`, since 0.76.0 the derived
        // eliminators `casesOn`, `recOn`, `below`, `brecOn`).
        expect(
          importOut,
          isNot(
            matches(
              RegExp(
                r'not imported: \S+\.(casesOn|recOn|brecOn|binductionOn|'
                r'below|ibelow|noConfusion|noConfusionType|ctorIdx):',
              ),
            ),
          ),
        );

        final (verifyCode, verifyOut) = await run(['verify', tmp.path]);
        expect(verifyCode, 0, reason: verifyOut);
        expect(
          verifyOut,
          contains(
            '${expected.theorems} obligations: ${expected.theorems} verified, '
            '0 failed, 0 open',
          ),
        );
      }, timeout: const Timeout(Duration(minutes: 15)));
    });
  });
}
