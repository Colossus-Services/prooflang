# Infinitely branching trees: Lean 4 and ProofLang

Five theorems about a *reflexive* type, `Ord`, each by induction. A
reflexive type has a constructor that takes a function into the type:
`lim(f: ℕ → Ord)` has one child per natural number.

- `add(o, zero) = o`;
- doubling a finite tree (one with no limit) gives a finite tree;
- doubling doubles its size;
- adding two finite trees gives a finite tree;
- adding adds their sizes.

The functions (`double`, `add`, `finite`, `size`) are ProofLang
definitions by `match`, as in Lean. At a limit they recurse into every
child at once (`lim(fun n ↦ double(f(n)))`). The induction hypothesis at a
limit holds of every child (`∀ n, P(f(n))`).

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Branching.prooflang`](Branching.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (5/5), ProofLang's kernel without Lean (5/5), and `verify --offline` (5/5) |
| [`BranchingAutomated.prooflang`](BranchingAutomated.prooflang) | all five again, by `strategy induction` (and `add_zero` by `strategy automatic`) | Lean (5/5), ProofLang's kernel without Lean (5/5), and `verify --offline` (5/5) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.48.0 | 0 of 10 | 10 of 10 |
| v0.49.0 | **10 of 10** | **10 of 10** |

v0.48.0 compiled the type natively, but no `match` on it, so none of the
four definitions compiled, nor anything stated with them.

What v0.49.0 added:
- **Definitions:** a `match` on a reflexive type compiles to its
  recursor. A recursive call through a function field (`double(f(n))`) is
  the field's hypothesis applied (`ih(n)`).
- **Induction:** the hypothesis of a function field is a function too:
  `∀ n, P(f(n))`.
- **Facts:** a hypothesis whose definition computes to `False`
  (`finite(lim(f))`) closes its case. Arithmetic computes a recursive
  call one step further (`size(succ(succ(x)))` to `size(x) + 2`), so the
  induction hypothesis' `size(x)` meets it.
- **Linking:** Lean's compilation of `double` (`brecOn`) is proved equal
  to the native one, the case of `lim` by `funext`. Lean-made
  certificates now always carry `congr` and `funext`, which those proofs
  use, so `verify --offline` is strict here too.

The tactic module's `induction o with | zero => … | succ p ih => … | lim
f ih => …` runs on the native tactics, as the families example's
vectors now do (also since 0.49.0, for parameterized and indexed types).
The automated module restates the tactic module's theorems, so its
proofs cite them. The prover also proves the four inductions on its own:
`test/native/native_test.dart` checks it.

## The two versions side by side

```lean
theorem size_double (o : Ord) (h : finite o) : size (double o) = 2 * size o := by
  induction o with
  | zero => rfl
  | succ p ih =>
    simp only [finite] at h
    simp only [double, size]
    rw [ih h]
    omega
  | lim f ih =>
    simp only [finite] at h
```

```
theorem size_double(o: Branching.Ord, h: Branching.finite(o)): Branching.size(Branching.double(o)) = 2 * Branching.size(o)

proof size_double: strategy induction(on = o)
```

## Limits

- A function field whose arguments' types depend on other fields is
  left to Lean, as is a reflexive field of an indexed family. One with
  several arguments (`f: ℕ → ℕ → Ord`) compiles natively, but its link
  to Lean's compilation offline is not proved (it would take nested
  `funext`s).
- Mutual and nested types (`IsEven`/`IsOdd`, rose trees through `List`)
  have no native `match` or induction yet: ProofLang has no mutual
  definitions, and Lean's `induction` takes neither kind.
