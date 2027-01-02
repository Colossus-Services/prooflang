## 0.162.0

Many modules share one Lean process, and the commonest causes of refusals are read:
344 more theorems in 103 of the modules imported before; and more of algebra,
algebraic geometry, analysis, category theory, number theory, probability and
topology: the 2523rd to 2622nd modules. 183805 theorems across 2622 modules (180862
across 2522), each verified by Lean, and 6303 definitions (6163). The new modules are
on positive linear maps, bialgebras, divided powers, étale and unramified algebras,
flat and quasi-compact morphisms, closed immersions, normalization, the Dold–Kan
projections, the nerve's adjunction, idempotent completions, Kan extensions as
adjoints, simple objects and skeletons, holomorphic functions and Poisson's formula,
Dedekind's η, Gauss sums, discriminants of number fields, Stirling numbers, Bernoulli
and binomial distributions, Polish and Noetherian spaces, linear topologies, and
types of a first-order theory.

- **`import-lean` of many modules exports 32 of them from one Lean process**, which
  loads what they import once. 121 modules, three at a time, take 66 s (115 s with
  0.161.0, one after the other) and 4.2 GB of memory at most (7.6), and 31 take 19 s
  (26). Each module reads as from a process of its own: all 2522 were compared. A
  group Lean cannot load together has a process each.
- **More statements read back**, 3482 refused in those 2522 modules (3839 with
  0.161.0):
  - an instance an `∃` binds is one for what is under it: `∃ _: DivisionRing(D): …`;
  - `a * b` at a stated instance meets the plain one where no other instance in scope
    may provide it, and so `+`, `-` and `/`;
  - an instance is the same by either of two ways up its class's parents, as a
    semiring's zero;
  - an arrow between propositions that only a definition's value shows are ones, as of
    a `MorphismProperty`;
  - `1` in Lean's own form is a numeral inside a statement too;
  - `x ∈ ⊤` holds of an open set, and `Quaternion(R)` is what it is defined as in any
    module;
  - 15 more equations, 156 in all, each checked by Lean: on the functor of an identity
    of `Cat`, maps of monoids restricted to a submonoid, and the objects that chosen
    pullbacks give. `Functor.Pseudofunctor` imports 86 theorems (66).
- **A number is cast into more types**, `(n: R)`: an `RCLike` field, the integers of a
  number field, `Num`, `ZNum`, quaternions, `MvPolynomial` and monoid algebras.
  `Algebra.Quaternion`, `RCLike.Basic` and `MonoidAlgebra.Defs` import whole.
- **Fixed: the generated Lean took a constant of Mathlib for the module's own** where
  the module's name ends as the constant's begins: `Pi.algebra`, in a module
  `Imported.Mathlib.Algebra.Algebra.Pi` that declares `algebra`. So named a module is
  by `--output-dir`.
- **Fixed: an argument only a family of proofs mentions is stated in the generated
  Lean**, as the category `H` of `Functor.lanUnit`.
- **No earlier module lost a theorem.** 191 of the 2522 read otherwise than with
  0.161.0, and Lean verified each again, and 6 more whose generated Lean alone is
  other.

## 0.161.0

Imports take less: many modules in one run, and what each repeated is done once. 180862
theorems and 6163 definitions across 2522 modules, four theorems more than with
0.160.0, each verified by Lean.

- **`import-lean` takes many modules in one run**: `prooflang import-lean <module>...
  --all --output-dir <folder> -j 3` writes `Mathlib.A.B` to
  `<folder>/Imported/Mathlib/A/B.prooflang`. One that fails is reported, by name, and
  stops no other. 31 modules, three at a time, take 31 s (70 s with 0.160.0, a run
  each).
- **ProofLang's Lean programs are kept compiled** between runs, in `prooflang/scripts`
  in the user's folder for caches, where each import and each certificate compiled its
  own again. An import alone takes about 0.75 s less: `Logic.Relator` 1.4 s (2.2). One
  that Lean cannot read is compiled anew, and the folder may be deleted at any time.
- **19 more equations**, 141 in all, which a test has Lean check, in place of functions
  of the checker: on homology data carried along a functor, functors out of a sum or a
  join of two categories, and the points of an open set. `CategoryTheory.Join.Basic`
  imports 60 theorems (56), which Lean verified. The other 2521 modules, each imported
  again, read as with 0.160.0.
- 3839 declarations of the 2522 modules are refused (3843 with 0.160.0).

## 0.160.0

What Mathlib's definitions are is now a table that Lean checks, and reads 191 more
theorems in ten of the modules imported before, nine of them of category theory; and
more of algebra, analysis, category theory, order, number theory, probability and
topology: the 2423rd to 2522nd modules. 180858 theorems across 2522 modules (178129
across 2422), each verified by Lean, and 6163 definitions (6010). The new modules are
on dual numbers, free algebras, complexes of one object and extended ones, mapping
cocones, t-structures, Reedy categories, partial adjoints, Kan extensions and lifts in
a bicategory, objects with an action, quasi-finite morphisms, the content and the
mirror of a polynomial, Bernstein polynomials, valuation rings, associated primes, the
Wedderburn–Artin theorem, Chevalley's theorem, characters, irreducible root systems,
the continuous functional calculus, Sobolev spaces, the discrete Fourier transform,
the Hahn decomposition, the Borel–Cantelli lemma for martingales, graded orders,
triangles in graphs, Schur complements, primorials and the continuation monad.

- **What a definition is where it meets another is a table of equations**, one line
  each: `(F ⋙ G).obj X` is `G.obj (F.obj X)`. A test has Lean check that each of the
  122 holds by definition, which the functions some of them replace never had.
- **More of category theory is read by it**: functors at monoid and group objects, the
  external product of two functors, pseudofunctors composed and the functors of arrows
  of `Cat`, formal coproducts, chosen pullbacks, objects with an action of a group,
  complexes of one object, and comma categories with properties of their arrows.
  `FormalCoproducts.Basic` imports 62 theorems (23 with 0.159.0), `Monoidal.Grp` 246
  (214), `MorphismProperty.Comma` 167 (139), `Monoidal.DayConvolution` 51 (23),
  `Functor.Pseudofunctor` 66 (44), `Strict.Pseudofunctor` 61 (41), and
  `RepresentationTheory.Action` all of its 30 (19).
- **The generated Lean says which category composes an arrow taken as the structure it
  is**, as Mathlib's `@[simps]` states `(α ≫ β).f`: Lean could not tell.
- **An import of category theory takes less than with 0.159.0**, and about what it took
  with 0.158.0, the three run at once: `Comma.Over.Basic` 61.7 s (72.0 with 0.159.0,
  60.0 with 0.158.0), `Limits.Cones` 44.7 (50.7, 46.6), `StructuredArrow.Basic` 41.0
  (47.6, 44.1) and `Products.Basic` 10.2 (10.6, 9.8). Terms tell whether they hold a
  universe level or a redex, so that most are not rewritten, and compute their hash
  only when it is asked. `InnerProductSpace.Basic`, of analysis, takes the same.
- **No earlier module lost a theorem.** 13 of the 2422 read otherwise than with
  0.159.0, and Lean verified each again, and 5 more whose generated Lean alone is
  other.
- **3843 declarations of the 2522 modules are refused**: 3672 in the earlier ones
  (3873 with 0.159.0), and 171 in the 100 new ones, of which 72 refuse none.

## 0.159.0

Fewer refusals: 460 more theorems in 82 of the modules imported before, most of them
of category theory, geometry, topology and algebra; and more of algebra, category
theory, topology, analysis, probability, number theory and combinatorics: the 2323rd
to 2422nd modules. 178129 theorems across 2422 modules (174698 across 2322), each
verified by Lean, and 6010 definitions (5803). The new modules are on units and
divisibility, symmetric polynomials, divided powers, Nakayama's lemma, smooth ring
maps, Witt vectors, abelian and Galois categories, pseudofunctors, Kan extensions in a
bicategory, gluing and descent data, quotient categories, split simplicial objects,
simplicial sets, spectra of rings, orders of vanishing, bump functions, the
Phragmén–Lindelöf principle, Lie groups, Gaussian laws and Fernique's theorem,
posterior kernels, the volume of balls, projective spaces, symmetric and tensor
algebras, Turing machines, Fraïssé limits, Fermat numbers, primes in an arithmetic
progression, regulators of number fields, Mahler's basis and completely regular
spaces.

- **`inferInstance` is read as the instance it is given**, where a statement is at one:
  it takes an instance of any type, which no class names. `AlgebraicGeometry.AffineSpace`
  imports 52 theorems (29 with 0.158.0), `Euclidean.Incenter.Basic` 151 (142), and
  `MeasurableSpace.Constructions` and `Topology.NhdsWithin` all of theirs.
- **Objects that a definition of category theory builds are read as what they are made
  of**: a product in a center, an object of the opposite of a monoidal category, and a
  functor composed with its inverse, which is the identity where it sends every object
  and every arrow to itself. `Limits.Cones` imports 264 theorems (232),
  `Monoidal.Center` all of its 58 (28), and `Monoidal.Opposite` 118 (94).
- **The category of a simplex is that of `Fin (n + 1)`**: `SimplicialSet.Nerve`
  imports 32 theorems (5).
- **The cycles of a complex of modules are a kernel**:
  `GroupHomology.LowDegree` imports 150 theorems (130), and `GroupCohomology.LowDegree`
  147 (131).
- **`∈` is read of more collections**, whose elements' type is built of their
  arguments: Young diagrams, structure groupoids, congruences, simplicial complexes,
  divisors, subspaces of a projective space and definable sets. `YoungDiagram` imports
  all of its 59 theorems (44), and `Manifold.HasGroupoid` 35 (22).
- **`f ≈ g` is a proposition where its instance says so**: the import states its
  universe levels. `CauSeq.Basic` imports all of its 125 theorems (108), and
  `LinearMap.FiniteRange` all of its 72 (59).
- **Maps and sums are read as what they do**: `⇑(g.comp f) x` is `g (f x)`, and
  `Sum.elim f g (inl a)` is `f a`; the sum of two first-order languages is written out.
  `ModelTheory.LanguageMap` imports 80 theorems (65).
- **No earlier module lost a theorem.** 297 of the 2322 read otherwise than with
  0.158.0, and Lean verified each again, and 29 more whose generated Lean alone is
  other. Two definitions of `GroupCohomology.LowDegree`, `H1π` and `H2π`, are now
  declared by their Mathlib names, with what they unfold to, as other declarations
  mention them.
- **Three forms that Lean rejected are generated otherwise**: a proof that a composition
  of injective maps is injective is read on its own, `(… :)`; a composition of maps or an
  identity that only a proof is about is stated; and what Mathlib states of the image of
  an arrow by its coimage is stated with the option Mathlib sets.
- **An import of category theory takes longer than with 0.158.0**, run beside it, as
  more is compared part by part: `Comma.Over.Basic` 47.6 s (37.9), `Limits.Cones` 30.2
  (26.4), `StructuredArrow.Basic` 30.0 (26.6) and `Products.Basic` 6.1 (5.4). The modules
  timed of other parts take the same.
- **3873 declarations of the 2422 modules are refused**: 3609 in the earlier ones
  (3877 with 0.158.0), and 264 in the 100 new ones, of which 73 refuse none.

## 0.158.0

Fewer refusals: 441 more theorems in the modules imported before, most of them on
schemes and their open parts, sums and joins of categories, homology and manifolds;
and more of analysis, algebra, number theory, measure theory, order, category theory,
combinatorics and topology: the 2223rd to 2322nd modules. 174698 theorems across
2322 modules (171332 across 2222), each verified by Lean, and 5803 definitions
(5610). The new modules are on functions of bounded variation, Taylor's theorem, the
Bohr–Mollerup theorem, Gaussian integrals, slopes of convex functions, solvable
groups and the transfer, cyclic and opposite subgroups, the Frobenius map, prime
elements, `p`-adic valuations, ramification, residue fields, root systems, extensions
of Lie algebras, the symplectic group, chosen pullbacks, binary products, the center
of a monoidal category, simplices and nerves, Vitali families, likelihood ratios,
trajectories of kernels, perpendicular bisectors, the Cantor set, nuclei, filters,
intersecting families of sets and machines with stacks.

- **Open sets are read as what they are made of**: `x ∈ (Opens.map f).obj V` is `f x ∈
  V`, the preimage under a composition is one of a preimage, and the sections of a
  presheaf pushed forward are those over the preimage. `AlgebraicGeometry.Restrict`
  imports 131 theorems (106 with 0.157.0), `Scheme` 171 (158), `Pullbacks` 68 (48),
  `Gluing` 39 (25), and `RingedSpace.OpenImmersion` 121 (105).
- **An arrow is the type its category makes it**: in a sum or a join of two
  categories, between quivers, in the free category on one, in the fundamental
  groupoid, and where a category's arrows are given before its laws. `Join.Basic`
  imports 56 theorems (40), `Sums.Basic` 25 (15), `ReflQuiv` 42 (26),
  `Endofunctor.Algebra` 90 (74), and `Homotopy.Lifting` 61 (47).
- **Homology data carried along a functor has its parts carried**:
  `ShortComplex.PreservesHomology` imports 103 theorems (74).
- **The tangent space of a vector space is that space**, its norm included:
  `MFDeriv.SpecificFunctions` imports all of its 196 theorems (166).
- **A coset space is the quotient by the relation of its cosets**, and a quotient by an
  ideal is one at either of Mathlib's instances: `GroupTheory.Coset.Basic` imports 96
  theorems (86).
- **Partially defined linear maps and series in a relation unfold**, as structures
  written out: `LinearPMap` imports 90 theorems (84), and `RelSeries` 138 (127).
- **A projection in what a definition unfolds to stays one** (`i.1`, by `Prod.fst`),
  where the definition was left opaque: `Hypercover.One` imports 137 theorems (114).
  Of the other modules, `KanExtension.Pointwise` imports all of its 60 theorems (42).
- **No earlier module lost a theorem.** 330 of the 2222 read otherwise than with
  0.157.0, and Lean verified each again. One definition,
  `SheafedSpace.IsOpenImmersion.invApp`, is now declared by its Mathlib name and no
  longer written out, as another declaration mentions it.
- **Two definitions stay opaque**, as Lean does not find in what they unfold to that a
  map is an isomorphism: `Scheme.stalkMapIsoOfIsPullback` and
  `morphismRestrictOpensRange`. None was wrongly accepted.
- **An import of category theory or schemes takes up to 8% longer than with
  0.156.0**, run beside it: `Comma.Over.Basic` 33.6 s (31.2), `Limits.Cones` 24.0
  (22.5), `AlgebraicGeometry.Scheme` 18.3 (17.1). The modules timed of other parts take
  the same.
- **4093 declarations of the 2322 modules are refused**: 3877 in the earlier ones
  (4341 with 0.157.0), and 216 in the 100 new ones, of which 69 refuse none.

## 0.157.0

Fewer refusals: 677 more theorems in the modules imported before, most of them on
tensor products and on the homology of groups; and more of analysis, linear algebra,
category theory, number theory, measure theory, combinatorics and topology: the
2123rd to 2222nd modules. 171332 theorems across 2222 modules (167368 across 2122),
each verified by Lean, and 5610 definitions (5445). The new modules are on gluings
and stalks of schemes, skeletons and horns of simplicial sets, algebras of an
endofunctor, small object arguments, Hilbert C⋆-modules, the Rayleigh quotient,
Gelfand's formula, similar metric spaces, separated maps, Turing machines, maps of
first-order languages, shattering of set families, reflections, stochastic
matrices, the Vandermonde determinant, rank and nullity, double cosets, the
Kullback–Leibler divergence, Carathéodory's criterion, independent processes, Euler
products, units of number fields, inverses of fractional ideals and evaluation of
power series.

- **`X ⊗ Y` is seen through at its monoidal structure**: of monoid and group
  objects, functors, simplicial sets, products of categories, types, spaces and
  objects over another, and a monoidal category acts on itself by it.
  `Monoidal.Cartesian.Over` imports 51 theorems (4 with 0.156.0),
  `LocallyCartesianClosed.Over` 59 (16), `Monoidal.Mon` 335 (295), `Monoidal.Grp` 214
  (182), `SimplicialSet.Monoidal` 56 (37), and `TopCat.Monoidal` all of its 39 (19).
- **The homology and cohomology of a group read back.** Representations and
  complexes unfold as category theory does, and a representation restricted along a
  composition of maps is the one restricted along each in turn.
  `GroupHomology.Functoriality` imports 110 theorems (47), `GroupCohomology
  .Functoriality` 95 (40), and the two `LowDegree` modules 130 (105) and 131 (99).
- **An arrow of graded objects is a family of arrows**, which an index is given to:
  `CategoryTheory.GradedObject` imports 64 theorems (25).
- **A map of algebra is the map it comes from**: `⇑e.toMonoidHom` is `⇑e`, and so for
  the other maps between groups, rings, algebras and modules, also where the
  coercion's instance is stated. `MonoidLocalization.Maps` imports 114 theorems (98).
- **Numbers in Lean's own form are read at ℕ**: `1 < p`, and the `n + 1` of a complex,
  as a definition over any type has them. `NumberField.Cyclotomic.Basic` imports 52
  theorems (34), and `Cyclotomic.Ideal` 34 (19).
- **A formal language is a set of words**: `Computability.Language` imports 62
  theorems (41), and `NFA` 54 (46).
- **`p.1` and `p.2` are read where the type of `p` is a pair only once unfolded.**
- **A `by:` proof that opens with `set_option maxHeartbeats N in` sets the limit of the
  whole theorem**, its statement too. `AffineSpace.isoOfIsAffine_inv_appTop_coord`,
  refused in 0.156.0 for taking Lean too long, imports with it.
- **No earlier module lost a theorem.** 78 of the 2122 read otherwise than with
  0.156.0, and Lean verified each again.
- **One definition of the new modules stays opaque**: Lean does not find an instance
  in what `SmallObject.SuccStruct.Iteration.isColimit` unfolds to. None was wrongly
  accepted.
- **4341 declarations of the 2222 modules are refused**: 4116 in the earlier ones
  (4799 with 0.156.0), and 225 in the 100 new ones, of which 69 refuse none.

## 0.156.0

Faster imports in less memory, and more of analysis, topology, measure theory,
combinatorics, algebra, number theory, algebraic geometry, order and probability:
the 2023rd to 2122nd modules. 167368 theorems across 2122 modules (163949 across
2022), each verified by Lean, and 5445 definitions (5319). The new modules are on
Turán's theorem and operations on graphs, dual matroids, the Akra–Bazzi theorem,
Gelfand duality, polars, Schauder bases, periodic functions, quaternions, the
reduction of elliptic curves, affine spaces over a scheme, Kummer extensions,
L-series that do not vanish, congruence subgroups, ramification, `p`-adic norms,
Pythagorean triples, the golden ratio, vector measures, differentiation of
measures, convergence in measure, the risk of an estimator, Baire spaces, partial
homeomorphisms, saturated submonoids, stabilizers, dihedral groups, bicategories,
normal functions and cofinalities.

- **An import checks again only what changed.** It is checked up to dozens of times
  until every declaration reads back, and each time everything was printed,
  elaborated and compared anew. Now what a declaration asks of the rest of its
  module is written down with the answers, and its result is kept while they are
  the same. What is written is still checked whole, from its text alone. Run beside
  0.155.0, `CategoryTheory.Subobject.Basic` takes 10 s (60), `Comma.Over.Basic` 40
  (167), `Limits.Cones` 30 (141), `AlgebraicGeometry.AffineScheme` 45 (158), `Scheme`
  25 (61), and `Modules.Sheaf`, the slowest, 39 (236). Most imports need few checks
  and take as long as before.
- **An import takes less memory.** The Lean exporter wrote a part of a term again
  wherever it occurs, and the terms of category theory repeat theirs inside each
  other. It now writes each distinct part once. The largest process of
  `AlgebraicGeometry.Modules.Sheaf`'s import takes 2.9 GB (7.4), which is Lean with
  Mathlib loaded; ProofLang itself takes 0.7 GB.
- **The 2022 earlier modules import exactly as with 0.155.0**, to the byte, with the
  same refusals.
- **Two statements of the new modules Lean did not accept.** The body of
  `FinEnum.ofEquiv` has an instance Lean's search does not find, so it stays Lean's
  constant. `AffineSpace.isoOfIsAffine_inv_appTop_coord` takes Lean longer than its
  time limit, and is refused. None was wrongly accepted.
- **4799 declarations of the 2122 modules are refused**, 248 of them in the 100 new
  modules, of which 64 refuse none.

## 0.155.0

More of analysis, algebra, combinatorics, topology, measure theory, category
theory, order and logic: the 1823rd to 2022nd modules, and 197 more theorems in the
modules imported before. 163949 theorems across 2022 modules (154780 across 1822),
each verified by Lean, and 5319 definitions (4786). The new modules are on Kan
extensions, van Kampen colimits, Grothendieck topologies, anodyne extensions,
closed subschemes, `ℓ²` sums and the Gram–Schmidt process, symmetric and compact
operators, the Laplacian, differential equations, divisors of meromorphic
functions, graded monoids, weights of Lie algebras, Witt vectors, unramified
algebras, discrete valuations, Haar measures and contents, disintegration of
kernels, gluings of metric spaces, local homeomorphisms, topological entropy,
finite automata, walks in graphs, Behrend's sets without arithmetic progressions,
first-order formulas, semilinear sets, the Jordan–Hölder theorem, finite root
systems, Coxeter groups, alternating groups, tangent bundles, spheres, Bernoulli
numbers and values of the zeta function.

- **A definition of category theory unfolds with all it is made of**: the
  definitions its value takes as arguments, the proofs written there and the
  predicates they are of. The homology data of an opposite complex is then seen
  through: `ShortComplex.RightHomology` imports 249 theorems (209 with 0.154.0),
  `ShortComplex.Homology` 228 (208), and `ShortComplex.LeftHomology` all of its 204
  (186).
- **A structure made from another's fields**, `{ s with … }`, unfolds as one
  written out. The points of `Spec R` are the prime ideals of `R`, and those of an
  open subscheme `U` the points in `U`: `AlgebraicGeometry.AffineScheme` imports
  146 theorems (129), `Scheme` 158 (142), `Restrict` 106 (92), and `ResidueField` 50
  (40).
- **Two proofs of a proposition are equal where one is a hypothesis**, and a
  structure rebuilt from its own fields is itself whatever proves its laws.
- **An import that starts over**, as a definition does not read back, keeps what it
  had settled of everything that does not depend on it.
- **Known issue: some imports of category theory and algebraic geometry take
  longer**, as more of their definitions unfold. Run beside 0.154.0, 11 modules take
  11% more processor time: `ShortComplex.RightHomology` 42% less,
  `CategoryTheory.Subobject.Basic` over twice as much.
- **Fixed: `CategoryTheory.Limits.Shapes.Reflexive` imports again.** Lean rejected
  its import with 0.154.0, and accepted it with 0.153.0.
  `CategoryTheory.Functor.KanExtension.Basic` imports all of its 138 theorems; it
  gave 110 with 0.154.0, and Lean rejected it with either.
- **Fixed: Lean rejected correct statements** of five other new modules, for want of
  a type, an instance or an argument it does not find itself: the cast of a power
  of a difference (`↑(n * (d - 1) ^ 2)`), an operation on a type synonym and what it
  unfolds to, an arrow given by cases, a sum in `lp G 2`. None was wrongly
  accepted.
- **No theorem is lost** in any of the 1822 earlier modules, and none refuses more
  than before.
- **4551 declarations of the 2022 modules are refused.** In the 1822 earlier
  modules it is 4072 (4288 before), of which 1015 are in the 111 on category theory
  (1030). The 200 new modules refuse 479, of which 115 are in the 14 on category
  theory; 131 of them refuse none.

## 0.154.0

More of analysis, topology, combinatorics, algebra, number theory, geometry,
measure theory and probability: the 1623rd to 1822nd modules, with 11% fewer
refusals in the modules imported before and 395 more theorems there. 154780
theorems across 1822 modules (138956 across 1622), each verified by Lean, and
4786 definitions (4127). The new modules are on connected, irreducible and
Lindelöf spaces, Hausdorff dimension, bounded variation, seminorms and the
spectral norm, Fredholm operators, test functions, meromorphic functions, implicit
functions, convex segments, immersions, oriented angles, projective and Jacobian
coordinates of elliptic curves, structure sheaves, pullbacks of schemes, homology
data and spectral objects, matroid circuits and ranks, Hamiltonian cycles, Young
diagrams, primitive recursion, conditional independence, hitting times and
upcrossings, zeta functions, Pell's equation, fractional ideals, Hahn series,
perfections, Lie subalgebras, formal concepts and ordinals of ZFC.

- **Definitions of category theory and algebraic geometry unfold wherever their
  value can be written**, not only to the structures the importer lists, and so do
  functors defined elsewhere (`Opens.map`). `ShortComplex.PreservesHomology`
  imports 74 theorems (48 with 0.153.0), `AlgebraicGeometry.Scheme` 142 (124), and
  `Comma.Over.Basic` 264 (244).
- **The diagrams of limits are seen through:** `cospan f g` and `span f g` at their
  points and arrows, and a kernel's or an equalizer's fork made of an arrow.
  `Limits.Shapes.Multiequalizer` imports 205 theorems (178).
- **An arrow between two arrows of `Cat` is a transformation of them**, and one
  between presheaves on a space a natural transformation. `Category.Cat` imports 59
  theorems (27), and `Topology.Sheaves.Stalks` 48 (34).
- **A category's zero arrow has one spelling**, the numeral `0`.
  `ShortComplex.Exact` imports all of its 144 theorems (125).
- **A theorem's hidden argument may be read back as another proof of the same
  proposition**, among those Lean sets apart: any two are equal.
- **Fixed: the universe of a type taken from a family**, `α(i)`, was `Type` where the
  family is a local variable, whatever its own. A definition whose type mentions
  one could be refused (`TypeVec.Arrow`).
- **Fixed: Lean rejected correct statements** of `ZFC.PSet`,
  `MorphismProperty.Representable` and `Ring.StandardPart`, all new. None was
  wrongly accepted. One theorem of the last is refused: Lean finds an instance it is
  stated at only with a setting Mathlib turns off for it.
- **No theorem is lost** in any of the 1622 earlier modules, of which 158 have other
  Lean text.
- **4288 declarations of the 1822 modules are refused.** In the 1622 earlier
  modules it is 3675 (4146 before), of which 1018 are in the 107 on category theory
  (1261). The 200 new modules refuse 613, of which 12 are in the 4 on category
  theory; 131 of them refuse none.

## 0.153.0

More of topology, algebra, analysis, combinatorics, measure theory, order and
geometry: the 1423rd to 1622nd modules, and 137 more theorems in the modules
imported before. 138956 theorems across 1622 modules (124520 across 1422), each
verified by Lean, and 4127 definitions (3597). The new modules are on partial
homeomorphisms, coverings and CW complexes, extended charts and vector fields of
manifolds, box integrals, orthogonal projections, Schwartz functions, matroids,
walks, matchings and diameters of graphs, multigraphs, partial recursive
functions, densities of kernels, Gaussian distributions and moments, normal and
separable closures, cyclotomic extensions, units of number fields, modular forms,
Lagrange interpolation, root systems, the Jacobson radical, Picard groups,
nilpotent Lie algebras, `p`-groups, group homology, tropical numbers, ZFC sets,
Krull dimension, sublists, Weierstrass curves, mapping cones and truncations of
triangulated categories.

- **Representations are seen through as objects of their category:** `Rep.of ρ` has
  the type and the action it is made of, `X ⊗ Y` is the tensor product of the two
  actions, `𝟙_` is the trivial one, and `forget₂` gives the module it is on.
  `RepresentationTheory.Rep.Basic` imports 118 theorems (76 with 0.152.0).
- **Types defined as a subtype, or by a `match`, are seen through.** An infinite
  place of a number field is the absolute value it is:
  `NumberField.Completion.InfinitePlace` imports 50 theorems (1), and
  `SpecialFunctions.Complex.Circle` all of its 85 (64).
- **`x ∈ s` works on ZFC sets and classes, box partitions and boxes**, whose
  elements' type is fixed by the type itself: `ZFSet`, `PSet` and `Class`,
  `BoxIntegral.Prepartition` and `TaggedPrepartition`, and `BoxIntegral.Box`. See
  `doc/language_spec.md`.
- **`0 < p` is one statement** whether its order is a linear order's own or that of
  the lattice the linear order gives.
- **The laws of an operation are classes:** `Std.Commutative` and
  `Std.Associative` are instances for `Finset.fold` and `Multiset.fold`, of which
  the import had nothing.
- **Fixed: Lean rejected correct statements** of `GradedObject`,
  `Monoidal.DayConvolution` and `VectorField.LieBracket`, all new. None was
  wrongly accepted. One theorem of the last is refused: Lean finds an instance it
  is stated at only with a setting Mathlib turns off for it.
- **Fixed: the checker stopped with an internal error**, "cannot hash an open
  term", where an implicit argument would name a variable bound further in
  (`Topology.VectorBundle.Hom`). It is an error of the declaration now.
- **Modules with long statements import faster:** `Hypercover.One` in half the
  processor time. The checker looked for universe levels still to solve in a
  declaration's JSON, and now does so in its terms.
- **27 of the 1422 earlier imports are written differently**, and no theorem is
  lost in any module.
- **4146 declarations of the 1622 modules are refused.** In the 1422 earlier
  modules it is 3463 (3613 before), of which 1091 are in the 97 on category theory
  (1095). The 200 new modules refuse 683, of which 170 are in the 10 on category
  theory; 127 of them refuse none.

## 0.152.0

More of topology, measure theory, linear algebra, analysis, algebraic geometry
and number theory: the 1223rd to 1422nd modules, with 12% fewer refusals in the
modules imported before and 336 more theorems there. 124520 theorems across 1422
modules (111281 across 1222), each verified by Lean, and 3597 definitions (3060).
The new modules are on convolutions, inner products, isometric actions and
dilations, uniform groups, diffeomorphisms, fiber bundles, spheres, affine bases,
bilinear forms, Clifford and exterior algebras, root systems, resultants,
multivariate power series, Hahn series and Witt vectors, heights of ideals,
filtrations, commutators and torsion, representations, places of number fields,
modular forms, vector, Hausdorff and Stieltjes measures, fundamental domains,
variance and probability mass functions, Archimedean classes, intervals, lists and
tuples, affine schemes and affine elliptic curves, the homology of short
complexes, and triangulated categories.

- **`@h` is a variable with none of its arguments filled in**, and `@h(a, b)` gives
  them by position, the hidden ones too, as in Lean. A property of ring
  homomorphisms, `P: {R: Type} → {S: Type} → (f: R → S) → Prop`, had no spelling
  where no visible argument followed, and what mentioned it was refused.
  `RingTheory.LocalProperties.Basic` imports 36 theorems (8 with 0.151.0),
  `AlgebraicGeometry.Morphisms.Basic` 35 (17) and `Data.PFun` 90 (81). See
  `doc/language_spec.md` §5.4.
- **Modules are seen through as objects of their category:** the elements of
  `ModuleCat.of R X` are `X`'s, those of a module with its scalars restricted are
  the module's, and `X ⊗ Y` there is the tensor product.
  `ModuleCat.Monoidal.Basic` imports 67 theorems (8), `ModuleCat.ChangeOfRings` 59
  (29) and `ModuleCat.Presheaf` 35 (8).
- **Sums, products and opposites of functions apply to a point:** `(f + g)(x)`, and
  the same for `-`, `*`, `/`, `^` and a numeral. `Measure.WithDensity` imports 89
  theorems (77), and `VectorBundle.MDifferentiable` 82 (70).
- **Constructors that do not read back are left out first**, before the
  projections of their structure, which failed only for naming them.
- **Fixed: Lean rejected correct statements** of `AEEqFun`, `LpSpace.Indicator`,
  `ContinuousAffineMap`, `RingedSpace.OpenImmersion`,
  `ProbabilityMassFunction.Basic`, `DerivedCategory.Ext.Basic` and
  `GradedAlgebra.RingHom`, and ran out of time on `AffineScheme`, all new. None was
  wrongly accepted. The generated Lean gives every argument of a proof whose
  implicit ones its place does not tell.
- **A declaration takes at most a million characters.** A few, which read back only
  with every implicit argument named, take more, and Lean does not check them
  within its time limit (`PreOneHypercover.isoMk_aux`). They are refused.
- **Modules with long statements import faster:** `Hypercover.One` in half the
  time. The importer put a function's arguments into the types of all its
  parameters again for each argument.
- **106 of the 1222 earlier imports are written differently**, and no theorem is
  lost in any module.
- **3613 declarations of the 1422 modules are refused.** In the 1222 earlier
  modules it is 2754 (3141 before), of which 980 are in the 91 on category theory
  (1045). The 200 new modules refuse 859, of which 115 are in the 6 on category
  theory.

## 0.151.0

More of analysis, algebra, topology, order, measure theory and category theory:
the 1023rd to 1222nd modules, with 15% fewer refusals in the modules imported
before and 431 more theorems there. 111281 theorems across 1222 modules (97907
across 1022), each verified by Lean, and 3060 definitions (2671). The new modules
are on quaternions, polynomials, matrices, affine maps, extensions and
localizations of rings, congruences, power series expansions, Fréchet
derivatives, C⋆-algebras, seminorms, manifolds, the upper half plane, oriented
angles, simple functions, stopping times and conditional probability, homotopies,
coverings, semicontinuity, complete lattices, extended reals, paths and subgraphs
of graphs, sequences, sieves, shifts, and schemes.

- **`x ∈ s` works on every type of Mathlib's with a membership of its own** whose
  elements' type is one of its arguments: partial values, sequences,
  ultrafilters and filter bases, `Cycle`, `Sym`, `Finmap`, fractional and
  homogeneous ideals, Lie ideals, pointed and proper cones, convex bodies,
  partitions, first-order substructures and theories. `Data.Part` imports 154
  theorems (106 with 0.150.1), `Lie.Ideal` 79 (53), and `Ultrafilter.Defs` all of
  its 69 (46).
- **Types defined as another type are seen through:** `Quaternion(R)` is the
  quaternion algebra it abbreviates, and a formal power series,
  `FormalMultilinearSeries`, is applied as the family it is. `FDeriv.Analytic`
  imports 80 theorems (56), `Analytic.Constructions` 210 (195), and the new
  `Algebra.Quaternion` 290.
- **Arrows of induced and reversed categories are seen through:** those of group
  objects, full subcategories and sheafed spaces are the arrows they are induced
  from, those of `Cᴹᵒᵖ` are `C`'s, and `X ⊗ Y` there, in `Cᵒᵖ` and between
  endofunctors is what the monoidal structure defines. `Monoidal.Opposite`
  imports 94 theorems (36), `Monoidal.Grp` 182 (140), `Monoidal.Braided.Basic`
  130 (104) and `Monoidal.Cartesian.Grp` 78 (64).
- **`⊆`, `∪` and `∩` at a type that is no collection** are imported as the Lean
  constants they are: ProofLang's operators are those of collections.
- **Fixed: Lean rejected correct statements** of `Monoidal.End`,
  `RingedSpace.LocallyRingedSpace`, `Extension.Presentation.Submersive` and
  `Order.DirectedInverseSystem`, all new. None was wrongly accepted. The
  generated Lean states a class's implicit argument that search would not find,
  an instance that is a field of a structure, and every argument of an equation
  between a composition and an arrow given as its structure.
- **51 of the 1022 earlier imports are written differently**, and no theorem is
  lost in any module.
- **3141 declarations of the 1222 modules are refused.** In the 1022 earlier
  modules it is 2489 (2945 before), of which 930 are in the 78 on category theory
  (1088). The 200 new modules refuse 652, of which 115 are in the 13 on category
  theory.

## 0.150.1

Less memory for Lean where ProofLang reads compiled modules. What is imported and
certified does not change.

- **`import-lean` takes 0.3 to 0.9 GB in Lean, not about 2 GB.** The program that
  exports a module loaded it beside its own copy of `Lean`, so what both need was
  in memory twice. It is now compiled first, and called from a Lean file that
  imports it and the module. `lake` no longer waits beside it. An import may take
  about half a second longer.
- **Certificates take 0.3 to 0.5 GB, not 1.7 GB**, in the same way.
- A module that declares a name `Lean` has too cannot share its environment: it is
  read as before, with the memory of before.

## 0.150.0

Category theory with 41% fewer refusals in the modules imported before, and
arithmetic, analysis, probability, geometry and combinatorics: the 825th to
1022nd modules, and 412 more theorems in the earlier ones. 97907 theorems across
1022 modules (81145 across 824), each verified by Lean, and 2671 definitions
(2112). The new modules are on trigonometric and exponential functions, Fourier
series and the zeta function, `Lᵖ` spaces, martingales and laws, extended
nonnegative reals, derivatives, manifolds and vector bundles, elliptic curves,
affine and Euclidean geometry, `p`-adic numbers, prime spectra, permutations and
nilpotent groups, graphs, lists, first-order structures, paths and connected
sets, uniform convergence, and group objects and rigid monoidal categories.

- **`--nice` runs Lean at a lower CPU priority**, before or after any command:
  `prooflang verify example --nice`. On macOS and Linux Lean starts through
  `nice -n 10`, which `lake build`'s processes inherit. Where there is no `nice`,
  as on Windows, it warns and Lean runs as usual.
- **Definitions by cases are seen through:** `match` and `casesOn` reduce at a
  value one of their cases has the form of. `Limits.Shapes.Equalizers` imports
  166 theorems (126 with 0.149.0), `Multiequalizer` 178 (146), and
  `BinaryBiproducts` 173 (144).
- **More of category theory is seen through:** compositions of functors
  associate, `(F ⋙ G).map f` is `G.map (F.map f)`, and a natural transformation
  is the one of its components. `MorphismProperty.Comma` imports 138 theorems
  (86), `Monoidal.Mon` 295 (239), `StructuredArrow.Basic` 294 (256) and
  `Comma.Over.Basic` 236 (208).
- **An unfolding whose laws do not read back keeps its data:** only the laws are
  left to Lean, where a proof inside the data has to stay (`Sieve.functor`).
- **Fixed: Lean rejected correct statements** of `Group.AddChar`,
  `Spectrum.Prime.Basic`, `Monoidal.Grp`, `Sites.Hypercover.Zero` and
  `Kernel.Composition.MapComap`, all new. None was wrongly accepted. The
  generated Lean states an instance that only unfolding a definition finds, and
  the type of a result or a λ at a type synonym. A module that has a definition
  by cases sets `smartUnfolding false`.
- **98 of the 824 earlier imports are written differently**, and no theorem is
  lost in any module.
- **2945 declarations of the 1022 modules are refused.** In the 824 earlier
  modules it is 2080 (2641 before), of which 783 are in the 72 on category
  theory (1334). The 198 new modules refuse 865, of which 305 are in the six on
  category theory.

## 0.149.0

Category theory with 30% fewer refusals, and more of algebra, analysis,
topology, order and measure theory: the 645th to 824th modules, and 424 more
theorems in those imported before. 81145 theorems across 824 modules (68964
across 644), each verified by Lean, and 2112 definitions (1661). The new modules
are on exact sequences and homological complexes, subobjects and sheaves,
localizations of monoids, groups with zero, greatest common divisors, monoid
algebras, Lie algebras, spectra, separable polynomials and perfect fields,
Dedekind domains and valuation subrings, bounded and positive operators, the
exponential, the Gamma function, convex hulls, bounded continuous functions,
ultrafilters, the Lebesgue measure and decomposition, probability kernels,
chains and well-founded relations, countable sets and quadratic integers.

- **More of category theory is seen through:** `F ⋙ 𝟭 D` is `F`, `(p.1, p.2)` is
  `p`, `𝟙 (op X)` is `(𝟙 X).op`, `g.op ≫ f.op` is `(f ≫ g).op`, and `(F ⋙ G).op`
  is `F.op ⋙ G.op`. `StructuredArrow.Basic` imports 256 theorems (184 with
  0.148.0), `SimplicialObject.Basic` 172 (122), `Limits.Cones` 224 (184),
  `Comma.Over.Basic` 208 (171), and `Opposites` 191 (156), with none refused.
- **An unfolding is given up only when nothing repairs it.** One that does not
  read back is tried with its implicit arguments named, then with its proofs
  left to Lean, and what it mentions is settled first. An import also brings the
  definition an unfolding needs, as `Functor.flip` for `coyoneda`.
- **`1 ≤ 1 + 1` at `ℕ` meets `1 ≤ 2` at `Fin 4`**, as the order of `Fin n` is the
  one of the values.
- **Fixed: Lean rejected correct statements** of `Order.Group.Abs`,
  `Complex.Circle`, `Multiset.Fintype`, `Multilinear.Basic`,
  `TensorProduct.Basic` and `ShrinkYoneda`, all new. None was wrongly accepted.
  The generated Lean writes `|(|a| - |b|)|`, gives an argument that takes an
  instance first as `@h`, and states the type of an inverse at a type synonym
  and a level that only an instance fixes. A module's own irreducible definition
  is imported as the Lean constant.
- **Checking is faster where terms are large:** substitutions share what they
  leave unchanged. The 0.148.0 imports of `Limits.Cones` and `Comma.Basic` are
  checked in about 40% less time. One of ordinary size takes as long as before.
- **131 of the 644 earlier imports are written differently**, and no theorem is
  lost in any module.
- **2641 declarations of the 824 modules are refused.** In the 644 earlier
  modules it is 1945 (2478 before), of which 1048 are in the 57 on category
  theory (1508). The 180 new modules refuse 696, of which 286 are in the 15 on
  category theory.

## 0.148.0

The categories of groups, rings, modules and spaces, homology, and more of
algebra, order, analysis and topology: the 516th to 644th modules, and 102 more
theorems in those imported before. 68964 theorems across 644 modules (60495
across 515), each verified by Lean, and 1661 definitions (1388). The new modules
are on the categories `GrpCat`, `MonCat`, `RingCat`, `ModuleCat`, `TopCat` and
`Cat`, homotopies and short complexes, simplicial objects, binary products and
preserved limits, indicator functions, opposites, free monoids, closure
operators, upper and lower sets, compact sets, open subgroups, presentations of
modules, localizations at a prime, number fields, L-series, the mean value
theorem, dominated convergence, and Haar and probability measures.

- **An arrow of a concrete category is the homomorphism it is:** `X ⟶ Y` in
  `GrpCat` is `GrpCat.Hom X Y`, and `GrpCat.of ↑X` is `X`. `Grp.Basic` imports
  129 theorems (49 with 0.147.0), `MonCat.Basic` 130 (64) and `TopCat.Basic` 41
  (12).
- **A proof in an unfolding may be `_`**, which Lean finds: `extern Three →
  Checked = Foo.three unfolds to CheckedMk(3, _)`. Where data is expected it is
  `PL3009`. An import writes it for a proof that does not read back, where it
  dropped the whole unfolding before.
- **Sums at `ℕ` meet once their numerals are added up** (`n + 1 + 1` is `n +
  2`), a λ applied to arguments has the meaning of its body at them, and a
  category's zero arrow is `0`.
- **`∈` at 19 more kinds of subsets**, such as `SubAddAction`, `Sublattice`,
  `LieSubalgebra`, `OpenSubgroup` and `Compacts`. `SubMulAction` imports 102
  theorems (78 with 0.147.0).
- **An extern that does not read back is tried with its implicit arguments
  named** in every module that has one, not only beside an extern that unfolds.
- **Fixed: Lean rejected correct statements** of `ModuleCat.Basic`,
  `ShortComplex.ModuleCat`, `SimplicialSet.StdSimplex` and `Set.Piecewise`. None
  was wrongly accepted. The generated Lean names the category an arrow's
  function is taken at, and checks an unfolding about category theory with
  `backward.isDefEq.respectTransparency false`, as Mathlib compiles many of
  them. `Set.piecewise_comp`, at an instance given by hand, is refused.
- **Fixed: an import could leave out an instance Lean does not find**, where its
  class is written by an abbreviation (`GradedAlgebra` for `GradedRing`) and
  Mathlib registers it in one file only. Lean rejected the result.
- **Fixed: importing `SimplexCategory.Basic` never finished.**
- **104 of the 515 earlier imports are written differently**, and no theorem is
  lost in any module. `ContinuousFunctionalCalculus.Order` imports all 91 of its
  theorems (80 before), `Whiskering` 86 (75) and `Limits.Shapes.Kernels` 129
  (119).
- **2478 declarations of the 644 modules are refused**, 1508 of them in the 57
  on category theory (1410 in the first 48, which refused 1496) and 354 in the
  120 other new modules.

## 0.147.0

Order, algebra, topology, analysis and more of category theory: the 438th to
515th modules, and 167 more theorems in those imported before. 60495 theorems
across 515 modules (52788 across 437), each verified by Lean, and 1388
definitions (1120). The new modules are on finite intervals, absolute values,
tensor products, direct sums, torsion, flat and Artinian modules, Galois
extensions, matrix inverses, homeomorphisms, seminorms, normed rings,
derivatives of products, the logarithm, Cauchy's integral, and, in category
theory, objects over another, pullbacks, kernels, biproducts, filtered and
monoidal categories.

- **A definition that leaves an instance to search unfolds:** the instance is
  the definition's own parameter where one alone has the type. Before, none did,
  which is most of a category theory module's. `Limits.Cones` imports 184
  theorems (146 before), `Limits.HasLimits` 180 (160), `Comma.Arrow` 82 (62) and
  `Enumerative.Composition` 122 (103).
- **More of category theory is seen through:** the category of objects over
  another (`Over`, `Under`, `StructuredArrow`) as the comma category it is, the
  one object of `Discrete PUnit`, and arrows between monoid objects and between
  lax monoidal functors.
- **Natural numbers by definition:** `Nat.succ(n)` is `n + 1` for any `n`, `n + 1
  - 1` is `n`, `a < b` at `ℕ` is `a + 1 ≤ b`, and Lean's own form of a numeral at
  a `Fin` type is that numeral. `Fin.Tuple.Basic` imports 167 theorems (153) and
  `Determinant.Basic` all 90 of its own (85). Also, `a ≠ b` is `¬a = b`.
- **The generated Lean sets `maxSynthPendingDepth` to 3**, as Mathlib does:
  Lean's own value is too low for some of its statements.
- **Fixed: Lean rejected correct statements.** None was wrongly accepted.
  - A function at a type synonym that has an instance left to search
    (`GaloisConnection` with a map to an `OrderDual`): its type is stated.
  - `WellPowered.{w}` and the like, whose level only an instance fixes: it is
    stated.
  - A definition that is a construction of category theory, and the check of a
    proof Lean abstracted: every argument is stated.
- **`import-lean --all` leaves out a `meta def`**, which states no mathematics:
  code that builds Lean's syntax, and Mathlib's library notes, which counted as
  definitions before.
- **A definition used where its universe level must be stated is imported as an
  extern** (`Surjective(OrdinalPred.{u})`). Three on cardinals now are.
- **68 of the 437 earlier imports are written differently**, and no theorem is
  lost in any module.
- **2176 declarations of the 515 modules are refused**, 1496 of them in the 48
  on category theory (638 in the first 31, which refused 757) and 103 in the 61
  other new modules.

## 0.146.0

Algebra, analysis and measure theory: the 398th to 437th modules, and 139 more
theorems in those imported before. 52788 theorems across 437 modules (46241
across 397), each verified by Lean, and 1120 definitions (938). The new modules
are on polynomials and power series in several variables, valuations,
localization, tensor products, quadratic forms, affine subspaces, free groups,
derivatives, analytic functions, `Lp` spaces, integrals over sets and
intervals, extended and irrational numbers, relations and graph cliques.

- **One name per definition:** a module's definitions are imported in dependency
  order. One mentioned before its turn became an extern as well, and what used
  both names was refused. `Limits.HasLimits` imports 160 theorems (97 before)
  and `Comma.Arrow` 62 (24).
- **An extern may unfold to a body that mentions one of the module's own
  definitions**, where it was opaque.
- **Abbreviations of types are seen through:** `StrongDual`,
  `LinearMap.BilinMap` and `LinearMap.BilinForm` as the linear maps they stand
  for. `QuadraticForm.Basic` imports 159 theorems and
  `Trigonometric.Deriv` 148, where 139 and 136 did without this release's
  changes.
- **`∈` at an `AffineSubspace`**: `p ∈ s` at a point `p` of it.
- **222 of the 397 earlier imports are written differently**, most only in the
  order of their declarations, and no theorem is lost in any module.
- **1402 declarations of the 437 modules are refused**, 757 of them in the 31
  on category theory (879 before) and 124 in the 40 new modules.

## 0.145.0

Analysis, linear algebra and basics: the 362nd to 397th modules, and 86 more
theorems in those imported before. 46241 theorems across 397 modules (42728
across 361), each verified by Lean, and 938 definitions (852). The new modules
are on the complex numbers, Euclidean space, normed spaces, limits, square
roots and powers, integrals over an interval, dual spaces, determinants, linear
maps as matrices, rings, power series, finite types, and braided categories.

- **Mathlib's abbreviations are seen through:** `EuclideanSpace` as the `PiLp 2`
  it stands for, and `∈` at a `Subspace`, as at a `Submodule`. `PiL2` imports
  116 theorems and `LinearAlgebra.Dual.Lemmas` 106, where 74 and 87 did without
  this release's changes.
- **More of category theory's definitions unfold:** equivalences, adjunctions,
  limits and colimits, and morphisms of cones and comma objects that are
  written out, and the arrows of an equalizer's shape. 73 more theorems in the
  28 earlier category theory modules: `Comma.Basic` 150 (122), `Equalizers` 118
  (105), `Equivalence` 140 (129).
- **`0 + 1` is `1` also where a type keeps Lean's own form of a numeral**
  (`NeZero (0 + 1)`), which adds 10 theorems on `Fin.snoc` and
  `Fin.insertNth` in `Topology.Constructions` and `Topology.ContinuousOn`.
- **Fixed: a `∑`, `∏` or set image whose terms have a type that depends on the
  index stopped the compiler** with an internal error. The type is reduced
  until it does not depend on it, or is a type error.
- **Fixed: Lean rejected correct statements.** None was wrongly accepted.
  - One with a class as the hypothesis of an implication (`∀ P: IsMaximal(P) →
    …`): the generated Lean binds it, so that what follows has the instance.
  - One with a parameter that gives an instance only under a hypothesis (`h: a
    = 0 → Nonempty(ι)`): `[h : …]` is an error in Lean.
  - An import that uses an instance Lean's search does not find by itself: the
    order of `ℂ` and of an `RCLike` field, an instance only where
    `ComplexOrder` is open, and `decidableEq_of_subsingleton`. It is stated.
- **44 of the 361 earlier imports are written differently**, and no theorem is
  lost in any module.
- **1423 declarations of the 397 modules are refused**, 879 of them in the 31
  on category theory (812 in the first 28, which refused 895).

## 0.144.0

More of category theory: the 346th to 361st modules, and 411 more theorems in
the 12 imported before. 42728 theorems across 361 modules (41059 across 345),
each verified by Lean, and 852 definitions (738). The new modules are on
functor categories, comma categories, whiskering, limits, products, equalizers,
zero morphisms, groupoids, and preadditive and monoidal categories.

- **Category theory's definitions are seen through, as in Lean:**
  - An arrow is the type its category defines it to be: between functors a
    natural transformation (`NatTrans.app(α, X)` with `α: F ⟶ G`), between
    cones, cocones and objects of a comma category their own morphism, in a
    product category a pair (so `f.1` is a component), and in an opposite
    category an arrow the other way. Not at a local `Category` instance.
  - `(F ⋙ G).obj X` is `G.obj (F.obj X)`, `(𝟭 C).obj X` is `X`, and a
    constant functor's value is its constant.
  - `op (unop X)` is `X`, and two structures built from the same data are
    equal whatever their proofs.
- **`CategoryTheory.Equivalence` imports 129 theorems (18 before)**,
  `Adjunction.Basic` 115 (43), `NatIso` 59 (7), `Limits.Cones` 146 (78),
  `Opposites` 152 (107), `Yoneda` 82 (50) and `Products.Basic` 59 (33).
- **A λ may bind an implicit argument**: `λ {x: α} ↦ b` and `λ ⦃x: α⦄ ↦ b`, as
  Lean's `fun {x} => b`. The importer writes the action of a functor on arrows
  so.
- **`projects field N of Ctor` takes the arguments of a field that is a
  function**, as parameters after the structure value: `Functor.obj` at a
  functor and an object. Such an extern was opaque.
- **`import-lean` keeps more unfoldings**: those of functors, natural
  transformations, isomorphisms and cones written out (`Functor.op`). An
  extern whose unfolding does not read back no longer costs others theirs.
- **Fixed: a λ whose result type depends on its variable stopped the
  compiler** with an internal error, where one result type is expected. The
  type is reduced until it does not depend on it, or is a type error.
- **Fixed: Lean rejected a statement that uses a local instance of a type
  written otherwise**, as `colimit.post_post`'s `h : HasColimit ((F ⋙ G) ⋙ H)`
  where `HasColimit (F ⋙ (G ⋙ H))` is wanted. The import states the instance.
- **91 of the 333 other earlier imports are written differently**: most state
  that a function field (`Equiv.toFun`) projects its structure, or keep an
  unfolding. 9 theorems are new there, and none is lost in any module.
- **About 900 declarations of the 28 category theory modules are still
  refused** (about 900 of the first 12 were, now 408), 196 of them in
  `Limits.Cones`.

## 0.143.0

The start of category theory, and integration: the 312th to 345th modules,
41059 theorems across 345 modules (38305 across 311), each verified by Lean,
and 738 definitions (645). The new ones are on categories, functors, natural
transformations, adjunctions and cones, the Lebesgue and Bochner integrals,
independence, inner products, the mean value theorem, order ideals, Zorn's
lemma, number theory, finite fields, Sylow subgroups and eigenspaces.

- **`∈` at an order's ideal, filter, flag or cofinal set, and at a connected
  component of a graph** (`x ∈ I` at `I: Order.Ideal(P)`), as at a subgroup
  since 0.135.0. It was a type error, and the importer refused 36 theorems of
  `Order.Ideal` and `Order.Zorn` that state it.
- **Fixed: the Lean check of an extern failed on correct declarations.** A
  project that declared one of these did not verify; none was wrongly
  accepted.
  - One whose parameters state universe levels, as most of category theory's
    do (`Prefunctor`, `Equivalence`, `Adjunction`): the check gave the levels
    in the order of mention, not in Lean's. It leaves them to Lean.
  - One with two instances of one class at one type
    (`AEStronglyMeasurable`'s two `MeasurableSpace α`): Lean's search found
    the later for both. Each is given.
  - One with a hypothesis that starts with an implicit binder
    (`Sylow.directProductOfNormal`'s `∀ {p} [Fact p.Prime], …`).
- **About 900 declarations of the 12 category theory modules are refused**,
  most for a definition that ProofLang's checker does not unfold: an
  arrow between functors as a natural transformation, `(F ⋙ G).obj X` as
  `G.obj (F.obj X)`. `CategoryTheory.Equivalence` imports 18 theorems and
  refuses 174 declarations.

## 0.142.0

Universe levels a statement needs can be stated, which opens cardinals and
ordinals: the 289th to 311th modules, 38305 theorems across 311 modules (36368
across 288), each verified by Lean, and 645 definitions (635). The new ones
are on cardinals, ordinals, small types and the dimension of a module.

- **Universe levels can be stated**, as in Lean: `Cardinal.{u}`,
  `Small.{w, v}(α)`. An extern declares its universe parameters, in Lean's
  order, `extern Small.{w, v}(α: Type(v)) → Prop = Small`, and a use of it
  then states all of them, or none. The levels are part of the statement.
  Existing sources mean what they did, and keep their semantic hashes.
  Levels stated wrongly are the new error `PL2021`.
- **`import-lean` states the levels Lean may not find**: those of a constant
  whose parameters do not fix them all (`Cardinal.{u}`,
  `Cardinal.lift.{v, u}`), and of a function given without the argument that
  would (`Surjective(OrdinalPred.{u})`). A declaration about a constant with a
  universe its type does not mention, as `Small.{w}`, was refused, and Lean
  rejected the imports of cardinals and ordinals.
- **33 of the 288 earlier imports are written differently**, those that
  mention such a constant (`ULift`, `PUnit`). 15 of their definitions
  (`Equiv.equivPUnit`) are now externs that unfold to the same body, as a
  ProofLang definition declares no levels. No theorem is lost, and
  `Module.Finite.shrink` is new.
- **`verify --offline` compares the levels a source states** with the
  certificate's. A level left out is not compared, as before.
- **The native prover proves nothing about an extern that declares its
  levels**: that needs Lean.
- **Two universe levels are equal when they are at every value of their
  variables**: `max(u, v) + 1` is `max(u + 1, v + 1)`. Some such pairs were a
  type error.

## 0.141.0

Analysis: the 259th to 288th modules, 36368 theorems across 288 modules (31467
across 258), each verified by Lean, and 635 definitions (555). The new ones
are on uniform and metric spaces, compactness, infinite sums, continuous
linear maps, norms, asymptotics, derivatives, convexity, trigonometry, real
powers, measure theory and graphs.

- **`|x|` is imported where Lean's search may miss its instances** (the
  importer): its lattice and its group are both stated, `abs{l, g}(x)`, as
  `+` and the like state theirs since 0.139.0. It was refused.
- **`SetRel(α, β)` is a set**: Mathlib's abbreviation of `Set(α × β)`, which
  uniform spaces are stated with, has a set's `∈`, `⊆`, `∪` and the like. It
  was an error, "expected a set".
- **Fixed: an import left to Lean's search an instance built on a hidden
  one**: of `[ua1 ua2 : UniformSpace α]`, the uniformity of `α × β` built on
  `ua1` was read as the one built on `ua2`, and Lean rejected the theorem
  (`uniformContinuous_inf_dom_left₂`). It is stated.
- **Fixed: a call at a type synonym, given where what the synonym unfolds to
  is expected**, as the product of a list of `Function.End(α)` where a
  function `α → α` is, failed in Lean (`LipschitzWith.list_prod`). The
  generated Lean gives the call the synonym first.

## 0.140.1

Only the project's own CI changes; the compiler is that of 0.140.0.

- **CI takes 6 to 7 minutes, not 25 to 30**, with the same checks: each test
  suite is split over several runners that use all of their cores, and the
  examples are certified in a job of their own, several at a time, so that the
  offline verification no longer waits for the Lean-backed tests. A test
  checks that the shards leave no test out.

## 0.140.0

Fewer refusals in the same 258 modules: 31467 theorems (31211 before), each
verified by Lean, and 555 definitions (539).

- **An import names the implicit arguments ProofLang would infer otherwise**
  (the importer). Lean's `e⁻¹ x`, of an automorphism `e: MulAut(G)`, takes
  `e⁻¹` as a `MulEquiv(G, G)`, which `MulAut(G)` abbreviates; ProofLang took it
  as a `MulAut(G)`, another statement, and refused it. It is written
  `DFunLikeCoe{F := MulEquiv(G, G), …}(inv(e), x)`. Only a theorem or
  definition that reads back otherwise is written so; the text of the rest is
  unchanged.
- **A numeral that is a variable is imported**, as Lean's constant:
  `OfNatOfNat(n)`. 68 of the 70 theorems refused for one, as
  `Nat.cast_ofNat`, now import.
- **A proof of `s ⊆ t` applies to a member**: `h(hx)` proves `x ∈ t` from
  `hx: x ∈ s`, as in Lean. So does one of `S ≤ T` between subgroups,
  submodules, ideals and Mathlib's other subobjects, and a proof of `x ∉ s`,
  `a ≠ b` or `¬p` applies to one of what it denies, giving `false`. It was an
  error, "cannot be applied to arguments". `Subgroup.closure_induction` and
  the like now import.
- **Fixed: a structure's field stated as `∀ ⦃x⦄: …`, applied, failed in Lean**:
  `H.sub(hx)` was given `x` too.
- **Fixed: a function of the empty list whose type is given by name,**
  `f{α := α}(nil)`, left Lean to infer `α`.
- **Fixed: a call whose type is an implicit argument, given an argument at a
  type synonym,** as `sSup(s)` of a set of `OrderDual(α)`, is given its type in
  Lean, which otherwise took the synonym's.

## 0.139.0

Pointwise algebra, and operators at an instance the source states: the 229th
to 258th modules, 31211 theorems across 258 modules (27227 across 228), each
verified by Lean.

- **An import states the instance of an operator Lean's search may miss**
  (the importer): `+`, `-`, `*`, `/`, `^`, `∣`, a written numeral or a cast
  of ℕ or ℤ, at an instance that is not registered (the product of two sets,
  which Mathlib only opens in its `Pointwise` scope), that is built from the
  arguments (a submonoid's own `*`), or beside another that may provide it.
  It writes Lean's constant with the instance in braces,
  `HMulHMul{instHMul{…}}(s, t)`, longer than `s * t`. These theorems were
  refused; 164 of the 228 modules' now import, with 2 definitions. `verify
  --offline` accepts them only with `--trust-elaboration`.
- **An instance beside a rival is stated in full** (the importer): with two
  groups on one type, `inv(a)` did not say which it was at, so an equation
  between the two printed both sides alike.
- **A project's definition taking a family, `{β: ι → Type}`, is given it in
  Lean** where Lean cannot infer it, as an extern already was.
  `Fin.insertNth_rev` failed there with a type mismatch.
- **Thirty modules join the round-trip suite**, 3820 theorems and 40
  definitions. 135 declarations are refused (`doc/roadmap.md` lists why):
  - pointwise operations, of `Mathlib.Algebra`: `Group.Pointwise.Set.Basic`,
    340, `Group.Pointwise.Set.Scalar`, 140, `Group.Pointwise.Finset.Basic`,
    438, `Group.Action.Pointwise.Set.Basic`, 124,
    `Group.Submonoid.Pointwise`, 73, `Group.Subgroup.Pointwise`, 122,
    `Order.Group.Pointwise.Bounds`, 50, `Order.Group.Pointwise.Interval`,
    250, `Module.Submodule.Pointwise`, 46, `Module.Submodule.Bilinear`, 21,
    and `Algebra.Operations`, 117;
  - groups, of `Mathlib.Algebra.Group`: `TypeTags.Basic`, 64, `End`, 138,
    `Conj`, 62, `Subgroup.Map`, 172, `Subgroup.Ker`, 200, and
    `Submonoid.Membership`, 100;
  - rings and modules, of `Mathlib.Algebra`: `Ring.Prod`, 33, `Star.Basic`,
    93, and `Order.Module.Defs`, 178;
  - polynomials, of `Mathlib.Algebra.Polynomial`: `Coeff`, 59, `Eval.Coeff`,
    31, `AlgebraMap`, 125, `Monic`, 76, `Div`, 93, and `Roots`, 157;
  - numbers and tuples, of `Mathlib.Data`: `ZMod.Basic`, 189, `Fin.Basic`,
    80, `Fin.Tuple.Basic`, 145, and `ENat.Basic`, 104.

## 0.138.0

Rings and ideals, subalgebras and polynomials: the 193rd to 228th modules,
27227 theorems across 228 modules (23808 across 192), each verified by Lean.

- **`a ∈ S` works at a subalgebra**, `S: Subalgebra(R, A)`, and at Mathlib's
  `NonUnitalSubalgebra`, `StarSubalgebra`, `IntermediateField`, `Subfield`,
  `NonUnitalSubsemiring`, `NonUnitalSubring`, `TwoSidedIdeal`,
  `SubMulAction` and `Sylow`. It was an error, "expected a set".
- **`(n: R)` casts into more types**: a natural number into a
  `Polynomial(R)`, a `WithBot(R)` or a `WithTop(R)`, as a polynomial's degree
  needs (`(n: WithBot(ℕ))`), and an integer into a polynomial over a ring.
- **An import states which of two instances an operation is at where the
  class has an output** (the importer). `IsScalarTower.Algebra.ext` compares
  `r • x` at two algebras; both sides were printed alike, which Lean rejected.
- **A constant with a universe its type does not mention is refused** (the
  importer), as Mathlib's `Small.{w}`, which ProofLang cannot state. It was
  imported, and made its whole module fail in Lean.
- **Thirty-six modules join the round-trip suite**, 3419 theorems and 75
  definitions. 226 declarations are refused (`doc/roadmap.md` lists why):
  - ideals, of `Mathlib.RingTheory.Ideal`: `Defs`, 20 theorems, `Basic`, 24,
    `Lattice`, 13, `Span`, 74, `Maximal`, 28, `Prime`, 27, `Operations`,
    200, `Maps`, 190, `Quotient.Defs`, 20, `Quotient.Basic`, 14, and
    `Quotient.Operations`, 100;
  - of `Mathlib.RingTheory`: `PrincipalIdealDomain`, 67,
    `Finiteness.Basic`, 61, `Noetherian.Basic`, 44, and `Coprime.Basic`, 140;
  - rings and algebras, of `Mathlib.Algebra`: `Ring.Hom.Defs`, 99,
    `Ring.Subring.Basic`, 151, `Ring.Subsemiring.Basic`, 147,
    `Algebra.Subalgebra.Basic`, 151, `Algebra.Subalgebra.Lattice`, 128,
    `Algebra.Tower`, 54, `Field.Basic`, 45, and `CharP.Defs`, 60;
  - polynomials, of `Mathlib.Algebra.Polynomial`: `Basic`, 213, `Eval.Defs`,
    141, and `Degree.Defs`, 115;
  - groups, of `Mathlib.Algebra`: `Group.Equiv.Defs`, 178,
    `Group.Units.Defs`, 162, `Group.Submonoid.Defs`, 85,
    `Group.Submonoid.Basic`, 61, `Group.Prod`, 130,
    `GroupWithZero.Units.Basic`, 114, and
    `BigOperators.Group.Finset.Defs`, 122; and of `Mathlib.GroupTheory`,
    `Coset.Basic`, 86, and `QuotientGroup.Defs`, 89;
  - `Mathlib.LinearAlgebra.BilinearMap`, 66.

## 0.137.0

Linear algebra: the 169th to 192nd modules, 23808 theorems across 192 modules
(21695 across 168), each verified by Lean.

- **An import writes linear equivalences**, `LinearEquiv(σ){σ' := σ'}(M,
  M₂)`: an implicit argument after an explicit one, which nothing else gives,
  is given by name. Without it the import read back with another meaning and
  was refused.
- **A class's implicit argument is left out where an argument's type gives
  it** (the importer), as `LinearMap.comp`'s `{module_M₂}`, and named where
  nothing does: `AddEquivToIntLinearEquiv{modM := modM, modM₂ := modM₂}(e)`.
- **An instance a statement gives by `let` is stated** (the importer).
  `RingHom.smul_toAlgebra` was printed with it left to search, which finds
  another or none. One that is a proof is refused, since ProofLang cannot
  state it, as is one at `DomMulAct M`, where Lean itself does not see that
  two instances are equal.
- **More of Mathlib's functions verify when used as values** (the code
  generator): one that takes no explicit argument there states its type,
  `(RingHomClass.toRingHom : AlgHom R A B → RingHom A B)`, and one whose
  implicit argument only a class's input mentions is written `@f …`. A type
  whose own type tells Lean nothing, such as `LinearEquiv σ M M₂`, is no longer
  ascribed.
- **Twenty-four modules join the round-trip suite**, 2080 theorems and 46
  definitions, and four of those already there gain 33 theorems, 27 of them in
  `Data.Matrix.Basic`. 92 declarations are refused (`doc/roadmap.md` lists
  why):
  - linear maps and equivalences, of `Mathlib.Algebra.Module`:
    `LinearMap.Defs`, 117 theorems, `LinearMap.End`, 46, `Equiv.Defs`, 101,
    and `Equiv.Basic`, 115;
  - submodules, of `Mathlib.Algebra.Module.Submodule`: `Defs`, 54, `Lattice`,
    61, `Ker`, 45, `Map`, 109, `LinearMap`, 27, and `Range`, 64;
  - of `Mathlib.LinearAlgebra`: `Span.Defs`, 98, `Span.Basic`, 123, `Pi`, 66,
    `Prod`, 138, `Quotient.Basic`, 43, `Basis.Defs`, 84,
    `LinearIndependent.Defs`, 106, and `LinearIndependent.Basic`, 50;
  - algebras, of `Mathlib.Algebra.Algebra`: `Defs`, 43, `Basic`, 60, `Hom`,
    99, and `Equiv`, 173;
  - actions: `Mathlib.Algebra.Group.Action.Defs`, 151, and
    `Mathlib.GroupTheory.GroupAction.Defs`, 107.

## 0.136.0

Numbers in any ring, and matrices: the 151st to 168th modules, 21695 theorems
across 168 modules (19804 across 150), each verified by Lean.

- **`(n: R)` casts a natural number or an integer into any ring**, Lean's `↑n`:
  where an instance in scope gives the cast (`i: Ring(R)`, `Field`, an extern
  of `Semiring` or `AddMonoidWithOne`, …), at externs of `ENat`, `NNReal`,
  `ENNReal`, `EReal`, `NNRat`, `ZMod`, `Cardinal` and `Ordinal`, and at a
  function type or a square matrix whose values have one. It is written, never
  inserted: `x * n` at `x: R` is still an error. Arithmetic states its own
  type, `((n - 1: ℕ): R)`. A declared `coercion` between the two types is used
  instead of the cast.
- **A cast of numerals means the same in Lean** (the code generator):
  `((max(2, 3) - 5: ℕ): ℝ)`, 0, would be -2 as `↑(max 2 3 - 5)`, which Lean
  reads as a real difference. Such an operand now states its type.
- **Matrices take types of any universe**, `Matrix(m, n, α)` and `transpose`,
  and a matrix applies to its indices, `M(i, j)`. `det` takes its instances in
  braces, `det{d}(M)`; its arguments are now in Lean's order, so the semantic
  hash of a statement about `det` changes.
- **An imported constant whose implicit argument nothing tells verifies** (the
  code generator): it is written `@f …`, with every argument, where Lean could
  not infer one that only the result mentions.
- **An import refuses `\`, `|x|` and a matrix's `1` only beside a true rival**
  (the importer): a `Fintype` was taken for a rival of the decidable equality
  these use, and an unrelated instance for one of `|x|`'s.
- **Eighteen modules join the round-trip suite**, 1821 theorems and 19
  definitions, and thirteen of those already there gain 70 theorems. 178
  declarations are refused (`doc/roadmap.md` lists why):
  - numbers in a ring, of `Mathlib.Data`: `Nat.Cast.Basic`, 19 theorems,
    `Nat.Cast.Defs`, 19, `Nat.Cast.Order.Basic`, 14, `Nat.Cast.Order.Ring`, 6,
    `Int.Cast.Basic`, 16, and `Int.Cast.Lemmas`, 58;
  - order, of `Mathlib.Algebra.Order`: `Floor.Ring`, 162, `Floor.Semiring`,
    74, `Field.Basic`, 148, and `GroupWithZero.Basic`, 298;
  - matrices: `Mathlib.Data.Matrix.Basic`, 119, `Mathlib.Data.Matrix.Mul`,
    177, and `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, 85;
  - algebra, of `Mathlib.Algebra`: `BigOperators.Fin`, 152,
    `GroupWithZero.Associated`, 117, and `Ring.Equiv`, 154;
  - numbers: `Mathlib.NumberTheory.Divisors`, 121, and
    `Mathlib.Data.Nat.Factorization.Basic`, 82.

## 0.135.0

Subgroups and multisets: the 136th to 150th modules, 19804 theorems across 150
modules (17195 across 135), each verified by Lean.

- **`∈` works on subgroups and the like**, `x ∈ H` and `∀ x ∈ H: …`, through
  Mathlib's `SetLike`: at a type with an instance of it in scope (`K: S` with
  `i: SetLike(S, G)`), and at an extern of `Subsemigroup`, `Submonoid`,
  `Subgroup` and their additive forms, `Subsemiring`, `Subring`, `Ideal`,
  `Submodule`, `UpperSet`, `LowerSet`, `TopologicalSpace.Opens` and
  `Closeds`, and `Sym2`. An instance of `Membership` or `SetLike` counts
  however it is bound.
- **`∪` and `∩` work on multisets and lists**, as `⊆` does.
- **`x ∈ ↑s` is `x ∈ s`**, for the coercion of a finite set, a subgroup or the
  like to a set, as Mathlib defines it. An unknown finite set is then `s`, not
  the set `↑s`.
- **An import refuses `∈` only beside a true rival** (the importer): another
  `Membership` or `SetLike` at the collection's type. An order there was taken
  for one, and `∈` was refused at an instance the collection's own type fixes.
  A second `Membership` was not seen, and is.
- **A proof of a definition that unfolds to `∀ ⦃x⦄, …` is applied without
  `x`** in the generated Lean too, `h(hx)` as `@h x hx`: an extern's was since
  0.134.0, and a definition's failed in Lean.
- **Fifteen modules join the round-trip suite**, 2576 theorems and 40
  definitions, and ten of those already there gain 33 theorems. 87
  declarations are refused (`doc/roadmap.md` lists why):
  - multisets, of `Mathlib.Data.Multiset`: `ZeroCons`, 99 theorems, `AddSub`,
    83, `MapFold`, 77, `UnionInter`, 73, `Filter`, 74, and `Bind`, 68;
  - `Mathlib.Data`: `Set.Card`, 261, `Finset.Sups`, 178, and `Finset.NAry`,
    96;
  - groups, of `Mathlib.Algebra.Group`: `Subgroup.Defs`, 141,
    `Subgroup.Basic`, 290, `Subgroup.Lattice`, 155, and
    `Submonoid.Operations`, 330; of `Mathlib.GroupTheory`: `OrderOfElement`,
    360, and `Index`, 291.

## 0.134.0

Topological spaces: the 121st to 135th modules, 17195 theorems across 135
modules (15224 across 120), each verified by Lean.

- **An import states an instance made from other instances** (the importer):
  `t₁ ⊓ t₂`, `⊤` and `⨅ i, t i` of topologies, or a member `t i` of a family
  of them. Search finds none of these, so `continuous_iInf_dom` read
  `Continuous(f) → Continuous(f)`, and Lean rejected its module. It is now
  `Continuous{t₁(i)}(f) → Continuous{iInf(t₁)}(f)`.
- **A family of instances, and a quantifier over a set of them, verify in
  Lean** (the code generator): `t: ι → TopologicalSpace(α)` is no instance
  parameter there, as search could not choose a member, and the `t` of `∀ t ∈
  T` and `∃ t ∈ T` is one inside.
- **A theorem may be named by any word of Lean's or Mathlib's**, `infix`,
  `prefix`, `lemma` or `to`. The list of those the code generator quotes was
  incomplete, and a quoted one failed all the same: Lean's axiom report names
  it unquoted, so the audit missed it, and `verify --offline` did not find it
  in the certificate. That was so of `at` too. `verify --incremental` follows
  a citation of one written with or without quotes, and a variable that
  shadows one named so is generated as `over'`, not `«over»'`.
- **`atTop` has its type where nothing else gives it** (the importer's printer
  and the code generator), `FilterNeBot((atTop: Filter(α)))`, and a stated
  instance's implicit argument is named where the instance's own type is
  written otherwise (`atTop{SubtypePreorder(…), α := SetElem(SetIci(a))}`).
  Twelve theorems of modules already in the suite import now.
- **A proof of an extern that unfolds to `∀ ⦃x⦄, …` is applied without `x`**
  (the importer's printer), `h(hx)` for `h: SetPairwiseDisjoint(s, f)`, and
  as `@h x hx` in the generated Lean, which had `h x hx`.
- **An extern whose universe Lean cannot infer verifies** (the code
  generator): `HasEquiv`, in `Sort(max(u, v + 1))`. An auxiliary theorem that
  ties a constant's universe to another type's (`ContinuousMap.uliftEquiv`'s)
  is not imported, as ProofLang does not state it.
- **Fifteen modules join the round-trip suite**, 1959 theorems and 25
  definitions, with 62 theorems refused (`doc/roadmap.md` lists why):
  - topology, of `Mathlib.Topology`: `Bases`, 131 theorems, `Constructions`,
    228, `Inseparable`, 168, `Order`, 182, `Order.IntermediateValue`, 126,
    `Order.OrderClosed`, 184, `Separation.Basic`, 186, and
    `Separation.Hausdorff`, 96;
  - filters, of `Mathlib.Order.Filter`: `Extr`, 155, `Lift`, 71, and
    `IsBounded`, 104;
  - `Mathlib.Data`: `Fintype.Card`, 87, `List.Chain`, 82, `List.Nodup`, 71,
    and `List.Rotate`, 88.

## 0.133.0

Finite sets and filters: the 104th to 120th modules, 15224 theorems across
120 modules (13719 across 103), each verified by Lean.

- **A finite filter or image at a decidability instance that Lean's search
  does not find is not imported** (the importer), as ProofLang does not
  state one: the earlier of two that decide the same
  (`Finset.filter_congr_decidable`, which would have read as `a = a`),
  whether used itself, applied or inside another instance, or one of a
  constant predicate (`Finset.filter_true`, `Finset.filter_false`). Lean
  rejected all three. `verify --offline` reads such theorems as before,
  since any two such instances are equal.
- **An imported definition that a theorem gives as an instance, and that
  Lean's search does not find, is Mathlib's own** (the importer), an
  `extern` instead of a copy: `Filter.lawfulMonad` is about `Filter.monad`.
  Lean does not unfold a copy where it compares instances, and rejected the
  theorem. So are `OrderInfSet.chooseTop` and `OrderSupSet.chooseBot`, whose
  theorems verified before too.
- **Seventeen modules join the round-trip suite**, 1505 theorems and 11
  definitions, with 48 theorems refused (`doc/roadmap.md` lists why):
  - finite sets, of `Mathlib.Data.Finset`: `Image`, 155 theorems, `Filter`,
    26, `Lattice.Basic`, 78, `Lattice.Fold`, 221, `SDiff`, 60, `Disjoint`,
    33, `Range`, 25, `Union`, 46, `Powerset`, 48, `Prod`, 71, `Max`, 104,
    and `BooleanAlgebra`, 62;
  - filters, of `Mathlib.Order.Filter`: `Map`, 196, `Tendsto`, 68,
    `Bases.Basic`, 130, `AtTopBot.Basic`, 82, and `Prod`, 100.

## 0.132.0

Finite sums and products, and the natural numbers' functions: the 88th to
103rd modules, 13719 theorems across 103 modules (12485 across 87), each
verified by Lean.

- **An import writes `∏ x ∈ s: f(x)` and `∑ x ∈ s: f(x)`** (the importer's
  printer) for Lean's `Finset.prod` and `Finset.sum`. They had no spelling
  that parsed, and one such theorem kept its whole module from importing.
- **`finsetProd(s, f)` and `finsetSum(s, f)`** name the same at a function
  that is no λ, which the notation cannot write. At a λ they are the
  notation, with its semantic hash. Without their function
  (`(finsetSum(s): (ℕ → ℕ) → ℕ)`) they keep their type in the generated
  Lean, which could not infer it.
- **A sum at one of two instances is not imported** (the importer): beside a
  second `AddCommMonoid(M)`, `∑ x ∈ s: f(x)` does not tell which one it sums
  with, so a theorem that the two sums agree would have read as `a = a`.
- **`s ≤ t` is not taken for `s ⊆ t` beside a family of orders** (the type
  checker), `o: (β: Type) → LE(β)`, as beside one of those sets since
  0.131.0.
- **Sixteen modules join the round-trip suite**, 1234 theorems and 8
  definitions, with 43 theorems refused (`doc/roadmap.md` lists why):
  - finite sums and products, of `Mathlib.Algebra`:
    `BigOperators.Group.Finset.Basic`, 283 theorems,
    `Order.BigOperators.Group.Finset`, 178, `BigOperators.Ring.Finset`, 36,
    and `BigOperators.Intervals`, 55; and `Data.Nat.Choose.Sum`, 16;
  - natural numbers: `Mathlib.Data.Nat.Totient`, 44, `Nat.GCD.Basic`, 57,
    `Nat.Prime.Basic`, 55, `Nat.Choose.Basic`, 57, and `Nat.Sqrt`, 34;
  - algebra: `Mathlib.Algebra.Divisibility.Basic`, 55, `Ring.Basic`, 46,
    `GroupWithZero.Basic`, 80, `Group.Units.Basic`, 146, `Group.Even`, 42,
    and `Group.Commute.Basic`, 50.

## 0.131.0

Limits at number types, finite sets offline, and topology: the 80th to 87th
modules, 12485 theorems across 87 modules (11710 across 79), each verified
by Lean.

- **Limits and continuity at ℕ, ℤ, ℚ, ℝ and ℂ verify in Lean** (the code
  generator): where a module uses `nhds`, `Continuous` or another constant
  that takes a type's topology, the generated file imports the topology of
  each number type it mentions, and those of pairs and functions.
  `Tendsto(a, atTop, nhds(L))` at `L: ℝ` failed before, for want of a
  `TopologicalSpace ℝ`.
- **`⊆`, `∪` and `∩` on finite sets link offline**: `verify --offline` took
  a theorem written with them for another statement, as Lean's term is that
  of `≤`, `max` and `min`. Either spelling links now, at a `Set` too, where
  `≤` was refused; not where the theorem has its own order on those sets
  (`o: LE(Set(ℕ))`), which `≤` then is.
- **`s ≤ t` is not taken for `s ⊆ t` under a local order** (the type
  checker): with `o: LE(Set(α))` in scope the `≤` is `o`'s, not the
  inclusion a constant such as an imported theorem states.
- **An import writes `s ⊆ t`, `s ∪ t` and `s ∩ t` between finite sets**, as
  between sets, instead of `s ≤ t`, `max(s, t)` and `min(s, t)`. The
  semantic hashes of such imported theorems change. `max` and `min` stay,
  with their instance, where search may find another `DecidableEq`.
- **An imported constant no longer takes a prelude name** (the importer):
  Mathlib's general `Prime` is `rootPrime` beside the prelude's `Prime`
  (`Nat.Prime`), and a bare `nhds` is `rootNhds`. Under its own name it
  shadowed the prelude's in the whole module, whose theorems were then
  refused: 68 of `Topology.Neighborhoods` and 49 of `Nat.Prime.Defs`.
- **Eight modules join the round-trip suite**, 775 theorems and 9
  definitions:
  - `Mathlib.Topology.Basic`, 44 theorems, `Topology.Neighborhoods`, 80,
    `Topology.Closure`, 145, `Topology.Continuous`, 65, and
    `Topology.ClusterPt`, 78, none refused;
  - `Mathlib.Topology.ContinuousOn`, 170, with 6 refused;
  - `Mathlib.Topology.NhdsWithin`, 129, with 8 refused;
  - `Mathlib.Data.Nat.Prime.Defs`, 64; `Nat.Prime` is the prelude's.

## 0.130.0

Filters, finite sets and lists: the 75th to 79th modules, 11710 theorems
across 79 modules (10761 across 74), each verified by Lean.

- **Filters at any universe** (the prelude): `Filter`, `atTop`, `nhds` and
  `Tendsto` take a type of any universe (`α: Type(u)`), as Mathlib's do.
  They took a `Type`, so Mathlib's own theorems about filters were refused.
- **`s ∈ f` at a filter** (the checker): a filter's members are sets, so `s`
  is a `Set(α)` at `f: Filter(α)`, in a bounded binder (`∀ s ∈ f: …`) too.
- **`⊆` between lists and multisets** (the checker), Lean's `List.Subset`
  and `Multiset.Subset`; refused before.
- **`finsetFilter(p, s)`** names `Finset.filter` at a predicate that is no
  λ, which `{x ∈ s | P}` cannot write. The builder over a finite set is the
  same constant, and keeps its semantic hash.
- **`nhds{t}(x)`, `atTop{i}`, `Continuous{s, t}(f)` and
  `ContinuousAt{s, t}(f, x)`** take their instance in braces, as a declared
  constant does. An import states it where Lean's search may take another:
  a theorem about `nhds` at two topologies was imported as one about a
  single topology.
- **A definition left at an order built from another** (the checker): with
  `x: Preorder(α)` and `l: LE(α)` in scope, `h: Monotone(f)` at `α × α` is no
  longer accepted for the plain `≤`, which Lean may build from `l`. The same
  at families of orders. Lean rejected it, so nothing false was verified.
- **A calculation that chains `⊆` between multisets is refused**: Mathlib
  has no `Trans` instance for it, so it would fail in Lean.
- **Five modules join the round-trip suite**, 949 theorems and 5
  definitions:
  - `Mathlib.Order.Filter.Basic`, 335 theorems, none refused;
  - `Mathlib.Data.Finset.Basic`, 128, with 11 refused;
  - `Mathlib.Data.Finset.Insert`, 122, with 7 refused;
  - `Mathlib.Data.Finset.Card`, 152, with 3 refused;
  - `Mathlib.Data.List.Basic`, 212, with 12 refused.

## 0.129.0

Imported definitions keep their order, two importer fixes, and the 64th to
74th modules, basic algebra among them: 10761 theorems across 74 modules
(8561 across 63), each verified by Lean.

- **An imported definition's `≤` states its order** (the importer): `IsTop`
  is `∀ b: α: le{x}(b, a)`, at its own `x: LE(α)`, and `Monotone`
  `le{PreorderToLE{x}}(a, b) → …`; `<`, `≥`, `>`, `max` and `min` likewise.
  As `b ≤ a`, which drops `x`, the definition at two orders of one type
  unfolded to one term, and ProofLang's checker took a proof about one
  order for a proof about the other. Lean rejected it, so nothing false was
  verified. The definitions of modules imported again read differently and
  have new hashes.
  Mathlib constants that stay externs (`OrderIso`) unfold as before.
- **An order left to search meets the plain `≤`** (the checker): `h:
  Monotone(f)` is still accepted where `a ≤ b → f(a) ≤ f(b)` is expected,
  or `a ⊆ b → f(a) ⊆ f(b)` for a function of sets, while no second instance
  in scope may provide the `≤`.
- **`verify --offline` links a definition that states its order**: Lean's
  term is converted back both ways its author may have written it.
- **A mismatch between two types printed alike says what differs**: an
  implicit or instance argument, or, as before, the order dual.
- **An instance that is not registered is stated** (the importer): Lean's
  search does not find `IsSimpleOrder.linearOrder`, which was left to it, so
  the generated Lean of `Mathlib.Order.Atoms` failed.
- **Definitions that a module's instances assume something about stay
  Mathlib's** (the importer): `SuccOrder (WithTop α)` needs `[∀ a, Decidable
  (succ a = a)]`, which is not found about a copy of `succ`. 8 theorems of
  `Mathlib.Order.SuccPred.Basic` failed in Lean.
- **Eleven modules join the round-trip suite**, 2200 theorems and 21
  definitions:
  - `Mathlib.Order.SuccPred.Basic` (successors and predecessors), 239
    theorems;
  - `Mathlib.Order.Atoms` (atoms and coatoms), 177, with 4 refused;
  - `Mathlib.Algebra.Group.Defs`, 30;
  - `Mathlib.Algebra.Group.Basic`, 443;
  - `Mathlib.Algebra.Group.Hom.Defs` (homomorphisms of monoids and groups),
    264, with 6 refused;
  - `Mathlib.Algebra.Ring.Parity` (even and odd elements), 105, with 6
    refused;
  - `Mathlib.Algebra.Order.Monoid.Unbundled.Basic` (ordered monoids), 396;
  - `Mathlib.Algebra.Order.Group.Unbundled.Basic` (ordered groups), 277;
  - `Mathlib.Data.Nat.ModEq` (congruence of naturals), 110, with 4 refused;
  - `Mathlib.Data.Nat.Log` (logarithms of naturals), 73;
  - `Mathlib.Data.Int.ModEq` (congruence of integers), 86, with 5 refused.

## 0.128.0

A soundness fix in the generated Lean, and the 54th to 63rd modules: 8561
theorems across 63 modules (7123 across 53), each verified by Lean.

- **A hypothesis could be lost in the generated Lean** (the Lean backend): a
  false theorem could be reported verified. Where an extern's application
  leaves an implicit argument to its expected type, the generated Lean
  ascribes it, and as a hypothesis, `(StrongLT a b : Prop) → q`, Lean reads
  that as the binders `∀ StrongLT a b : Prop, q`: the hypothesis was gone,
  and `a` and `b` in `q` were propositions. It is now written
  `((StrongLT a b : Prop)) → q`. Re-verify projects whose theorems assume an
  extern relation with such an argument, one no explicit argument fixes. No
  module of the round-trip suite and no example had one.
- **The round-trip suite runs in parallel**: its modules are split over two
  test files, which `dart test` runs side by side.
- **Ten modules on orders and sets join the round-trip suite**, 1438
  theorems and 21 definitions:
  - `Mathlib.Order.Monotone.Defs` (monotone and antitone functions), 100
    theorems;
  - `Mathlib.Data.Set.Lattice.Bounded` (unions and intersections over
    bounded indices), 157;
  - `Mathlib.Order.Cover` (`a ⋖ b`), 179;
  - `Mathlib.Order.BooleanAlgebra.Set` (sets as a Boolean algebra), 237;
  - `Mathlib.Order.Interval.Set.UnorderedInterval` (`Set.uIcc`), 88;
  - `Mathlib.Data.Set.Pairwise.Basic` (relations between distinct
    elements), 90;
  - `Mathlib.Order.RelIso.Basic` (relation homomorphisms and
    isomorphisms), 195, with 8 refused;
  - `Mathlib.Order.Minimal` (minimal and maximal elements), 175;
  - `Mathlib.Order.ConditionallyCompleteLattice.Basic`, 123;
  - `Mathlib.Order.Antichain`, 94.

## 0.127.0

List constructors by their qualified names, `∈` at a multiset, and the 49th
to 53rd modules: 7123 theorems across 53 modules (6613 across 48), each
verified by Lean.

- **`List.cons(a, List.nil)` is read** (the language): the qualified names
  of the prelude's list constructors, as `import-lean` prints them, were
  read as a field `cons` of the type `List` (`PL3006`). Not where a module
  or an import declares a `List` of its own.
  `Set.ofPred_mem_list_eq_singleton_of_nodup` and its alias import.
- **`x ∈ s` at a `Multiset`** (the language), bounded binders included:
  Lean's `Multiset.instMembership` is global, as `Option`'s, `List`'s and
  `Array`'s are (`PL3010` before). `Multiset.finite_toSet` and
  `Multiset.finite_toSet_toFinset` import, 157 theorems of
  `Mathlib.Data.Set.Finite.Basic` (155 before).
- **A set image over a collection that is no set is refused** (`PL3010`):
  `{f(x) | x ∈ l}` at a list, an option or an array `l` passed the checker
  and generated `Set.image f l`, which Lean rejects. Over the set of its
  elements, `{f(x) | x ∈ {y | y ∈ l}}`, it is one.
- **`Mathlib.Order.Interval.Set.LinearOrder` joins the round-trip suite**
  (the 49th module): intervals of linear orders, 159 theorems, none
  refused.
- **`Mathlib.Data.Set.Insert` joins the round-trip suite** (the 50th
  module): insertion, singletons and pairs, 107 theorems and 1 definition,
  none refused.
- **`Mathlib.Order.Monotone.Monovary` joins the round-trip suite** (the 51st
  module): functions that vary together, 88 theorems and 4 definitions,
  none refused.
- **`Mathlib.Data.Set.Subsingleton` joins the round-trip suite** (the 52nd
  module): sets of at most one element, 80 theorems and 2 definitions, none
  refused.
- **`Mathlib.Order.Directed` joins the round-trip suite** (the 53rd module):
  directed sets and families, 74 theorems and 2 definitions, none refused.

## 0.126.0

Heyting and Boolean algebras, the 45th to 48th modules: 6613 theorems
across 48 modules (6119 across 44), each verified by Lean.

- **`\` at a local instance beside other instances imports** (the
  importer; refused before): beside a prelude class (`symmDiff_def`'s
  `[Max α] [SDiff α]`), none of which provides `\`, it is `a \ b`; beside a
  class outside the prelude, which may (`[Bot α] [SDiff α]`), it is the
  extern at its instance, `SDiffSdiff{i}(a, b)`.
  `Function.Injective.generalizedCoheytingAlgebra`, `.coheytingAlgebra`,
  `.biheytingAlgebra`, `.generalizedBooleanAlgebra` and `.booleanAlgebra`
  import, as externs.
- **A definition's `\` at a local instance states it** (the importer): in a
  definition's body or an extern's unfolding, `\` dropped the instance, so
  the definition at two of them would unfold to one term. `symmDiff`, now a
  definition of its module, is
  `max{x}(SDiffSdiff{x'}(a, b), SDiffSdiff{x'}(b, a))`.
- **`Mathlib.Order.Heyting.Basic` joins the round-trip suite** (the 45th
  module): Heyting and co-Heyting algebras, 215 theorems and 2
  definitions, none refused.
- **`Mathlib.Order.SymmDiff` joins the round-trip suite** (the 46th module):
  the symmetric difference and the Heyting bi-implication, 168 theorems and
  2 definitions, none refused.
- **`Mathlib.Order.BooleanAlgebra.Defs` and `.Basic` join the round-trip
  suite** (the 47th and 48th modules): Boolean algebras, 11 and 100
  theorems and 1 definition, none refused.

## 0.125.0

The import self-check sees the type an order compares at, and the 42nd to
44th modules: 6119 theorems across 44 modules (5942 across 41), each
verified by Lean.

- **An order read at another type fails the self-check** (`import-lean`):
  Lean's `≤`, `<`, `≥` or `>` at a synonym with an order of its own
  (`WithTop α`, which unfolds to `Option α`), written so that it reads at
  the other type, had the same semantic hash, and only Lean's check
  rejected it. The self-check now compares the types too, in statements,
  definitions and unfoldings, so such an import is refused. Two types
  differ when they, a function type's codomain or a product's components
  are headed by different constants; a reducible synonym (`Set.Elem s`, a
  `Subtype`), which Lean's instance search sees through, is no other type,
  and what is unclear is left to Lean's check, as before. A synonym whose
  order is the one of the type it unfolds to (`Additive α`) is refused
  too, though Lean would accept it. No semantic hash changes, and no
  import of the suite does.
- **`Mathlib.Order.GaloisConnection.Defs` and `.Basic` join the round-trip
  suite** (the 42nd and 43rd modules): Galois connections, 62 and 71
  theorems and 1 definition, none refused.
- **`Mathlib.Order.CompleteLattice.Lemmas` joins the round-trip suite** (the
  44th module): 44 theorems and 2 definitions, none refused.

## 0.124.0

The 40th and 41st modules: 5942 theorems across 41 modules (5338
across 39), each verified by Lean.

- **`Mathlib.Order.CompleteLattice.Basic` joins the round-trip suite** (the
  40th module): the lemmas of suprema and infima in complete lattices,
  294 theorems and 4 definitions, none refused.
- **`Mathlib.Order.WithBot` joins the round-trip suite** (the 41st module):
  orders with a bottom or a top added, 310 theorems and 12 definitions,
  none refused.
- **An order compared at a synonym of its operand's type is stated** (the
  importer): `WithTop.le_coe` compares `o : Option α` at `WithTop α`,
  which unfolds to `Option α` but has another order. It printed `o ≤ …`,
  which reads at `Option α`'s: the self-check accepted it, and Lean
  rejected it. It is now `le{(WithTopInstLE: LE(WithTop(α)))}(o, …)`, its
  operands ascribed too; a `≥` or `>` so compared, which has no such form,
  is refused.

## 0.123.0

`Order.BoundedOrder.Basic` imports whole: 5338 theorems across 39
modules (5336 before), each verified by Lean.

- **Two instances of a class at two orders compete** (the importer):
  `OrderBot.ext_bot` and `OrderTop.ext_top` import, 116 theorems of
  `Mathlib.Order.BoundedOrder.Basic`, every one written. Their `A :
  OrderTop α` and `B : OrderTop α` are at different `LE α`, which
  `OrderTop.toTop` takes as an implicit argument the printed form does
  not show; the importer told them apart by it, left both to search, and
  both `⊤`s read alike. Such an argument is no longer compared, so each
  is stated: `TopTop{(OrderTopToTop{A}: Top(α))} =
  TopTop{(OrderTopToTop{B}: Top(α))}`.
- **A stated instance gives its class's hidden arguments** (the
  importer): the `LE α` of `OrderTopToTop{A}` is left to Lean, which has
  it from `A`'s type, where it was kept as a term the reprint could not
  say.

## 0.122.0

The 38th and 39th modules: 5336 theorems across 39 modules (5177
across 37), each verified by Lean.

- **`Mathlib.Order.Bounds.Image` joins the round-trip suite** (the 38th
  module): bounds of images under monotone and antitone maps, of binary
  images, products and Π types, 101 theorems, every one.
- **`Mathlib.Order.CompleteLattice.Defs` joins the round-trip suite** (the
  39th module): `sSup`, `sInf`, `iSup`, `iInf` and complete lattices, 58
  theorems, every one, and 6 definitions.
- **An import's binders never shadow** (the importer's printer): a binder
  named as an outer one is primed, `(FunctionEval(a): ((x': α) → π(x'))
  → π(a))` under a theorem's `x`. The type ascribed to an extern is its
  own declaration's, whose binder names the importer had not kept apart
  from the theorem's; the meaning was right, but checking the import
  warned (`PL2014`), about 130 times across the suite.

## 0.121.0

The 36th and 37th modules: 5177 theorems across 37 modules (4745
across 35), each verified by Lean.

- **`Mathlib.Order.Interval.Set.Basic` joins the round-trip suite** (the
  36th module): intervals (`Set.Icc`, `Set.Ico`, `Set.Ioi`, …), their
  membership, emptiness and inclusions, 277 theorems, every one written
  (Lean's 10 more are generated `inst…` instances).
- **`Mathlib.Data.Set.Finite.Basic` joins the round-trip suite** (the 37th
  module): `Set.Finite`, `Set.Infinite`, `Set.toFinset`, 155 theorems,
  every one written but 4 (Lean's 2 `congr_simp` lemmas and 2 generated
  instances are not written). Not
  `Multiset.finite_toSet` and `Multiset.finite_toSet_toFinset`
  (membership in a multiset inside a set builder), nor
  `Set.Finite.subtypeEquivToFinset_apply_coe` and its `symm` (a coerced
  `Equiv` between subtypes).
- **`Finset.filter` prints as the set builder** (the importer's printer):
  `Finset.filter (fun x => P) s` is `{x ∈ s | P}`, which reads back as
  that very filter, `s` being finite. Before, it printed as `filter(…)`,
  a name ProofLang does not have, and the theorem was dropped
  (`Set.Finite.toFinset_setOf`, `Set.Finite.toFinset_ofPred`).

## 0.120.0

The 34th and 35th modules: 4745 theorems across 35 modules (4535
across 33), each verified by Lean.

- **`Mathlib.Order.BoundedOrder.Basic` joins the round-trip suite** (the
  34th module): `⊥` and `⊤`, `OrderBot`, `OrderTop`, `BoundedOrder`, 114
  of its 116 theorems written (Lean's 3 more are generated `inst…`
  instances). Not `OrderBot.ext_bot` and `OrderTop.ext_top` (below).
- **`Mathlib.Order.Hom.Bounded` joins the round-trip suite** (the 35th
  module): `TopHom`, `BotHom`, `BoundedOrderHom`, 96 of its 97 theorems
  written (`BoundedOrderHom.mk.sizeOf_spec`, generated, sizes proof fields
  that do not read back).
- **A constant applied past its implicit parameters is ascribed its
  function type** (the importer's printer), when its result is one of
  those parameters given a function type: `Pi.bot_apply`'s `(⊥ : ∀ i,
  α i) i`, `Bot.bot` at a function type applied to `i`, prints as
  `(BotBot: (i': ι) → α(i'))(i)`. As one call, `(BotBot(i): α(i))`,
  nothing fixed the type `⊥` is at, and it read back as another term.
  `Equiv.ofUnique_apply`'s `default` now prints the same way,
  `(InhabitedDefault: α → β)(x)`.
- **A mixin binder competes for an extern's instance** (the importer): an
  instance projected from one binder (`OrderBot.toBot A`, or through a
  chain, `OrderBot.toBot (BoundedOrder.toOrderBot C)`) beside another of
  a class it passes through whose arguments begin with the same ones
  (`B : OrderBot α`, `OrderBot α [LE α]`, an argument more) is stated,
  where `B` was not compared: `OrderBot.ext_bot`'s
  `@Bot.bot α (toBot A) = @Bot.bot α (toBot B)` read `⊥ = ⊥`, both left
  to search, which Lean's check rejected. It is now refused instead, as
  is `OrderTop.ext_top`: the stated `⊥`'s own `LE α`, between two
  `PartialOrder α`, would need stating too.

## 0.119.0

The 32nd and 33rd modules: 4535 theorems across 33 modules (4129
across 31), each verified by Lean.

- **`Mathlib.Order.Bounds.Basic` joins the round-trip suite** (the 32nd
  module): upper and lower bounds, least and greatest elements, `IsLUB`
  and `IsGLB`, 306 theorems, every one.
- **`Mathlib.Order.Max` joins the round-trip suite** (the 33rd module):
  maximal and minimal elements (`IsMax`, `IsMin`, `IsTop`, `IsBot`),
  `NoMaxOrder` and its kin, 100 theorems, every one written (Lean's 4
  more are generated instances, `instNoMaxOrderForallOfNonempty`, which
  the exporter leaves out as it does every `inst…`).
- **`\` stays `SDiff.sdiff` where ProofLang has no `\`** (the importer):
  ProofLang's `\` is a set's (a `Finset`'s too), pointwise at a function
  type, and at a type whose `SDiff` is a local instance binder or a local
  family's member. A co-Heyting algebra's `a \
  b` (`isLeast_sdiff`, by `GeneralizedCoheytingAlgebra α`) was read as
  `\` and refused by the checker, which then expects a set; it is now the
  extern `SDiffSdiff(a, b)`.

## 0.118.0

The 30th and 31st modules: 4129 theorems across 31 modules (3851
across 29), each verified by Lean.

- **`Mathlib.Data.Set.Lattice.Indexed` joins the round-trip suite** (the
  30th module): indexed unions and intersections of sets (`Set.iUnion`,
  `Set.iInter`, `⋃ i, s i`), 160 theorems, every one.
- **`Mathlib.Data.Set.Lattice.Image` joins the round-trip suite** (the
  31st module): images and preimages of indexed unions and
  intersections, 118 theorems, every one (Lean's 3 equation lemmas are
  not imported). `Mathlib.Data.Set.Lattice` itself is now a deprecated
  module that only imports its parts.

## 0.117.0

An operator's instance is checked for a competitor at every type it is
built from, not only the carrier. No count changes: 3851 theorems across
29 modules.

- **A second local instance at an inner type makes the instance stated**
  (the importer): an operator whose instance search builds at the carrier
  from a local instance at another type (`Foo.instLE (Preorder.toLE x)`
  at `Foo.Sub α P`, `P : α → Prop`) was read as plain `a ≤ b` even beside
  a second `[Preorder α]`, which search at `LE α` may take instead; the
  competing-binder check compared binders at the carrier only. Each type
  a used instance binder is at is now compared too, by a competitor that
  may provide its class, decided on the pair: the same class, a prelude
  class of its family, a class outside the prelude whose instances are
  data (beside a prelude family's class, except `Unique` and `Inhabited`:
  `OrderIso.prodUnique`'s `[Unique β]` beside its `[Preorder β]`), and
  `DecidableEq` beside `LinearOrder`. A competitor the instance uses too
  counts when of the same class or prelude family (`[x y : Preorder α]`
  both used: one search cannot build both; not `[Lattice α]` with the
  mixin `[BoundedOrder α]` over it),
  and so does an instance family, on either side, at the type its head
  gives (`∀ i, Preorder (β i)` at `β`). `≤` and `<` are then stated
  (`le{i}(a, b)`), other operators refused. No module of the suite
  changes.

## 0.116.0

The 28th and 29th modules: 3851 theorems across 29 modules (3777
across 27), each verified by Lean.

- **`Mathlib.Order.Hom.Set` joins the round-trip suite** (the 28th
  module): order isomorphisms of sets and subtypes (`Set.memOrderIso`,
  `OrderIso.setCongr`, `StrictMono.orderIso`), 38 theorems, every one.
- **`Mathlib.Order.Compare` joins the round-trip suite** (the 29th
  module): `cmp` and `Ordering.Compares`, 36 theorems, every one (Lean's
  3 `eq_1` equation lemmas are not imported).
- **`≤` at `Set(T)` meets `⊆`** (the checker): Mathlib's `Set.instLE` is
  inclusion, and the importer reads `≤` there as `⊆`, so an
  `OrderIso(Set(α), β)`, which unfolds to a `RelIso` of `≤` at `Set(α)`,
  meets a statement's `RelIso` of `⊆` (`Set.memOrderIso_apply`,
  `Set.sumEquiv_apply`). Only `≤` with its type recorded, against `⊆`.
- **An order relation at an instance search rebuilds from the sole local
  instance is the relation** (the importer): `≤` at `Set.Elem s` by
  `Subtype.instLE` of the declaration's only `Preorder α` is `a ≤ b`,
  which search builds again, where 0.105.0 allowed an instance to mention
  only what the carrier does, and it was stated as `le{SubtypeInstLE}`,
  which no longer met `OrderIso`'s unfolding
  (`Set.orderIsoOfEq_apply`, `StrictMono.orderIso_apply`), and `≤` at
  `Fin(n + 1)` by `instLEFin` prints as `i ≤ j`. Only for `≤`, `<`, `≥`,
  `>` at an instance otherwise taken as built from the arguments; beside
  a second instance at that type (an instance binder of any class) the
  instance is still stated.

## 0.115.0

Order relations keep their type: 3777 theorems across 27 modules
(unchanged), each verified by Lean.

- **An order relation keeps the type it compares at** (the IR):
  `IrBinary.at`, Lean's `α` in `@LE.le α _ a b`, for `<`, `≤`, `>` and
  `≥`, recorded by the elaborator and the importer and kept through
  substitution: `h(a, b)`, with `h: (x: α) → (y: α) → x ≤ y`, compares at
  `α` whatever `a`'s type. A binder's relation (`∀ x > y`) and a
  calculation's record it too. It is an optional `at` member in JSON, and is
  left out of equality and of the semantic hash, so no hash changes.
- **Two order relations meet only at types of one order** (the
  checker): their `at`s must agree `OrderDual` for `OrderDual`, where
  unification would unfold `OrderDual(α)` to `α`, also where the two are
  otherwise equal as written (`ha: a ≤ c` at the order dual given for `x
  ≤ c` at `α`); a calculation's relation against its goal's too. The
  comparison of `OrderDual`s reads compound types where their order is
  built from a part's: a Π's codomain (`α → OrderDual(α)` against `α →
  α`, whose pointwise orders differ) and a product's components, for
  `max` and `min` too, where 0.103.0 read only the outermost. A mismatch
  printed alike on both sides says so.
- **A call's result whose relation would be read at another type is
  refused** (the checker), replacing 0.106.0's check of each argument: a
  relation whose recorded type differs from the one Lean would read it at
  written out, its leading operand's type, through arithmetic (`x + c ≤
  y`, which 0.106.0 did not read). Named implicit arguments are read too
  (`Hle{x := a, y := b}`). Read once the declaration's types are solved,
  so a type a later constraint fixes is read as fixed. As conservative as
  before where the result is never written out.

## 0.114.0

Kernel projections as applications: 3777 theorems across 27 modules
(3776), each verified by Lean.

- **A kernel projection is exported as its function's application** (the
  exporter): `h.1` as `Exists.fst h`, `s.1` as `Sigma.fst s`, with the
  implicit arguments Lean's `mkAppM` and `mkProjection` solve. Lean
  elaborates `h.1` inside a λ to a kernel projection, which the importer
  refused, and could not rewrite itself: `h`'s type there (`x ∈ {a | ∃ h
  : p a, …}`) is an `∃` only once the membership unfolds.
- **A bounded `∀` meets a Π** (the checker): `∀ a ∈ S: P` is Lean's `(a:
  α) → a ∈ S → P`, the type of a λ proving it, as an implication already
  met a Π.
- `Mathlib.Data.Set.Basic`: 300 theorems (299), every one
  (`Equiv.setSubtypeComm_apply`, whose subtype's proof is `fun _ h ↦
  h.1`).
- Measured: no module of the suite refuses a theorem for an `imax` level;
  nothing done for it. `Equiv.sigmaSigmaSubtype_apply`'s projections now
  convert, but its `cast` still refuses it.

## 0.113.0

Embeddings, a 27th module: 3776 theorems across 27 modules (3709), each
verified by Lean.

- `Mathlib.Logic.Embedding.Basic`: 67 theorems, every one (Lean's 71
  less 2 generated `congr_simp` lemmas and 2 instances that are
  theorems), and 12 definitions; its other definitions (`Equiv.toEmbedding`,
  `Function.Embedding.trans`, …) are externs. Injective functions bundled
  (`α ↪ β`), their maps on products, sums, sigma and Π types, options and
  subtypes, and equivalences seen as embeddings. No change to the
  importer or the checker.
- Measured and left out: the planned `Fin 2` work (`Fin.elim0`, `Fin.cons`
  at a numeral) recovered no theorem and lost 2; `doc/roadmap.md` (Done in
  0.113.0) records what was measured.

## 0.112.0

A definition the module's instances are keyed on is the Lean constant:
3709 theorems across 26 modules (3695), each verified by Lean.

- **A definition the module's own instances are keyed on is imported as
  the Lean constant** (the importer): an extern with its unfolding, as a
  reducible definition already was, not a ProofLang definition. That
  definition's reprint generated a `def` of its own
  (`Imported.IsComplemented`), another constant, at whose types Lean's
  search found none of the module's instances (`Complementeds.instBoundedOrder`,
  keyed at `{a // IsComplemented a}`), though the checker, reading the
  copy as its original, accepted the statements. A definition counts
  when one of the module's instances (a global constant of the module
  whose type concludes in a class) mentions it in that conclusion, as
  Lean's search keys it, followed through reducible definitions
  (`Complementeds α := {a // IsComplemented a}`), and so does each of the
  module's definitions a counted one's value mentions, so its unfolding
  mentions externs only. `Complementeds` then unfolds to its subtype,
  whose predicate is an extern, so a coercion out of it (`↑(a ⊓ b)`)
  reads back.
- **0.111.0's check of an instance at a copy's type is removed** (the
  importer): with the definitions it guarded now the Lean constants, it
  could fire only where Lean's search finds the instance, refusing what
  Lean accepts.
- 5 more definitions import, which mention a definition now the Lean
  constant and checked once it was no copy: `Mathlib.Logic.Equiv.Defs`'
  `Equiv.sigmaCongrRight` (31 definitions) and `Mathlib.Order.Hom.Basic`'s
  `OrderHom.comp`, `OrderEmbedding.id`, `OrderIso`'s `id`,
  `orderEmbeddingCongr` and `orderIsoCongr` (21). None imported in 0.110.0
  either.
- `Mathlib.Order.Disjoint`: 154 theorems (140), every one: the
  `Complementeds` subtype's 12 coercion lemmas and `mk_bot`, `mk_top`.
  2 definitions (3): `IsComplemented` is that extern. Likewise
  `Relation.SymmGen` (`Mathlib.Logic.Relation`: 5 definitions) and
  `Order.Preimage` (`Mathlib.Order.Basic`: 2), their theorems unchanged.
- Planned as "coercions beyond numbers". Measured: the coercion read back
  once its type unfolded. A first attempt, letting an extern's unfolding
  mention the module's own definitions, recovered the 12 in the checker
  but failed 4 in Lean (the copy again) and lost 6 of `Equiv.Defs`'s
  definitions; it was replaced by this fix of the cause.
- Tests.

## 0.111.0

Disjointness and complements, a 26th module: 3695 theorems across 26
modules (3555), each verified by Lean.

- **The module's own instance, at a type that mentions a definition the
  import redefines, is not left to search** (the importer): `⊥` at `{a
  // IsComplemented a}`, where the module's own `IsComplemented` is
  imported as a ProofLang definition. The generated Lean writes that
  copy, `Imported.IsComplemented`, and Lean keys the module's instance
  (`Complementeds.instBoundedOrder`) at the original's subtype, so its
  search at the copy's found none: the statement failed in Lean though
  the checker, which reads the copy as its original and runs no search,
  accepted it. Lean confirms both halves: search at the copy fails, and
  the same instance stated there elaborates (the copy is definitionally
  its original). Such an instance (an operator's, an extern's instance
  argument of any class, or one a prelude entry drops) is now stated
  where it can be and refused where it cannot. A local instance, or
  another module's, is found at the copy too, and stays left to search.
  (First diagnosed as a synonym's instance search would miss; Lean
  refuted that, finding `Bot (Complementeds α)` at the unfolded subtype.)
- `Mathlib.Order.Disjoint`, the 26th module: 140 theorems and 3
  definitions. Left (14), all the `Complementeds` subtype's: 12 whose
  coercion out of the subtype does not read back (`coe_inf`,
  `mk_sup_mk`, …), and `mk_bot`, `mk_top` (above).
- Tests.

## 0.110.0

`Nat.succ` against `Nat.succ`: 3555 theorems across 25 modules (3554),
each verified by Lean.

- **`Nat.succ(?n)` against a `Nat.succ` meets it part by part** (the
  checker), as Lean's unifier does: against `Nat.succ(Nat.succ(0))`, `?n
  := Nat.succ(0)`. 0.107.0's rule read the other side's value and solved
  `?n` as the numeral `1`, which means the same but hashes otherwise: a
  vector's length under an ascription (`Set.pi univ ![s, t]` at `Fin
  (Nat.succ (Nat.succ 0))`). Against a numeral written as such (`3`), it
  still solves `?n` as the numeral less one.
- `Mathlib.Logic.Equiv.Fin.Basic`: 67 theorems (66),
  `Fin.preimage_apply_01_prod'`.
- Planned as "`=` elaborated like Lean's `binop%`": measured, the
  mismatch was this rule's, not the elaboration order; trying `=`'s right
  side alone first recovered nothing more, and was left out.
- Tests.

## 0.109.0

Instance binders in Π types. 3554 theorems across 25 modules, each
verified by Lean (unchanged).

- **`[i: C] → β`, a Π type over an instance** (the language): Lean's `[i :
  C] → β`, whose instance a use leaves to search, as a declaration's
  instance parameter. A hypothesis polymorphic over an order, `h: {β:
  Type} → [i: LE(β)] → (x: β) → x ≤ x`, applies as `h(a)`. `C` must be a
  class (`PL3001` otherwise); a class-typed `(i: C) → β` stays explicit,
  as in Lean. The Lean generated writes it with brackets. `[` started no
  expression before (after one, `a[i]` indexes), so nothing else reads
  differently.
- **An imported instance Π of data reads and prints in that form** (the
  importer): Lean's `[inst : C] → β` keeps its binder information, its
  class an `extern class` as a `∀`'s is. Before, it read as explicit and
  printed as `(inst: C) → β`, which Lean's term is not. A use of a local
  of such a type is written in `@` form in the Lean generated (`@h _ a`),
  as one with an implicit binder already was: Lean fills `[i]` itself,
  and would read the instance's `_` as the next argument.
- The roadmap's "a Π type with implicit binders has no ProofLang form"
  is dropped: implicit Π types have read back since 0.79.0
  (`Set.decidableSetOf`).
- Tests.

## 0.108.0

Numeric coercions in imports: 3554 theorems across 25 modules (3552),
each verified by Lean.

- **A numeric coercion is printed as an ascription** (the importer):
  Lean's `↑n` (`Nat.cast`, `Int.cast`), the IR's coercion, as `(n: ℤ)`,
  which the elaborator coerces up the number tower to the same term.
  Before, it had no ProofLang spelling, and a declaration holding one was
  refused. Any operand but a variable keeps its own type, `((n - 1: ℕ):
  ℤ)`, `((3: ℕ): ℝ)`: `(n - 1: ℤ)` would read back as `↑n - ↑1`, another
  value at ℕ's truncated subtraction, and `(3: ℝ)` as the numeral at ℝ.
  A coercion to a type off the number tower, or of an operand whose type
  the printer does not find, is refused as before.
- An extern's unfolding is converted under the extern's own parameter
  names (the importer), as a recursive extern's already was: a λ inside
  is named apart from them, where it took one's name (`λ a ∈ ℤ` beside a
  parameter `a`, a shadowing warning).
- `Mathlib.Logic.Equiv.Fin.Basic`: 66 theorems (64),
  `Int.divModEquiv_apply` and `_symm_apply`.
- Tests.

## 0.107.0

Numerals under `Nat.succ` and `Fin.succ`: 3552 theorems across 25
modules (3551), each verified by Lean.

- **`Nat.succ` of a numeral is its value** (the checker), as Lean's
  unifier evaluates it: `Fin(Nat.succ(Nat.succ(0)))`, a two-element
  vector's type (`Matrix.vecCons`), is `Fin(2)`, and `Nat.succ(t)`
  against a numeral is `t` against the numeral less one. `Nat.succ` is
  told by Lean name, as an import declares it.
- **Two numerals of one value are equal where their types unify** (the
  checker), each a constant applied (`0` at `Fin(2)` and at `Fin(1 +
  1)`; a numeral at a type still unknown is not fixed this way). Before,
  only with their types as written. And `Fin.succ` of a numeral `v` at
  `Fin(n)`, `v < n`, is the numeral `v + 1` at `Fin.succ`'s own type, as
  Lean evaluates it.
- **A call whose result type is indexed by `Nat.succ` of an unsolved
  length meets the expected type before its arguments** (the checker), as
  Lean's elaborator does: `![x.1, x.2]` (`Fin(?n.succ) → α`) against `Fin
  2 → α` solves the length as the numeral `1`, as Lean's term has it, not
  `Nat.succ(0)` from the inner vector's type. Only at the result's own
  index (or its domain's), not a `Nat.succ` deeper inside.
- `Mathlib.Logic.Equiv.Fin.Basic`: 64 theorems (63),
  `finTwoArrowEquiv_symm_apply`.
- Tests.

## 0.106.0

Order relations at the order dual: an argument the checker read at the
reversed order is refused, as Lean refuses it. 3551 theorems across 25
modules, each verified by Lean (unchanged).

- **An argument at the order dual of its parameter's type is refused
  where the function compares the parameter by `≤`, `<`, `≥` or `>`**
  (the checker): `h(a, b)`, `h: (x: α) → (y: α) → x ≤ y` given `a, b:
  OrderDual(α)`, is Lean's `@LE.le α _ a b`, which the order dual
  reverses, but the IR's relations keep no type, so the checker read it
  as `a ≤ b` at the order dual and accepted it where Lean does not
  (PL3001, with a hint to convert by `toDual` or `ofDual`). Not where
  the call's expected type compares the argument at the parameter's
  type, as Lean reads a relation at its leading operand's (`Hle(b, a)`
  against `b ≤ a`, `b: α`); without an expected type, or for a named
  implicit (`f{x := a}`), it is refused, conservatively. Unification
  still unfolds `OrderDual(α)` to `α`; only such an argument is refused.
  Not yet read: an order dual inside a compound type (`α →
  OrderDual(α)`), and a relation whose operand only contains the
  parameter (`x + 1 ≤ y`). `max` and `min` keep their type argument,
  refused since 0.103.0.
- Tests.

## 0.105.0

Equivalences of `Fin`, a 25th module: 3551 theorems across 25 modules
(3488), each verified by Lean.

- **A numeral whose instance its type determines is read** (the
  importer): `(0 : Fin (n + 1))` at `Fin.instOfNat (n + 1) …`, whose
  `n` the type mentions, so search at `Fin (n + 1)` builds it again;
  refused before as an instance built from the arguments. Only an
  instance (a constant Lean unfolds at instance transparency, as every
  instance is); one that mentions what the type does not, or beside an
  instance family it does not use, is still refused, and so is one
  beside a competing local instance, which now includes a local
  `OfNat` at the numeral's type (`(z : OfNat α 0)`, not counted before).
- A binder an operator's instance uses only inside a `let` counts as
  used (the importer), not as a competing instance.
- **An imported extern given a family implicit as a λ is written in `@`
  form** (the Lean backend), every argument by position, explicit ones
  too: `@Fin.insertNth n (fun _ => Option (Fin n)) i none some a`, whose
  family Lean does not recover from the expected type.
- `Mathlib.Logic.Equiv.Fin.Basic`, the 25th module: 63 theorems and 4
  definitions. Left (8): `Int.divModEquiv`'s 2 (an integer coercion
  with no ProofLang spelling) and 6 of `Fin 2`'s (`prodEquivPiFinTwo`
  and its lemmas, `Fin.preimage_apply_01_prod` and its primed form,
  `finTwoArrowEquiv_symm_apply`).
- Tests.

## 0.104.0

Implicits left to Lean and named: 3488 theorems across 24 modules
(3484), each verified by Lean.

- **A class-typed implicit that nothing explicit fixes is left to Lean**
  (the importer), as an instance argument is: a class's field takes
  the class's instance parameters as implicits (`InfHomClass.map_inf`'s
  `{Min α}`), and the reprint's elaborator, which nothing gives them,
  leaves them to Lean, where Lean's term has the instance search finds
  (`SemilatticeInf.toMin α _`). Not where the reprint fixes it (the
  result type, an explicit parameter's type or a fixed implicit's
  mentions it: `Quotient.congr`'s `{ra: Setoid(α)}`), where Lean could
  not recover it (its own type mentions it in no later instance
  parameter nor the result), or where search may miss it. Classes are
  read from the export, so a term imports alike wherever it appears. The
  generated Lean ascribes such a call its type, from which Lean solves
  the implicit.
- **A call's implicits are named where no type can be ascribed** (the
  importer), with explicit arguments too: `PiEvalLatticeHom{α := α}(i)`,
  whose type holds an instance left to Lean and whose `α` its argument
  `i` does not fix. Only implicits before the first explicit parameter,
  as braces name them.
- **A named implicit is β-reduced where its parameter is applied** (the
  checker), as an explicit argument is: `π := λ x ↦ β` in a later
  `π(j)` reads `β`, as Lean's term has it (`OrderHom.apply`'s
  `Pi.evalOrderHom`). An eliminator's named motive is reduced too, so a
  term elaborated against it may hash otherwise than in 0.103.0 (no
  pinned hash changes).
- `Mathlib.Order.Hom.Lattice`: 122 theorems (118),
  `LatticeHom.coe_comp_inf_hom`, `_sup_hom`, `Pi.evalLatticeHom_apply`
  and `coe_evalLatticeHom`. `Mathlib.Logic.Equiv.Basic`: 17 definitions
  (16), `sigmaAssocProd`.
- Tests.

## 0.103.0

The order dual, coercions and proofs: 3484 theorems across 24 modules
(3476), each verified by Lean.

- **`max` at the order dual is `min`** (the checker): Mathlib's
  `OrderDual.instMax` is `⟨min⟩` at `α` (and `instMin` `⟨max⟩`), so
  `max(a, b)` at `OrderDual(α)` meets `min(a, b)` at `α`, and the
  reverse. Not while a local instance at `OrderDual(α)` may provide the
  function, and only against the dual function at a known type that is
  no order dual itself (the checker unfolds `OrderDual(α)` to `α` where
  it compares types).
- **`max` at `OrderDual(α)` no longer meets `max` at `α`** (the checker; a
  fix): structural unification unfolded the type argument and accepted
  them, though Mathlib's instance makes the first `min` at `α`. `max`
  and `min` at types written under a different parity of `OrderDual`s
  do not meet.
- **A bundled map's coercion meets its `toFun`** (the checker): `⇑f x`
  at an instance left to search meets `SupHom.toFun f x` where `f:
  SupHom(α, β)`, as Mathlib's bundled maps coerce by their `toFun`, the
  coercion's domain and family the field's. Not at a stated instance,
  nor another structure's `toFun`.
- **Two proofs of one proposition are equal** (the checker): Lean's proof
  irrelevance, for two theorems applied whose statements are
  propositions by their form (a relation, a connective, a quantifier)
  and unify (`InfHom.dual`'s `_proof_3 f` against `f.map_sup'`).
- **A function at another synonym than its parameter's is ascribed
  with the parameter** (the importer): `⇑f : OrderDual(α) →
  OrderDual(β)` passed as `InfHom.mk`'s `toFun : α → β`, or `α → β` as
  `SupHom.mk`'s at `αᵒᵈ`; and an argument whose declared type is a
  synonym, at an implicit that is a variable (`a: OrderDual(α)` passed
  to the coercion of an `InfHom(α, β)`). Read bare, the elaborator would
  solve the implicits from the argument's type.
- **The generated Lean states such an argument at its parameter's type**
  (the Lean backend): `InfHom.mk (show α → β from (DFunLike.coe f :
  OrderDual α → OrderDual β)) …`, where an argument (a coercion, a
  local, a constant applied) is passed at a parameter that mentions an
  implicit, and its type as Lean reads it differs from the parameter's
  where a synonym is involved. Lean, given no implicit, would solve it
  from the argument's type (and look for `Min αᵒᵈ`); `(e : T)` would
  not do, as Lean elaborates it to `e`.
- `Mathlib.Order.Hom.Lattice`: 118 theorems (115), the
  `dual_symm_apply_toFun` lemmas. `Mathlib.Logic.Equiv.Set`: 91 (89),
  `sigmaPreimageEquiv_symm_apply_fst` and `_snd_coe`.
  `Mathlib.Data.Set.Image`: 312 (309), every theorem of the module:
  `Subtype.coe_image_of_subset`, `preimage_val_subset_preimage_val_iff`
  and `range_quotient_mk'`.
- Tests.

## 0.102.0

Lattice homomorphisms, a 24th module: 3476 theorems across 24 modules
(3361), each verified by Lean.

- **`min` and `max` meet their forms at a stated instance** (the
  checker), as 0.101.0's operators do: the prelude's `min(a, b)` leaves
  its instance to Lean's search, so it meets `min{i}(a, b)` (Lean's
  `Min.min`) where `i` is one search finds from the context
  (`LatticeToMin{l}`), at the operands' type; `max` likewise. Not at a
  constant instance (`OrderDual`'s).
- **An operator's form meets it only while no other local instance may
  provide it** (the checker; a fix to 0.101.0's rule): with `l:
  Lattice(α)` and a later `o: LinearOrder(α)` (or a second
  `Lattice(α)`), Lean's `min(a, b)` takes `o`'s instance, not `l`'s, so
  `min{LatticeToMin{l}}(a, b)` no longer meets it; `≤` and `<` likewise
  (`q: PartialOrder(α)` beside `p: Preorder(α)`). An instance at another
  type, of a class that does not provide the operator (`LT(α)` for `≤`),
  or of an operator-free class (`SizeOf`, `Inhabited`, `Unique`) does
  not count. The instance must be projected from a declaration's or
  quantifier's local, not one bound inside the terms compared.
- `Mathlib.Order.Hom.Lattice`, the 24th module: 115 theorems (its
  definitions build structures, so they import as externs). The
  `mk.sizeOf_spec` lemmas of `InfHom`, `SupHom` and `LatticeHom` need the
  rule above. Left (9): the `dual_symm_apply_toFun` lemmas (3:
  `OrderDual`'s instance swaps `min` and `max`, which the checker does not
  unfold), `LatticeHom.coe_comp_inf_hom`, `_sup_hom` and their primed
  forms (4), and `Pi.evalLatticeHom`'s 2.
- Tests.

## 0.101.0

Operators through their instances: 3361 theorems across 23 modules
(3358), each verified by Lean.

- **An operator meets its form at a stated instance** (the checker):
  `a ≤ b` leaves its instance to Lean's search, which the checker does
  not run, so it meets `le{i}(a, b)` where `i` is one search finds from
  the context: a local instance or a class's parent projection of one
  (`PreorderToLE{p}`), at the operands' type. Not a constant instance
  (`OrderDual`'s reverses the order). `<` and `lt{i}` likewise, and `b ≥
  a`, `b > a` with the operands swapped. Only against the operator
  itself: two forms at different instances still do not meet.
  `OrderIso`'s unfolding (`RelIso(λ x y ↦ x ≤ y, …)`) now meets
  `OrderIso.ofUnique`'s `le{PreorderToLE{p}}`. Known limit: with two
  local instances of one class, Lean takes the most recent, and the
  checker accepts either.
- **A synonym-typed argument at a parameter mentioning implicits is
  ascribed with that parameter's type** (`import-lean`): `RelIso.symm`'s
  `(f : RelIso r s)` given `OrderIso.ofUnique α β`, of type `OrderIso`,
  is printed `(OrderIsoOfUnique(…): RelIso(le{…}, le{…}))`. Read bare,
  the checker solved `r` and `s` from the synonym's unfolding (the
  operator), where Lean's term states them at an instance; 0.98.0's rule
  covered only a parameter whose type is the implicit itself.
- **Review fixes** (before release): the operator first met its form at
  any instance and type, a reversed order included; the parameter's type
  was computed for every argument, and missed the prelude's constants
  and a family reduced between parameters.
- `Mathlib.Order.Hom.Basic`: 262 theorems (259), `OrderIso.ofUnique`'s
  `_apply`, `_symm_apply` and `_toEquiv`. Left (1):
  `ofSurjective_symm_apply`.
- Tests.

## 0.100.0

Equivalences written out, and the reductions Lean's `whnf` makes on
them: 3358 theorems across 23 modules (3353), each verified by Lean.

- **A projection of a projection of a constructor reduces** (the checker
  and the semantic hash): `⟨a, ⟨b, c⟩⟩.2.1` is `b`, as Lean's `whnfCore`
  reduces the inner projection first. Before, a projection reduced only
  at a constructor written as its structure value
  (`Equiv.sigmaSigmaSubtypeEq_symm_apply`'s `rfl`, typed at the redex
  where `… = b` is expected).
- **An equivalence written out unfolds** (`import-lean`): a mentioned
  definition whose value is `Equiv.mk` applied (`Equiv.sigmaEquivProd`,
  `Equiv.symm`, `Equiv.sumCongr`: 11 in `Equiv.Basic`'s import; not
  `Equiv.trans`, whose proofs do not read back, stated with `⇑e` where
  its type has `e.toFun`) is exported with its value (up to 20000
  characters of JSON, past the 3000 of other definitions) and the
  constants it mentions, and its extern unfolds to it. The proofs are
  the auxiliary theorems Lean abstracts (`Equiv.sigmaEquivProd._proof_1`),
  imported as opaque externs with `Equiv.mk` and what their types
  mention; Lean checks the unfolding with `rfl`, as any other. An
  unfolding whose proofs do not read back stays opaque, and the externs
  only it needed are dropped unreported.
- **The coercion of an equivalence written out is its function applied**
  (the checker): `⇑(Equiv.sigmaEquivProd α β) a` meets `(a.1, a.2)`, and
  under an odd number of `Equiv.symm`s the inverse function, as Lean's
  coercion unfolds through `Equiv`'s instance to `toFun`. A projection's
  structure value is read with it reduced (`(⇑e a).1`).
- **The prelude's `p.1` and `p.2` reduce at a pair** (the checker): a
  pair literal or Lean's `Prod.mk`. And two pair literals meet
  component by component; before, only when equal as written.
- **A map whose declared type is not Lean's `F` is ascribed with it**
  (`import-lean`): a `@[simps]` lemma states a coercion's `F` reduced,
  where the map's type at its arguments mentions the redex
  (`Equiv.sigmaCongrLeft'`'s `γ (⇑e.symm.symm a).1 …`).
- **Review fixes** (before release): reading a projection's structure
  value could spend the unifier's unfolding budget while only asking
  whether a term unfolds, then find no reduct when unfolding it (a crash)
  or take the budget below zero; a coercion that unfolded to no
  `Equiv.mk` kept what it spent; an asked-for definition imported as an
  extern could be dropped unreported; the exporter measured a value more
  than once. A change to how ascriptions are typed was dropped: it was
  already so.
- `Mathlib.Logic.Equiv.Basic`: 131 theorems (127), the three projection
  lemmas of `sigmaSigmaSubtype`/`piCongrSigmaFiber` and
  `sigmaAssocProd_apply_fst`. `Mathlib.Order.Hom.Basic`: 259
  (`OrderHom.mk.sizeOf_spec`). Left in `Equiv.Basic` (6): a β-redex
  Lean's term keeps (`sigmaAssocProd_apply_snd_fst`), unfoldings through
  `Equiv.trans` and a `match` (`sigmaAssocProd`'s other 2,
  `sigmaSubtype_symm_apply_coe_snd`), two proofs of one proposition no
  irrelevance equates (`ofFiberEquiv_apply`), and
  `sigmaSigmaSubtype_apply`.
- Tests.

## 0.99.0

Postponed constraints and forgetful maps, as Lean reads them: 3353
theorems across 23 modules (3350), each verified by Lean.

- **A comparison's right side is elaborated at its left side's type**
  (the checker), when both are single terms (no arithmetic) and that
  type is known and no number type. Lean elaborates both sides alone too
  (`binrel%`), but postpones a constraint that is no pattern until the
  other side fixes it: `Subtype.mk ↑b h`'s `?p(↑b) =?= (↑b = a ∨ ↑b ∈ s)`
  waits for the left side's `Set.Elem (insert a s)`, which makes `?p`
  `λ x ↦ x ∈ insert a s`. ProofLang's unifier solved it at once as the
  constant `λ _ ↦ ↑b = a ∨ ↑b ∈ s`, and the sides did not meet.
  Number types keep their cast, and so does a left side whose type has a
  declared coercion (`p ≥ n`, `coercion taxicab`).
- **A coercion of a forgetful map's image meets the coercion of its
  argument** (the checker's unifier): `⇑(f.toRelEmbedding)` meets `⇑f`,
  as Mathlib's `RelIso.coe_toRelEmbedding`, `RelEmbedding.coe_toEmbedding`,
  `RelIso.coe_toEquiv`, `RelEmbedding.coe_toRelHom`,
  `Equiv.coe_toEmbedding` and `OrderIso.coe_toOrderEmbedding` are `rfl`.
  Only at instances left to search, a forgetful map fully applied, and
  two known maps: never one map for an unknown of another structure.
- **Review fixes** (before release): a comparison whose left side has a
  declared coercion into a number type had stopped checking (`p ≥ n`); a
  forgetful map's argument could fill an unknown map of another structure
  (`?e: Equiv` given a `RelIso`); a forgetful map partly applied could
  have an implicit taken for its map.
- `Mathlib.Logic.Equiv.Set`: 89 theorems (`insert_symm_apply_inl`,
  `_inr`). `Mathlib.Order.Hom.Basic`: 258
  (`equivEmbeddingSurjective_apply`).
- Tests.

## 0.98.0

Order homomorphisms and isomorphisms, a 23rd module: 3350 theorems
across 23 modules (3093), each verified by Lean.

- **A coercion of any bundled map takes its family from the map's
  instance** (the checker): 0.97.0's `Equiv` rule now covers `OrderHom`,
  `RelHom`, `RelEmbedding`, `RelIso`, Mathlib's `OrderEmbedding` and
  `OrderIso`, and `Function.Embedding`, each `FunLike` at its first two
  parameters. It is given at every argument once `F` is known and after
  the last (`⇑(OrderHom.apply x)`, a coercion to its map alone), and a
  family the source states solves `F`'s own arguments in turn
  (`OrderHom.apply_coe`'s `F := OrderHom(OrderHom(α, ?β), ?β)`).
- **A map whose declared type is a synonym is ascribed at the type
  Lean's coercion has** (`import-lean`): `(OrderIso.prodComm: RelIso(α ×
  β, β × α, ≤, ≤))`, Mathlib's `OrderIso` unfolded, for a constant or a
  local (`f: OrderEmbedding(α, β)`), the reverse of 0.81.0's ascription
  at a synonym.
- **The Lean backend:**
  - A project definition or an imported extern (one stating its `from`
    module, its binders copied from Lean's) at implicit and instance
    arguments only is written in `@` form whatever its implicits
    (`@Imported.id α _`, `@OrderIso.prodComm α β _ _`): the expected type
    may be the same unknown (`OrderHom.dual id = id`). Before, a
    first-order implicit was left to Lean unless the call was applied
    further or an implicit was a family, which still holds for a
    hand-written extern (its ProofLang binders need not be Lean's; it
    keeps its ascription) and a class field (its carrier its instance's).
  - A Lean constant whose name a declaration of the project would
    capture is `_root_`-qualified, as it was beside a local: one of the
    module's (inside its namespace, Mathlib's `id` was the imported
    `OrderHom.id`), or of an enclosing namespace's module, compared
    unescaped (`«opaque»`).
- **Review fixes** (before release): the `@` form stays as before for
  hand-written externs and class fields (an over-applied class field had
  lost it); a
  coercion's map is read by position only at Lean's parameter count
  (`RelHom(r, s)`, written without its `α`, `β`, took `r` for a domain);
  names are compared unescaped, enclosing namespaces included; a doc
  comment back on its method.
- **`Mathlib.Order.Hom.Basic`** joins the round-trip suite: 257 theorems
  and 17 definitions (216 and 16 before these). Left (6).
- Tests.

## 0.97.0

Equivalences and their constructions, a 22nd module: 3093 theorems across
22 modules (2965), each verified by Lean.

- **An over-applied family is a dependent function's** (the checker):
  a function whose type is a family not known yet (a coercion's `?β f`),
  applied further, is `(x: ?A(f)) → ?C(f, x)`, so the result's type
  solves it as a pattern over local arguments: `⇑(piComm φ) f y x :
  φ(x, y)` gives `λ f ↦ (b: β) → (a: α) → φ(a, b)`, where `?A → ?B` gave
  `β → α → φ(x, y)`, the arguments' own variables in the family. An
  argument that is no local drops the dependency (`?C(f, 3)` is no
  pattern). A bare `?α` (`default`'s) is `?A → ?B` as before.
- **A coercion of an equivalence takes its family from `Equiv`'s
  instance** (`λ _ ↦ B`, `α := A`) once its `F` is known, as Lean's search
  fills `DFunLike`'s output parameters; ProofLang's checker searches no
  instance (`piCongr_apply_apply`'s `⇑(piCongr h₁ h₂) f (h₁ a)`).
- **Instantiation β-reduces as Lean's**: an assigned metavariable applied
  (Lean's `instantiateMVars`), and a call's argument where a later
  parameter's type applies it (`instantiateForall`: `P := λ x ↦ π(e x)`
  in `P(a)` is `π(e a)`, not a redex in the hash).
- **`e.symm.symm` meets `e`** (Lean's `Equiv.symm_symm` is `rfl`), beside
  0.94.0's `Equiv.refl` rule: `Equiv.piCongrLeft`'s body.
- **A theorem whose level no sort determines tries its original's cite
  at `0` there first** (`import-lean`): `first | exact
  @_root_.Equiv.ulift_symm_down.{0, _} α x | exact
  @_root_.Equiv.ulift_symm_down α x`. The bare cite alone left Lean a
  universe metavariable where the statement reduces the level away; where
  the generated statement keeps it (`Equiv.ulift_apply`), `0` fails at
  once and the bare cite unifies it, as before. Lean's kernel checks
  whichever succeeds. An extern theorem's such level is still refused.
- **`Mathlib.Logic.Equiv.Basic`** joins the round-trip suite: 127
  theorems and 16 definitions (116 and 15 before these). Left (10):
  a concrete equivalence's definition to unfold (6) and 4 mismatches.
- `Mathlib.Logic.Equiv.Set`: 87 theorems and 10 definitions (86 and 9).
- The 0.97.0 plan's universe-level work came first in it; measured over
  the suite and two candidates, no declaration was refused for a level,
  so this version took Equiv.Basic, whose one level case it then met.
- **Review fixes** (before release): the dependent form is over the
  type's arguments only when they are a pattern's (`Pick(g(x), y)` failed
  to check); a level an implicit argument the cite names fixes is not
  stated (`foo.{u} {a : PUnit.{u}}` would have been cited at `0`); and
  the cite at `0` falls back to the bare one (the full round trip found
  `Equiv.ulift_apply`, `ulift_symm_apply` and `equivPUnit_apply` failing
  Lean at `0`).
- Tests.

## 0.96.0

Products of sets, a 21st module: 2965 theorems across 21 modules (2757),
each verified by Lean.

- **An instance at a type family applied to bound variables is the one
  search finds** (`import-lean`): `x i ∈ t i` at `Set.instMembership (β
  i)` drops the instance as at any other carrier, where it was refused as
  built from the arguments (the index `i` a value). A computed index
  (`β (⇑e a)`, `Equiv.sigmaCongrLeft_apply`'s coercion) still counts:
  dropping it would leave `β` to higher-order unification.
- **`Mathlib.Data.Set.Prod`** joins the round-trip suite: 206 theorems
  and 2 definitions (`Set.univ_pi_update` and the other `pi` lemmas
  through the rule above). Left (2): `toPullbackDiag`'s lemmas.
- `Mathlib.Logic.Equiv.Set`: 86 theorems (84).
- **Review fixes** (before release): the rule does not apply while an
  instance family the term does not use is in scope (`[inst : ∀ j, LE (β
  j)]`, which search may take and the competing-binder checks, comparing
  no Π binder, would miss); an index must be the declaration's variable,
  not one bound inside the instance term.
- Tests.

## 0.95.0

Output parameters: instance timing as Lean's rule, not an approximation;
2757 theorems across twenty modules, each verified by Lean.

- **`outParam(T)`** (`language_spec.md` §5.3): Lean's mark on a class's
  output parameter, a prelude constant that reads as `T` everywhere (the
  unifier's `whnf`) and hashes as `T` (`Canonical`), so no existing hash
  changes. `import-lean` keeps it in an extern's parameters
  (`extern class DFunLike(F: Sort(u_1), α: outParam(Sort(u_2)), β:
  outParam((x: α) → Sort(u_3)))`), where it erased it before. Not
  `semiOutParam`, whose argument Lean's search waits for as an input, nor
  on an instance binder (`[outParam <| AddGroup G]`), read as its class.
- **A stated instance is given once its class's inputs are known**, its
  parameters not marked as outputs, as Lean synthesizes it. 0.92.0's
  first-argument approximation stays for a class with no mark (the
  prelude's, or an `extern class` written without them). A class whose
  first parameter is an output (Lean's `Membership`, `Insert`) waited for
  it before; now its instance comes once the collection is known.
- No module of the suite changes counts: the approximation agreed with
  the rule on all of them.
- **Review fixes** (before release):
  - An instance binder wrapped in `outParam` was refused (its class not
    found under the mark): Mathlib's `AddTorsor`.
  - A later parameter headed by a marked one was read as a variable, not
    a hypothesis, which changed the extern's hash.
  - `semiOutParam` was taken for an output; an unmarked `extern class`
    lost the first-argument approximation.
  - The Lean backend's family test and the native elaborator read
    through the mark.
- Tests.

## 0.94.0

Equivalences of sets, traced: 2757 theorems across twenty modules
(2750), each verified by Lean.

- **Parameters hash canonically** (`ir_spec.md`, the hash): a
  definition's, structure's, inductive's or extern's parameter types are
  hashed in canonical form, as a theorem's context and every result type
  already were. `∀ x ∈ s: p(x)` and Lean's `∀ x: α: x ∈ s → p(x)` gave
  one parameter two hashes (`Equiv.Set.union'`). Only such a
  declaration's hash changes (a canonical type is its own canonical
  form), so the `pl2:` prefix stays.
- **`∀ (h: C):`** (`language_spec.md` §5.2): an explicit binder over a
  class, as in a parameter list; bare, `∀ h: C:` is an instance binder.
  The import prints Lean's `∀ (h : Nonempty α), P` so (`Equiv.ofLeftInverse`,
  whose premise read back as an instance binder once `Nonempty` was an
  `extern class`).
- **A coercion of `Equiv.refl` is the identity** (`type_system.md` §4):
  `⇑(Equiv.refl α) x`, or of its inverse, meets `x`, as Lean's
  `Equiv.refl_apply` and `refl_symm` are `rfl`; told by Lean name, at
  Lean's own instance (`Set.equivOfEq_apply`, `Equiv.Set.congr_apply` and
  their inverses).
- **`Injective` unfolds**, to Lean's `∀ ⦃a₁ a₂⦄: f(a₁) = f(a₂) → a₁ =
  a₂`: opaque since ProofLang had no strict-implicit binders, which 0.77.0
  added.
- **A λ that outruns its expected type waits** (`type_system.md` §4): a λ
  argument with more binders than its expected type knows, that type
  ending at an unsolved metavariable (`λ x ↦ λ y ↦ …` against `a → ?c`),
  is elaborated after the call's type meets the expected one, as Lean
  postpones such a `fun`. `Or.elim`'s motive is then `Injective(f)`, not
  the λ's unfolded type (`Equiv.ofLeftInverse_eq_ofInjective`), and
  `Logic.Equiv.Defs`' `Quotient.congrRight` checks (30 definitions).
- `Logic.Equiv.Set`: 84 theorems and 9 definitions (77 and 8).
- **Review fixes** (no bug found; refinements):
  - A call's stated instances are given before its type meets the
    expected one for a postponed λ, so the expected type never fills
    their slots with its own instances.
  - A postponed λ that another argument already fixed is reported as
    such.
  - Docs: which hashes change with canonical parameters (any with a
    bounded `∀`, `>`, `≥`, `≠` or `∉` in a parameter, and their
    dependents), and the hasher's rule for keeping the prefix; the
    conservative cases of the λ postponement; a quantifier's explicit
    binder in the parser's messages.
- Tests.

## 0.93.0

Functions on sets: 2750 theorems across twenty modules (2450 across
nineteen), each verified by Lean.

- **`Mathlib.Data.Set.Function` in the round-trip suite:** every theorem
  (300) and its definition. 0.92.0's import already took 298 of them.
- **An operator applied short is η-expanded:** Lean's `Membership.mem s`,
  a predicate, is `λ a ↦ a ∈ s` (before, "Membership.mem applied to 4
  arguments" refused it).
- **Lean's first-order approximation of a membership** (`type_system.md`
  §4): `?p(f(a))` against `f(a) ∈ s` is `?p := λ x ↦ x ∈ s`, as Lean solves
  `?p (f a) =?= Membership.mem s (f a)` (its element last). That covers
  `Subtype.coind_surjective` and `coind_bijective`, and `Data.Set.Basic`'s
  definition `Set.Nonempty.some` (`Classical.choose h`): 4 definitions.
- **Review fixes:**
  - **No escaping variable:** the approximation refuses a collection
    that mentions a bound variable (`∀ a: f(a) ∈ g(a)`), which `?p`'s
    solution cannot hold; the checker accepted what Lean rejects.
  - **`∈` only:** Lean's `a ∉ s` is `Not (Membership.mem s a)`, which its
    first-order approximation does not solve; the checker did.
  - **Explicit arguments only, at the use's levels:** η-expansion over a
    missing instance gave a λ that ignored it (the operator's conversion
    leaves its instance to search), and binder types kept the
    declaration's universe names; both are refused or substituted now.
  - The occurs check runs after the element is unified.
- Tests.

## 0.92.0

Terms as Lean elaborates them: 2450 theorems across nineteen modules
(2441), each verified by Lean.

- **Stated instances are read when Lean would synthesize them**
  (`language_spec.md` §5.3): once their class's first argument (its
  inputs) is known, before the next argument, else after the call's
  arguments; before, at once. In `Monotone{SubtypePreorder(p)}(f)` the
  instance fixed `α` as `Subtype(p)`, where Lean's term has `f`'s domain,
  `SetElem(s)`: same meaning, another hash, and the self-check refused it
  (`Equiv.image_monotone` and its siblings). Postponing every instance
  was measured first: it lost `Equiv.sigmaPreimageEquiv_apply`, whose
  `DFunLike` instance fixes the coercion's domain before its argument
  does, as Lean's `outParam`s are.
- **A constant pattern solution is typed by its metavariable**
  (`type_system.md` §4): `?β self` against `α` is `λ _: SetElem(univ) ↦
  α`, the coercion's domain, as Lean's instance gives it, not the local's
  `Subtype(…)` (`Equiv.Set.univ_apply`).
- `Logic.Equiv.Set`: 77 theorems (69). `Data.Set.Image`: 309 (308).
- Left, measured (`roadmap.md`).
- **Review fixes:**
  - **In the call's own scope:** only a call gives its own postponed
    instances, so one is never elaborated under the binders of a λ that
    is its argument (`useC{x}(λ x: ℕ ↦ idN(x))` read the λ's `x`).
  - A failed call drops the instances it postponed, so a structured
    proof's next step is not refused for them.
  - An instance whose metavariable the next argument's type mentions is
    given before that argument, which would otherwise solve it with its
    own instance in place of the stated one.
  - A constant pattern solution takes its metavariable's binder types
    only when they are solved.
- Tests.

## 0.91.0

Set algebra under `∈`: 2441 theorems across nineteen modules (2440), each
verified by Lean.

- **`∪`, `∩` and `\` of sets are their predicates** (`type_system.md`
  §4): `a ∈ s ∪ t` meets `a ∈ s ∨ a ∈ t`, `a ∈ s ∩ t` meets `a ∈ s ∧ a ∈
  t`, and `a ∈ s \ t` meets `a ∈ s ∧ ¬a ∈ t`, as `Set.union`, `inter` and
  `diff` are defined (each checked by Lean, `rfl`).
- **The unifier is told an operand's type** (`typeOfTerm`): the same
  operators stand for a `Finset`'s, whose membership in them is no
  definitional `∨`/`∧`, and for pointwise ones, so an operation is read
  only when its left operand is shown to be a `Set` (a local's, a
  constant's or an application's type, the elaborator's `_shallowType`;
  the IR validator's own likewise), or is a set builder or another such
  operation.
- `Logic.Equiv.Set`: 69 theorems
  (`Equiv.Set.sumDiffSubset_symm_apply_of_notMem`).
- **Review fixes:**
  - **`a ∉ s` meets `¬a ∈ s`**, Lean's notation for it: a hypothesis
    `a ∈ s ∧ a ∉ t` (as Mathlib's `Set.mem_diff` states it) was refused
    where `a ∈ s \ t` is expected.
  - **Against a flex term, after its approximation:** a membership (and
    `∉`) is read as its predicate where the other side is a metavariable
    applied (`?β (e a)`) only once Lean's constant approximation, which
    keeps the membership as written, did not solve it, as unfolding is
    tried then; before it against any other term.
  - An operation is a `Set`'s also when its right operand shows it, or
    its left is a set literal, a coercion to `Set(T)`, or a bound
    variable of type `Set(T)`.
- Tests.

## 0.90.0

Images of sets: 2440 theorems across nineteen modules (2132 across
eighteen), each verified by Lean.

- **`Mathlib.Data.Set.Image` in the round-trip suite:** 308 of its 312
  theorems (0.88.0 imported 152).
- **One identity for an extern a prelude entry stands for**
  (`Prelude.identityOfExtern`): the importer now hashes an extern it
  declares for such a constant at the entry's type (`Set.image` applied
  short, `SetImage(f)`) as the entry, as the elaborator already read the
  printed extern. Before, the two hashes differed, and the self-check
  refused every theorem mentioning `Set.image f` unapplied
  (`Set.image_injective`, `image_comp_eq`, `monotone_image`: 18 of the
  module's).
- Left, measured (`roadmap.md`): 4 of the module's theorems.
- **Review fixes:**
  - `closePi` is in the IR layer (`ir_ops.dart`), shared by the
    elaborator and the importer, so both close an extern's type alike.
  - Reading a membership's collections refunds the unfoldings it spent
    when it reduces neither, leaving the later fallbacks their budget.
  - Known limit, restated: membership in a `Set` operation reads Lean's
    global instance, so a local `Insert`/`Singleton`/`Compl` instance on
    `Set` is not told apart (the generated Lean then rejects the
    statement); no suite module declares one.
- Tests.

## 0.89.0

Equivalences of sets: 2132 theorems across eighteen modules (2064 across
seventeen), each verified by Lean.

- **`Mathlib.Logic.Equiv.Set` in the round-trip suite:** 68 theorems and
  8 definitions (0.88.0 imported 33 of its theorems).
- **`setImage(f, s)` and `finsetImage(f, s)` are functions**
  (`language_spec.md`, images): the constants behind `{f(x) | x ∈ S}`, so
  an import's `Set.image f s` with `f` no λ (`⇑e '' s`) reads back. 26 of
  the module's theorems.
- **Membership in Lean's set operations** (`type_system.md` §4): the
  collection under `∈` is read with what unfolds at its head unfolded
  (transparent externs, and definitions outside instance search: `f(a) ∈
  SetRange(f)` is `∃ y: f(y) = f(a)`), and `insert`, singletons and
  complements at `Set` are their definitions (`a ∈ insert b s` is `a = b
  ∨ a ∈ s`), told by their Lean names, at Lean's global instance. 9 more.
- Left, measured (`roadmap.md`): 27 of the module's theorems.
- **Review fixes:**
  - **No unbounded unfolding:** the collection's unfoldings are spent from
    the unification's budget. A recursive extern whose arm unfolds to a
    membership in itself overflowed the stack.
  - The operations' root names (`insert`, `singleton`, `compl`) are
    recognized too, and the type argument is read as the collection is.
  - Docs: definitions unfold under `∈` too.
- CI: the no-Lean job's limit is 40 minutes (25). Its tests took 24.5
  minutes on the runners, twice, and were cancelled at the limit after
  every test had passed; the same native tests take as long as before
  locally (`native_tactics_test`: 291 s, against 293 s at 0.88.0).
- Tests.

## 0.88.0

Recursive externs: 2064 theorems across seventeen modules (2063), each
verified by Lean; every theorem of `Logic.Function.Iterate`.

- **Recursive externs** (`language_spec.md` §4): `extern … unfolds to
  match n: 0 ↦ a; k + 1 ↦ NatIterate(op, k, op(a))`, a `match` whose arms
  mention the extern, states a structurally recursive Lean definition's
  equations. The checker unfolds it only where the match reduces at the
  arguments (`matchReduct`: variables, numerals and `p + c` at ℕ), so
  `NatIterate(f, 0, x)` is `x` and a variable count stays as it is. The
  generated Lean checks every arm, `by split <;> rfl`. A self-reference
  outside a `match` is `PL3008`, with an extern's reason.
- **The importer writes them:** the exporter sends a structurally
  recursive definition's equation lemmas as `match` arms (`equations`:
  `Nat.iterate.eq_1`, `eq_2`, generated in `MetaM`, so it now loads the
  environment extensions), and `import-lean` gives its extern that body.
  `Function.Iterate.rec_zero`, whose statement holds only once `f^[0] a`
  unfolds to `a`, imports and verifies, online and offline.
- Two refusals are left in the suite: `Nat.factorial`, by design, and
  `Equiv.setSubtypeComm_apply`.
- **Review fixes:**
  - **No capture:** an imported arm's variables are named apart from the
    extern's own parameter names, not Lean's λ names. Before, a variable
    could print as a parameter's name (`a + 1 ↦ H(a, a)`), and the
    unfolding was lost to the self-check.
  - Only arms the checker reduces are imported (variables, numerals,
    `p + c` at ℕ). An arm with a constructor pattern, or a variable its
    patterns do not bind, leaves the extern opaque, as before.
  - The extern in a matched value (`match F(n):`) is refused, so only an
    arm can recurse; an arm that does not shrink is bounded by the
    unifier's unfolding budget (documented).
  - A self-reference in an extern's signature keeps its former message.
  - The exporter loads the environment extensions only with `--values`,
    and reports an equation it could not generate on stderr.
  - The unifier reuses the reduct it found when it unfolds.
- Tests.

## 0.87.0

A larger suite: 2063 theorems across seventeen modules (1892 across
thirteen), each verified by Lean; 3 of the suite's refusals left,
`Nat.factorial` by design.

- **Four more Mathlib modules in the round-trip suite:**
  `Mathlib.Data.Option.Basic` (44 theorems), `Data.Sum.Basic` (52),
  `Logic.Function.Iterate` (40) and `Data.Sigma.Basic` (35, and 4
  definitions).
- **`∈` at an `Option` is an equation** (`type_system.md` §4): `a ∈ x`
  meets `x = OptionSome(a)`, Lean's definition of that membership, where
  the other side is such an equation. The unifier tells `Option.some` by
  its Lean name (`Environment.leanName`). This covers
  `Option.pmap_bind`, `pbind_eq_none` and the two `join` theorems.
- **A bounded quantifier meets its unbounded form:** `∀ a ∈ x: p(a)`
  meets `∀ a: α: a ∈ x → p(a)` (`∃` with `∧`), as the semantic hash
  already read it (`Option.mem_pmem`).
- Left, measured: `Function.Iterate.rec_zero`, where `f^[0] a` is `a`
  only by `Nat.iterate`'s recursion. Two modules were measured but not
  added: `Mathlib.Logic.Equiv.Set` (33 theorems imported, 68 refused) and
  `Data.Set.Image` (152 imported, 162 refused). They are the next
  coverage targets (`roadmap.md`).
- **Review fixes:**
  - **Not at an open collection:** `a ∈ ?s` is not read as `?s = some a`.
    That would assign `?s` the equation's side whatever its type, so an
    Option's equation could pass where a set's membership is expected.
  - **Offline linking:** a Lean projection that some project extern
    declares without the clause links by no projection, since that
    extern's statements hash unreduced.
  - `Option.some`'s root alias `some` is recognized too.
  - The elaborator's global-membership check uses the same Lean-name
    lookup as the unifier.
  - The known limit is documented: a local `Membership` instance on
    `Option` is not told apart.
- Tests.

## 0.86.0

Named implicits: 1892 theorems across thirteen modules (1891), each
verified by Lean; 2 of the suite's refusals left (3), `Nat.factorial` by
design.

- **Implicits nothing fixes are stated by name:** a constant applied to
  implicit and instance arguments only, whose implicit arguments no
  explicit one fixes, is ascribed its type (since 0.63.0). Where that type
  holds an instance left to Lean, so no ascription can be printed, the
  import now gives the implicits by name instead (`uniqueElim{ι := α, α
  := β}`). Before, it printed the bare constant, which left them to the
  expected type, and that type itself depended on instances left to Lean.
  `Equiv.piUnique_symm_apply` imports, so every theorem of
  `Mathlib.Logic.Equiv.Defs` does (188, from 187).
- **Review fixes (to 0.85.0's projection externs):**
  - **A constructor from another module brings its universes and
    imports:** the projection's `rfl` check binds the constructor's
    parameters, so a `universe` it uses that the module did not otherwise
    declare made the generated Lean fail.
  - **Hashing stays linear:** a spine is checked for a projection once, at
    its outermost application, and the importer finds an extern by its
    reference in a map, not by scanning every extern.
  - Two project externs of one Lean projection that disagree link by
    neither in offline verification, as for polymorphic externs.
  - An extern with both clauses reduces as a projection even when applied
    short of its unfolding.
- Tests.

## 0.85.0

Projections: 1891 theorems across thirteen modules (1890), each verified
by Lean; 3 of the suite's refusals left (4).

- **Projection externs** (`language_spec.md` §4): `extern PLiftDown(…) →
  α = PLift.down projects field 1 of PLiftUp` states that the Lean
  constant is a structure's projection function. The checker reduces it
  applied to its constructor to the field, as Lean does (`PLiftDown(
  PLiftUp(x))` is `x`), once comparing the terms as they are has failed.
  The generated Lean checks the claim with `rfl`. The clause is left out
  of the extern's own hash. A malformed clause is `PL2020`.
- **The semantic hash reads such a redex as its field**
  (`semantic_model.md` §5), since a Lean term may keep it where an
  elaboration solves the field. Only externs with the clause reduce, so a
  module without one hashes as before and the prefix stays `pl2`. A
  dependent statement holding the redex hashes differently with and
  without the clause.
- **The importer writes the clause:** the exporter marks Lean's structure
  projection functions (not a class's) with their constructor and field.
  `import-lean` states the clause when the import has that constructor,
  so `Equiv.psigmaEquivSigmaPLift_apply` imports
  (`Mathlib.Logic.Equiv.Defs` 187 theorems, from 186).
- Left, measured: `Equiv.setSubtypeComm_apply` (a kernel projection `h.1`
  of a proof of `∃`, at a membership in a set builder) and
  `Equiv.piUnique_symm_apply`.
- **Review fixes:**
  - **Offline verification reduces as the elaborator does:** a certified
    statement holding a projection at its constructor is converted with
    the project's projection externs, by Lean name (`LeanToIr.
    knownLeanProjections`, as a certificate's constants carry no marks),
    and the expected hashes reduce as the elaborator's do, so
    `psigmaEquivSigmaPLift_apply` links by hash.
  - **The clause is no dependency in a bulk import:** dropping a
    constructor's extern keeps its projection's extern, without the
    clause, as an unfolding is dropped.
  - The self-check's unfolding comparison reduces projections too.
  - Hashing looks up an application's head before building its spine.
  - A clause naming a parameter or the extern itself is `PL2020`.
  - The docs say a dependent's hash depends on the clause.
- Tests.

## 0.84.0

Declaration order: 1890 theorems across thirteen modules, each verified
by Lean; 4 of the suite's refusals left (6).

- **Externs and definitions in dependency order:** an imported module
  declares each extern as early as the definitions it mentions allow
  (`ImportPrinter.declarationOrder`), not every extern first; none goes
  inside a mutual group.
- **A rejected definition is an extern, whatever its type mentions:** the
  0.82.0 fallback (a definition the self-check rejects is imported again
  as an extern) now also applies to one whose type mentions another
  imported definition, declared after it: `Relation.SymmGen.decidableRel
  : DecidableRel (SymmGen r)` and `Quot.congrLeft`, refused before. A
  reducible definition whose type mentions one still stays a definition.
- Left, measured: `Equiv.piUnique_symm_apply` (a bare `uniqueElim` whose
  implicit family the checker cannot fix: its other side's type depends
  on instances left to Lean) and `Equiv.psigmaEquivSigmaPLift_apply` (a
  projection of a constructor).
- **Review fixes:**
  - **Only a definition's own mismatch makes it an extern, at its type
    too:** one whose parameters or type (not only its body) mention
    another mismatched definition is decided in the next round, so it
    keeps its checked body if it checks once that one is an extern.
  - **The order is linear:** each extern's needs are computed once
    (Kahn's algorithm), not again after every definition.
  - Comments the new order made stale; the roadmap's count.
- Tests.

## 0.83.0

Lean's own instances: 1890 theorems across thirteen modules (1887),
each verified by Lean.

- **`∈` at Lean's collections** (`language_spec.md`, other collections):
  `∈` and bounded binders work on `Option(α)`, `List(α)` and `Array(α)`
  with no `Membership` instance in scope, as Lean finds its global ones
  (`Option.instMembership`, …). `b ∈ g(x)` at `g: β → Option(α)`:
  `Function.injective_of_isPartialInv_right`
  (`Mathlib.Logic.Function.Basic` 217 theorems, from 216).
- **`\` at an `SDiff` instance:** `a \ b` works at a type with an `SDiff`
  instance in scope, or a family of them, and pointwise at a function
  type whose codomain has one (Lean's `Pi.instSDiff`). The importer reads
  `(x \ y) i` as `(x \ y)(i)`, as it reads `(f ∘ g) x`: `Pi.sdiff_def`
  and `Pi.sdiff_apply` (`Mathlib.Order.Basic` 240 theorems, from 238).
  A type with no instance is still `PL3010`.
- 6 of the suite's refusals are left (9 before).
- **Review fixes:**
  - **Lean's collections take `∈` and `∉` alone:** `∪ ∩ ⊆ \` on an
    `Option`, `List` or `Array` stay `PL3010`, as Lean has no such
    instances.
  - **A pointwise `\` needs an instance at every point:** an `SDiff`
    instance at one fibre (`SDiff(π(c))`) is no `∀ i, SDiff(π(i))`, which
    `Pi.instSDiff` needs; a codomain of sets or Finsets has one.
  - **A set's `\` applied to an element stays refused:** `(s \ t) a`,
    legal in Lean (`Set α` is `α → Prop`), is reported with its reason,
    not printed as ProofLang that does not check.
  - The README's version.
- Tests.

## 0.82.0

Eliminators: 1887 theorems across thirteen modules (1880), each verified
by Lean.

- **Implicit arguments by name,** `f{name := value}`
  (`language_spec.md` §5.3): after the instances, the braces give an
  implicit parameter by name, for an argument no unification infers.
  `EqNdrec{motive := C}(x, h)`: an eliminator's motive. The rest are
  filled as at any use; an unknown or repeated name is `PL2017`. The IR
  has every implicit argument anyway, so the hash is unchanged.
- **Eliminators import:** `Eq.rec`, `Eq.ndrec`, `Eq.recOn` and
  `Option.rec`, refused since 0.52.0 (no checker infers a motive), now
  import with their motive stated, and in Lean an eliminator (a parameter
  named `motive` heading the result, `motiveParameter`) is written with
  every argument, `@Eq.ndrec α a C x b h`. All seven uses in the suite
  import: `Function.LeftInverse.eq_rec_eq`, `eq_rec_on_eq`, `eq_rec_inj`,
  `eq_rec_on_bijective`, `Option.rec_update` (`Mathlib.Logic.Function.Basic`
  216 theorems, from 211), `set_coe_cast` (`Mathlib.Data.Set.Basic` 299,
  from 298) and `rec_heq_of_heq` (`Mathlib.Basic.Logic.Basic` 235, from
  234).
- **A definition the self-check rejects is an extern:** a bulk import
  first imports such a definition again as an extern (its signature
  only), as one whose body does not convert is, and checks again, rather
  than dropping it with everything that mentions it.
  `Function.update`'s body converts now (`Eq.ndrec`) but does not check
  (instance search at a local `DecidableEq(α)`); it stays an extern, as
  before. The same takes five definitions off the refusal list: four as
  externs, not checked definitions (`Quot.congrRight`,
  `LinearOrder.toLattice`, `Subtype.decidableLE` and
  `Subtype.decidableLT`), and `Quotient.congrRight` as a checked
  definition, once `Quot.congrRight` is an extern
  (`Mathlib.Logic.Equiv.Defs` 29 definitions, from 28). 9 of the suite's refusals are left (21
  before), one of them `Nat.factorial`, which the prelude provides.
- **Review fixes:**
  - **Eliminators whose motive can't be stated are still refused:** a
    constant with an implicit `motive` that is no family heading its
    result (`Nat.below`, a `{motive : Prop}`) can't be stated, so what
    uses it is still refused, with that reason.
  - **An eliminator that doesn't reach its motive is unprintable:** one
    used bare or applied short of its motive is reported as unprintable,
    not left to a failed self-check.
  - **A rejected definition stays a definition if its type mentions
    another:** one whose type mentions another imported definition stays
    a definition (every extern is declared first).
  - **Only a definition's own mismatch turns it into an extern:** a
    definition whose mismatch comes from another mismatched definition is
    decided in the next round, not turned into an extern with it.
  - Tests.

## 0.81.0

Type synonyms in imported arguments: 1880 theorems across thirteen modules
(1878), each verified by Lean.

- **An argument at a type synonym is ascribed with it:** where a
  parameter's type is an implicit parameter whose value is a transparent
  extern (`EquivPerm(α')`), the import prints the argument ascribed,
  `(EquivRefl(α'): EquivPerm(α'))`. Re-elaborated bare, the implicit was
  solved from the argument's own type, the synonym unfolded
  (`Equiv(α', α')`), where Lean's instance gives it as written.
  `Equiv.permCongr_refl` and `permCongr_trans` import
  (`Mathlib.Logic.Equiv.Defs` 186 theorems, from 184), and
  `Equiv.permUnique` (28 definitions, from 27).
- **Review fixes:** the ascription is made on the `f(a){i}` path too, at
  a strict-implicit `⦃α⦄` too, and only at a synonym of a type (a proof
  at a proposition synonym, `Function.RightInverse`, stays bare); a
  synonym with no ProofLang spelling leaves the argument bare rather than
  refusing the declaration; tests.
- **Measured, not done:** the plan's reductions of concrete structures,
  a coercion through a concrete instance (`⇑(Equiv.refl α) a` as `a`,
  `Quot.congrRight`) and a projection of a constructor (`PLift.down
  (PLift.up x)`, `Equiv.psigmaEquivSigmaPLift_apply`), need structure
  values and instance reduction the checker does not have; diagnosing
  the group found the synonym cause above instead.

## 0.80.0

Instances after a call, and `DecidableEq`: 1878 theorems across thirteen
modules (1876), each verified by Lean.

- **`f(a){i}`** (`language_spec.md` §5.3): braces after a call fill the
  instance parameters that follow its arguments, as `f{i}` fills the
  leading ones; the call may go on, `f(a){i}(b)`. Lean's `DecidableLE
  (α) [LE α]` at a stated instance is `DecidableLE(α){i}`. Without
  braces those instances are found by search, as before.
- **The importer states an instance wherever it is:** after an explicit
  parameter it was refused (since 0.75.0), now it is written after the
  call, the groups in order (`f{i}(a){j}(b)`):
  `compare_of_injective_eq_compareOfLessAndEq` (`Mathlib.Order.Basic`
  238, from 237), `lawful_beq_subsingleton` (`Mathlib.Basic.Logic.Basic`
  234, from 233). `Function.Injective.linearOrder` is no longer refused,
  but stays an extern (its body does not convert).
- **A prelude `Decidable`,** `Decidable(p: Prop) → Type` (an `extern
  class` in imports before), and `DecidableEq(α)` unfolding to Lean's
  definition, `(a, b: α) → Decidable(a = b)`:
  `Function.Injective.decidableEq` and `decidableEq_of_subsingleton`
  import; `Mathlib.Logic.Function.Basic` has 14 definitions (9),
  `Mathlib.Logic.Equiv.Defs` 27 (26), `Mathlib.Basic.Logic.Basic` 9 (7).
- **Review fixes:**
  - the expected type reaches `f(a){i}`'s arguments, past the braces'
    instances, as it reaches a call without braces;
  - `le(a, b){i}` says an operator takes its instance before its
    arguments (`PL2017`), not that `le` is unknown;
  - the importer states only the instances a missed one's run needs:
    another run's stay holes (`f(x){b}`, not `f{a}(x){b}`);
  - a strict-implicit argument no explicit one follows is reported
    unprintable, not dropped;
  - the refusal count is measured: 24 across the suite.

## 0.79.0

Binder kinds completed: 1876 theorems across thirteen modules (1871),
each verified by Lean.

- **Implicit Π types** (`language_spec.md` §4.1): `{x: α} → β` and
  `⦃x: α⦄ → β` (ASCII `{{x: α}} → β`) are Lean's `{x : α} → β` and `⦃x :
  α⦄ → β`, the binder kind in the meaning and the generated Lean. The
  importer printed such a type as unprintable since 0.77.0:
  `Function.pred_update` (`Mathlib.Logic.Function.Basic` 211, from 210),
  both `trans_induction_on` (`Mathlib.Logic.Relation` 173, from 171),
  `Set.decidableSetOf` (`Mathlib.Data.Set.Basic` 3 definitions, from 2).
- **Hypotheses apply** as the functions they are, under propositions as
  types: `h: ∀ x: α: P(x)` applied to `a` is `P(a)`, `k: p → q` applied to
  `hp` is `q`, and `Psup: ∀ ⦃x, y⦄: P(x) → …` applied to `hx` fills `x`,
  `y` (`Subtype.mk_sup_mk`, `mk_inf_mk`: `Mathlib.Order.Lattice` 123, from
  121). Before, only a hypothesis whose type unfolded to a `∀` applied.
- **Implicit λs:** against an expected `∀ {a, b: Prop}: …` a term is read
  under the binders, as Lean introduces them (`Iff.eq`'s `propext`:
  `Mathlib.Basic.Logic.Basic` 7 definitions, from 6); a bare local of
  such a type gets its implicit arguments, as a constant does. An
  implication meets a non-dependent Π.
- **Lean output:** a local of a type with implicit binders, applied to
  every argument as the IR has it, is `@motive a b h`; a λ keeps its
  binder kind (`fun {α : Type} => …`).
- **Review fixes:**
  - the introduced λ's variable is inaccessible, as Lean's: `n + 1`
    against `{n: ℕ} → ℕ` keeps the outer `n`;
  - no λ is introduced for a local whose own type (unfolded) already has
    the implicit binder, nor kept when the term under it leaves a
    metavariable unsolved (rolled back);
  - a bare hypothesis keeps its implicit binders (no `h(?x)`);
  - a written λ gets the implicit λ too, as Lean's `fun a => a` does;
  - the Lean output knows `have`, `intro` and `suppose` binders' types
    (`@h …`), and an inductive's parameters in its constructors;
  - the import printer hides a local's instance arguments too, and
    reports an implicit one no explicit argument follows instead of
    dropping it.
  Not yet: `obtain`, `cases` and induction-hypothesis binders of such a
  type in a structured proof.

## 0.78.0

Re-elaboration fixes: 1871 theorems across thirteen modules (1868), each
verified by Lean.

- **A constant used as a function of its instance** (`Function.Injective
  (@Preorder.toLE α)`) imports as `λ i: Preorder(α) ↦ PreorderToLE{i}`,
  equal by η. Before, the instance was a hole, so `PreorderToLE` read
  back as a value of `LE(α)`, not a function. `Mathlib.Order.Basic`
  imports 237 theorems (234): `Preorder.toLE_injective`,
  `PartialOrder.toPreorder_injective`,
  `LinearOrder.toPartialOrder_injective`.
- **The checker unfolds non-recursive definitions** where a comparison
  fails or a function type is needed, as Lean's elaborator does
  (`type_system.md` §4): `Order.Preimage(f, s)(x, y)` is `s(f(x), f(y))`,
  so `Order.Preimage.decidable` imports (3 definitions, 2 before). A
  recursive or mutual definition never unfolds.
- **`¬p` meets `p → False`,** Lean's definition of `Not`:
  `Classical.choice_of_byContradiction'` imports
  (`Mathlib.Basic.Logic.Basic`, 6 definitions).
- **Review fixes:**
  - definitions do not unfold where the checker stands in for instance
    search (a `Membership` instance's collection type), as Lean's search
    sees through no `def`;
  - a definition whose body holds a hole (an instance left to Lean) does
    not unfold, since a hole would match anything;
  - the λ over an instance parameter is at the use's universe levels, and
    a parameter type that does not convert keeps the hole (and the
    externs it added are removed) instead of refusing the declaration;
  - the unifier's docs say what unfolds, and where Lean checks it.
- **Not yet:** `DecidableEq(α)` unfolding (the prelude has no `Decidable`);
  an operator unfolded through its instance (`Subtype.decidableLE`); `\`
  on functions; `∈` on `Option`.

## 0.77.0

Binder kinds: 1868 theorems across thirteen modules (1855), each verified
by Lean.

- **Implicit `∀` binders** (`language_spec.md` §4.1): `∀ {a, b: α}: P`
  and `∀ ⦃x, y: α⦄: P` (ASCII `{{x, y: α}}`) are Lean's `∀ {a b : α}, P`
  and `∀ ⦃x y : α⦄, P`. The binder kind is part of the meaning and of the
  generated Lean. A strict-implicit binder is filled only when an
  explicit argument follows it, as in Lean.
- **Explicit parameters of a class type:** `(s: Setoid(α))` in a
  parameter list is passed by the caller (Lean's `(s : Setoid α)`);
  without the parentheses a class-typed parameter is an instance, as
  before. An implicit one, `{ra: Setoid(α)}`, is implicit (filled by
  unification), no longer an instance.
- **The importer keeps premises with implicit binders** (refused since
  0.52.0): the generated Lean states them as Lean does, so the citation
  meets the same type. `Mathlib.Logic.Relation` imports 171 theorems
  (167), `Mathlib.Logic.Equiv.Defs` 184 and 26 definitions (179 and 25,
  with `Quotient.congr`), `Mathlib.Order.Lattice` 121 (119),
  `Mathlib.Order.Basic` 234 (233), `Mathlib.Data.Bool.Basic` 64 (63).
- **Review fixes:**
  - offline verification reads a strict-implicit binder back as one, and
    an implicit hypothesis parameter (`{h: P}`) keeps its kind in the
    meaning, as `∀ {h: P}:` does, instead of becoming `P → Q`;
  - native compilation gives `∀ {x}:` and `∀ ⦃x⦄:` their binder kinds,
    as the generated Lean does (kernel digests include them);
  - a strict-implicit parameter is never given an instance by `f{i}`, and
    counts as implicit wherever implicit ones do;
  - diagnostics print `∀ {x: α}:` and `∀ ⦃x: α⦄:`;
  - `{{` and `}}` must be written adjacent;
  - tests: offline verification of both binder kinds, native binder
    kinds.
- **Still refused:** an implicit binder in a Π type of data (`(f : ∀ {i},
  α i → β i)`), which has no ProofLang type form yet: reported as
  unprintable rather than printed explicit; `Quot.congrRight` and
  `Quotient.congrRight`, which need `⇑(Equiv.refl α) a` reduced to `a`.

## 0.76.0

Importer clean-ups: 1855 theorems across thirteen modules (1849), each
verified by Lean.

- **Lean's derived eliminators skipped:** `casesOn`, `recOn`, `below`,
  `brecOn` (and `binductionOn`, `ibelow`), which Lean generates for every
  inductive type, are no longer exported, as `noConfusion` since 0.73.0.
  They were 22 of the suite's 97 refusal reports. The round trip now
  checks that no generated declaration is reported.
- **A bare `Not`** (`xor True = Not`, `¬Injective` as `Not ∘ Injective`)
  imports as `λ p: Prop ↦ ¬p`, as a partial connective does:
  `Mathlib.Logic.Function.Basic` imports 210 theorems (206:
  `Function.not_injective`, `not_surjective`, `not_bijective`,
  `not_involutive`), `Mathlib.Basic.Logic.Basic` 233 (232: `xor_true`).
- **An operator applied past its operands** applies its result:
  `(f ∘ g)(x)` (`Equiv.arrowCongr_apply`), so
  `Mathlib.Logic.Equiv.Defs` imports 179 (178).
- **Review fixes:** only a composition applied past its operands applies
  its result (a pointwise `\` at a function type stays refused, with its
  reason); the derived eliminators are skipped only under an inductive
  type (an author's `Multiset.recOn` is kept); the round trip checks
  every skipped name; the roadmap counts what remains (69 refusals).
- **Not yet:** `Quotient`'s explicit `(s : Setoid α)` reads back as an
  instance parameter (a class's binder is one in ProofLang); writing an
  explicit one needs binder syntax, planned with implicit binders in Π
  types for 0.77.0.

## 0.75.0

Explicit instances: 1849 theorems across thirteen modules (1810), each
verified by Lean.

- **`f{i}(a, b)`, an instance stated** (`language_spec.md` §5.3): the
  braces fill the callee's leading instance parameters, in order, instead
  of instance search; `f{i}` alone is the function at that instance
  (`Monotone(max{i})`). In Lean, `@f _ i a b`. A `{` never followed an
  expression before, so no source changes meaning.
- **Operators at an instance:** `le{i}(a, b)`, `lt{i}(a, b)`,
  `max{i}(a, b)` and `min{i}(a, b)` are `≤`, `<`, `max` and `min` at
  instance `i`. The prelude gains their classes `LE`, `LT`, `Max` and
  `Min` (externs in imports before). `le` and `lt` take braces only.
- **Meaning:** a stated instance is part of the term, so `le{i}(a, b)`
  and `a ≤ b` hash differently. The braces are allowed on a constant
  whose parameters are its Lean constant's: an extern, a definition, or
  one of the four operator forms; a local or another prelude function is
  `PL2017`, more instances than instance parameters `PL3003`.
- **The importer states an instance** search may miss instead of
  refusing the declaration: one built from the arguments
  (`Equiv.le_def`, `Subtype.coe_sup`, `Function.update_sup`), one of two
  binders that may provide it (`LE.ext`'s `x` and `y`, the `ext` lemmas
  of the order and lattice classes, `Preorder.toLE_injective_iff`), or a
  classical one. Every instance argument before it is stated too.
  `Mathlib.Order.Basic` imports 233 theorems (213),
  `Mathlib.Logic.Equiv.Defs` 178 (170), `Mathlib.Order.Lattice` 119
  (111), `Mathlib.Basic.Logic.Basic` 232 (230) and
  `Mathlib.Logic.Function.Basic` 206 (205).
- **Names:** an imported theorem named like an operator form (`LT.lt.le`)
  keeps its namespace, `lt_le`, as one named like a prelude constant
  does, so it does not shadow `le{x}`. An `extern … = Max.max` keeps its
  own identity, not the form's (`Pi.sup_apply`'s over-applied `Max.max`).
- **Still refused:** an instance after an explicit parameter
  (`DecidableLE (α) [LE α]`, `Function.Injective.linearOrder`), which
  braces cannot reach, and the other operators' (`≥`, `>`, `+`, `∈`).
- **Review fixes:**
  - offline verification links a theorem that states an instance by
    source, not as a different statement: Lean's statement carries every
    instance, so it cannot tell `le{x}(a, a)` from `a ≤ a`;
  - an imported declaration named `max` (or `le`, `lt`, `min`) comes
    before the operator form with braces too, as without;
  - an `LT` binder no longer counts as a provider of `≤` (nor `LE` of
    `<`);
  - a `LinearOrder` binder counts as a provider of an extern's `Max` or
    `Min`;
  - tests: an instance-family λ stated and read back.

## 0.74.0

Pair projections as functions, and order duals: 1810 theorems across
thirteen modules (1798), each verified by Lean.

- **`Prod.fst` and `Prod.snd` unapplied** (`Injective Prod.fst`,
  `Prod.fst ∘ Prod.map f g`) import as `λ p: α × β ↦ p.1`, as a known
  structure's projection given only its parameters does. Before, they
  were externs, a second spelling of `p.1` that did not read back, and
  every theorem using one was dropped: `Mathlib.Data.Prod.Basic` imports
  49 theorems (41).
- **A coercion's result family** solved by approximation is the other
  side as written, not unfolded first: `toDual_sup`'s `⇑toDual (a ⊔ b) :
  αᵒᵈ` has the family `λ _ ↦ OrderDual(α)`, Lean's, where unfolding
  `OrderDual(α)` first gave `λ _ ↦ α`. `Mathlib.Order.Lattice` imports 111
  theorems (107): `toDual_sup`, `toDual_inf` and the `max`/`min` pair.
- **Still refused**, both needing more than a fix:
  `Equiv.psigmaEquivSigmaPLift_apply` (a projection of a constructor,
  `PLift.down (PLift.up x)`, to reduce) and `Iff.eq` (implicit λs to
  introduce against a `∀`).

## 0.73.0

Hypotheses whose type unfolds, universe levels of Π types, and Lean's
generated declarations skipped: `Mathlib.Logic.Function.Basic` imports 205
theorems (201 before) and 9 definitions (8), each verified by Lean.

- **Unfolding where a shape is needed:** a hypothesis whose type unfolds
  to a function's is applied, as Lean's elaborator unfolds it:
  `h: Surjective(f)` applied to `b` (`surjInv`, and the four theorems
  about it), `H: DecidableRel(r)` to two arguments. Before, the checker
  unfolded only where two types did not unify. A hypothesis stated as a
  `∀` is still no function; the IR validator applies as the checker does.
- **Prelude definitions:** `Surjective` and `Bijective` unfold to Lean's
  definitions (`∀ b, ∃ a, f a = b`; `Injective f ∧ Surjective f`).
  `Injective` stays opaque: Lean's binds strictly implicitly (`∀ ⦃a₁
  a₂⦄`), which ProofLang cannot write.
- **Unfoldings through abbreviations:** an imported extern's unfolding
  inlines a reducible definition it meets rather than refusing it
  (`DecidableLE` → `DecidableRel (· ≤ ·)` → `(a b) → Decidable (a ≤ b)`),
  and may add an inductive type (`Decidable`) as an extern. The exporter
  exports what a small reducible definition's value mentions.
- **Universe levels:** a Π over a local type is at that type's universe
  (`(a: α) → Decidable(…)` with `α: Type(u)` is `Sort(max(1, u + 1))`,
  not `Type`), and sort levels compare up to the order of their `max`
  operands. This was the `DecidablePred` mismatch noted in 0.71.0.
- **Generated declarations skipped:** `noConfusion`, `noConfusionType`,
  `ctorIdx`, and the congruence lemmas `congr_simp` and `hcongr_<digits>`
  (an author's `hcongr_left` is kept), which no author writes. They were refused or, a few, imported:
  `Mathlib.Data.Bool.Basic` imports 63 theorems (64),
  `Mathlib.Order.Defs.LinearOrder` 2 definitions (3), and
  `Mathlib.Logic.Equiv.Defs` 170 theorems and 25 definitions (172 and 26).
- **Still refused:** `Subtype.decidableLE` and `decidableLT`, which need
  the subtype's `≤` instance unfolded (the checker searches no instance);
  `Preorder.toLE_injective` and its siblings, which pass an instance
  explicitly; `DecidableEq` met by a λ; `Order.Preimage.decidable` in a
  bulk import (it imports alone).
- 1798 theorems across thirteen modules.

## 0.72.0

Coercions through a derived instance: `Mathlib.Logic.Equiv.Defs` imports
172 theorems (167 before) and 26 definitions (25), each verified by Lean:
1797 theorems across thirteen modules.

- **Instance projections unfold:** a class projection at a reducible
  instance built from a local instance binder is that binder's
  projection, as Lean's `whnf` makes it. `⇑f`, Lean's `DFunLike.coe` at
  `EquivLike.toFunLike x` for `[x : EquivLike F α β]`, imports as
  `EquivLikeCoe(f)`. ProofLang leaves instances to Lean's search and its
  checker searches none, so before, `EquivLike.toEquiv` (an `Equiv` built
  from `⇑f` and `EquivLike.left_inv`'s proof about `EquivLike.coe f`) did
  not check, and the five theorems about it were dropped with it.
- **Only where nothing changes meaning:**
  - The instance must be one search finds, not one built from the
    arguments: `Equiv.ord_def`'s `compare a b` at the `Ord α` that `e`
    builds would unfold to its right side, true by definition but with
    the statement gone. It stays refused.
  - The result must be on the same carriers, in every class argument
    (`EquivLike F α β` for `DFunLike F α (fun _ => β)`): `toDual_sup`'s
    `min` at `OrderDual α` is `max` at `α` by its instance, which
    ProofLang would read as another statement, and likewise `SMul M αᵒᵈ`
    from `SMul M α`.
  - A concrete instance (`⇑e` of an `Equiv`) is not unfolded: Mathlib
    states its theorems with the coercion, not `e.toFun`.
  - Each definition unfolded is instantiated at the use's universe levels
    (not left at its own parameters, which would leak into the
    statement); a use with another number of levels is not unfolded.
- **The exporter** marks instance-reducible definitions
  (`"instanceReducible": true`: instances, and others such as `Nat.add`),
  whose values it already exported. Not `implicit_reducible` ones, which
  Lean does not unfold at instance transparency.

## 0.71.0

Two more Mathlib modules in the round-trip suite, and the fixes measuring
them called for: 1792 theorems across thirteen modules (1231 across
eleven), each verified by Lean through the generated code.

- **New modules:** `Mathlib.Data.Set.Basic` (298 theorems) and Mathlib's
  `Logic.Basic` (230; at `Mathlib.Basic.Logic.Basic` in this Mathlib).
  Before, they imported 288 and 211, and the second verified none: the
  generated check of `hidden {α} {a : α} : α` left `a` to Lean, which
  failed the module. A check now writes `@hidden α a` when nothing fixes
  an implicit.
- **Importing:**
  - A set builder or `∃` over a predicate that is no λ (`setOf p`,
    `Exists p`) is η-expanded, and so is a bare `setOf`.
  - An instance premise inside a statement (`[Nonempty α] → P`) stays an
    instance binder, not an implication.
  - An instance of a class of propositions built from the arguments
    (`invFun`'s `⟨a⟩`) is refused, as for other classes: search does not
    build it.
  - An implicit that only appears applied (`p` in `h : p w`) counts as
    unfixed, so the call is ascribed its type. An extern's signature
    check still leaves Lean what it solves uniquely (`p` in `∃ x, p x`).
  - A predicate that converts to a λ (`Exists (Eq a)`) is applied by
    substitution: `∃ x, a = x`.
- **Checking:**
  - `∈` works over any collection with a `Membership` instance in scope
    (not one whose type is still unknown).
  - A class of propositions (`Fact p`) and a family of instances
    (`∀ x, Decidable (P x)`, `∀ x, P x → Nonempty (β x)`) give instance
    binders, as any class does (language spec §4). Lean's explicit
    argument of such a class (`Classical.choice`'s) has no ProofLang
    spelling.
  - The expected type is used before the arguments where an implicit is
    applied (`Exists.intro`'s `p`).
  - A value's type may fix an implicit at a declaration's own parameters
    (`rfl`'s `α`).
  - `a ∈ {x | P}` unifies with `P` at `a`, and `a ∉ {x | P}` with `¬P`.
- **Printing:** `s ⊆ (e: T) → P` keeps its left side in parentheses. Read
  back bare, `(e: T) →` was a Π binder.
- **Gains elsewhere:** `Mathlib.Logic.Function.Basic` imports 201
  theorems (186 before) and 8 definitions (7), `Mathlib.Order.Basic` 213
  (199) and 2 definitions (1), `Mathlib.Order.Lattice` 107 (103), and
  `Mathlib.Logic.Equiv.Defs` 25 definitions (18).

## 0.70.0

`verify --incremental` covers mutual theorems.

- **Mutual groups:** a `mutual theorem` group is reused whole or not at
  all. Its key covers every member's lines, so editing one member
  re-proves the group. A reused group's members are written as axioms
  outside any `mutual` block, which takes none. Before, mutual theorems
  were always proved again.
- **Search, unchanged:** a `strategy search` theorem is still proved once
  more after its first verification, through the replay of the script
  its search found. The replay is text Lean has not compiled, so reusing
  the verdict there could report verified when a full build fails. Its
  behavior is now documented and pinned by a test.

## 0.69.0

The checker solves what Lean's elaborator solves for coercions and
implicit arguments. The plan for this version was universe levels on
imported constants, but measuring first showed that the level refusal
cost Equiv.Defs little, while 69 of its declarations failed the
importer's self-check. This version fixes most of those:
`Mathlib.Logic.Equiv.Defs` imports 167 theorems (130 before) and 18
definitions, each verified by Lean. `Mathlib.Logic.Function.Basic` gains
3 theorems and `Mathlib.Order.Lattice` 4: the round-trip suite covers 1231
theorems across eleven modules.

- **Backtracking:** a failed unification attempt is rolled back before
  the next way is tried (`MetaContext.rollback`). `?b p` against
  `EquivPerm(β')` first assigns `?b := EquivPerm`, fails on `p`, and the
  pattern `?b := λ _ ↦ EquivPerm(β')` then solves it.
- **Constant approximation:** a metavariable applied to values that are
  no pattern (`?β (e x)` against `α`: the result family of `e.symm (e x)`,
  which only the `EquivLike` instance fixes) is constant in them, typed by
  the metavariable's own type (an implicit argument now records it). It
  is the last resort, so it only turns an error into an acceptance that
  Lean judges.
- **η:** `λ i ↦ β(i)` unifies with `β`, and the semantic hash η-reduces,
  as Lean's definitional equality does.
- **Implicit arguments:**
  - A value whose type is not known yet, applied to an argument, is a
    function, `?A → ?B` (`default(x)` at `α → β`).
  - An implicit argument's type is its solution's: `Eq.trans`'s `{a}`
    solved as `A: Sort(v)` fixes `{α}`, which `A = B` does not mention.
    A solution at a constant's flexible level, or one that mentions a
    local, is undone.
- **Printing imports:** these are ascribed their types:
  - a module definition used bare (`(symm: Equiv(α, β) → Equiv(β, α))`);
  - a coercion applied past its result family (`⇑(conj e) f x`);
  - a coercion nested in another, whose instance hole the reduced type
    no longer mentions.
- **Lean:** a call applied past its parameters whose own call needs its
  type or every argument is written so, then applied (`(@default (α → β))
  x`). The `@` form takes instance holes when an implicit argument is a
  family Lean's unifier would not recover (`@uniqueElim α _ (fun _ =>
  β)`).

## 0.68.0

`strategy induction` on generic mutual theorems. A mutual group whose
theorems share leading variables (`mutual theorem count_copy(α: Type, r:
Rose(α))` and `counts_copies(α: Type, ks: List(Rose(α)))`) can now be
proved by `strategy induction`, not only by `by:` blocks (0.66.0). The
lists example's automated module proves the pair this way: 19 of 19
theorems with Lean, natively and strictly offline.

- **Members:** `strategy induction` and a `by:` block now share one rule
  for which theorems of a group take part: each is about one variable of
  a type of the block, after as many shared variables as the theorem
  proved, of the same types. Two theorems about one type are still an
  error for `strategy induction`. `on` must name the variable after the
  shared ones.
- **Lean:** each `match` arm's hypothesis passes the shared variables on,
  `have ih₁ := counts_copies α ks`, so Lean's structural recursion keeps
  them fixed.
- **Without Lean:** each case is proved by the portfolio under the shared
  variables, then its fields and hypotheses, the block recursor running
  under them as for a `by:` block.

## 0.67.0

Incremental verification. `verify --incremental` (or `build
--incremental`) does not prove a theorem again when an earlier
incremental build verified it and nothing it depends on has changed
since. In an edit-and-verify loop, Lean then elaborates only the proofs
that changed. On an unchanged rerun of the lists example, the four
non-mutual theorems were reused and Lean did not run at all (0 compiled,
1 cached).

- **Keys:** each theorem's key covers three things:
  - its own generated Lean (statement and proof);
  - the keys of the earlier theorems its Lean names, which it may cite, so
    their proofs (and axioms, or failure) count too;
  - its module's base key: the toolchain, the module's Lean with a
    placeholder where each theorem is, every theorem's semantic hash
    (statement) in declaration order, and the imported modules' base keys.

  Editing a proof re-proves that theorem and those citing it. Editing a
  statement or a definition, or moving a theorem, re-proves its module and
  everything downstream.
- **Whole module:** a reused record stands only if Lean ran the whole
  module. With stubs, the module ends with an `#eval` marker, which must be
  reported, and there must be no error outside a declaration. Otherwise
  the stubs fail too, and their entries are dropped.
- **Generation:** a reused theorem is written as an `axiom` of its
  statement, which later proofs cite as before. Its record is the earlier
  one, marked `reused` (*earlier build* in the text report).
- **Axioms:** a theorem citing a reused one finds the stub among its
  `#print axioms`, and is checked against the axioms that theorem was
  verified with instead. `sorryAx` or an undeclared axiom is never hidden.
- **What is never reused:**
  - mutual theorems, since a `mutual` block takes no axioms;
  - failed or open theorems;
  - any theorem of a module that did not compile, or whose import failed.
  - `--certify` ignores the flag, because a certificate needs every proof.
- **Storage:** the cache is `generated/lean/.prooflang-incremental.json`.
  The default `verify` stays a full build.

## 0.66.0

Generic mutual theorems run without Lean. The lists example now proves 17
of 17 theorems natively, with Lean, and offline (15 before). It adds
`count_copy(α: Type, r: Rose(α))` and its sibling, a mutual pair generic
in the labels.

- **Shared variables:** a `mutual theorem` group whose members share
  leading variables (`α: Type`) before the one variable they are about
  is proved by the block recursor under them.
  - **How:** the variables are opened once as locals, and the recursor runs
    at the members' types (`Rose α`, `List (Rose α)`). Each `match` arm of
    a member's `by:` block is a minor premise, closed over the shared
    variables, and the proof is abstracted over them at the end.
  - **Hypotheses:** an arm's call of a sibling is that field's hypothesis
    only when it passes the shared variables on unchanged (`counts_copies α
    ks`). Any other citation of the group (`b ℕ []`) is circular and
    refused, as before.
  - **Membership:** members must agree on the shared variables' types. A
    theorem with other leading variables is left out of the group, as one
    about no type of the block already was.
  - **Before:** such a group needed Lean (`unknown name`).
- **Not changed:** `strategy induction` on a mutual theorem still requires
  one variable alone, and reports an error otherwise.

## 0.65.0

The Lean importer unfolds definitions where Lean does. The round-trip suite
gains `Mathlib.Logic.Equiv.Defs`, with 130 theorems and 14 definitions. In
0.64.0 it imported 56 of those theorems, and Lean verified none of them.
`Mathlib.Logic.Function.Basic` rises to 183 theorems (from 165; its
definitions go from 8 to 7, since `Function.eval`, reducible, is now an
extern that unfolds),
`Mathlib.Order.Monotone.Basic` to 139 (from 123, its order-dual statements)
and `Mathlib.Order.Lattice` to 99 (from 97). Each import is self-checked
and kernel-verified through the generated Lean. In all, the suite covers
1187 theorems across eleven modules.

- **Transparent externs:** `extern RightInverse(…, g: β → α, f: α → β) →
  Prop = Function.RightInverse unfolds to LeftInverse(f, g)` states what
  the Lean constant unfolds to.
  - **Checker:** it unfolds the extern where Lean would, only once
    comparing the terms as they are has failed without solving anything.
    So `Equiv.symm`'s `right_inv` is accepted where a `left_inv` is
    expected.
  - **Lean:** the generated code checks the claim with `rfl`, and a wrong
    body fails the module, as a wrong type does.
  - **Hash:** the body is no part of the extern's identity, so its
    semantic hash leaves the body out.
  - **Grammar:** `unfolds to` is a pair of soft keywords.
- **The importer writes them:**
  - **Small definitions:** an extern of a small definition that statements
    mention gets its exported value as its unfolding, if the value
    converts using only constants the import already has. `OrderDual α` is
    `α`, `LeftInverse g f` is `∀ x, g (f x) = x`.
  - **`abbrev`s:** an `abbrev` of the module (`Equiv.Perm`) is now an extern
    with its unfolding, not a ProofLang definition. Its generated `def`
    hid it from instance search (`DFunLike (Perm α) …` had no instance).
  - **Irreducible definitions** get no unfolding, since Lean does not
    unfold them.
  - **Declaration order:** externs are ordered so each comes after those
    its unfolding mentions. An unfolding that would make an extern depend
    on itself is dropped.
  - **Self-check:** each unfolding is checked to read back as it was
    imported. One that does not is dropped and the extern kept opaque,
    before anything is dropped.
- **Unification:**
  - **Quantifiers:** a `∀` meets a `Π`, as in Lean, where they are one term
    (`LeftInverse(f, g)` unfolds to the one, `ULift.up_down` has the
    other). Quantifiers now also unify part by part.
  - **Coercions' dependent result types:** a metavariable applied to
    distinct parameters is solved as Lean's pattern unification solves it.
    For example `(DFunLikeCoe(e, x): α)` gives `?β x := α`, so `?β := λ x:
    T ↦ α`. Like unfolding, this runs only after the terms failed to unify
    as they are, so what unified before keeps its solution and its hash.
- **Refusals:** found by verifying `Mathlib.Logic.Equiv.Defs`. Before, each
  of these failed the whole module in Lean.
  - **Instances built from the arguments:** an imported definition at an
    instance built from its arguments (`propEquivPUnit`'s `@equivPUnit p
    (uniqueProp h)`) is refused, as an extern there already was.
  - **Classical instances:** an instance argument that is a classical one
    (`Function.extend`'s `dite` at `Classical.propDecidable`) is refused.
    Lean's search, which the generated Lean leaves the instance to, does
    not find it outside `open Classical`. `Function.extend` is then an
    extern, as in 0.64.0.
  - **Lost universe levels:** a theorem whose universe level only constants'
    level arguments mention, which its use may lose, is refused. For
    example `ULift.down_up`, whose statement Lean reduces to `a = a`, losing
    `r`. A ProofLang constant carries no levels.
- **Exporter:** for the constants the requested declarations mention, it
  now exports small definitions' values and their reducibility.

## 0.64.0

The Lean importer reaches Booleans and linear orders. The round-trip suite
gains `Mathlib.Data.Bool.Basic` (64 theorems; 0.63.0 imported 9) and
`Mathlib.Order.Defs.LinearOrder` (73), each self-checked and
kernel-verified through the generated Lean; `Mathlib.Logic.Function.Basic`
rises to 165 (163). In all, the suite covers 1021 theorems across ten
modules.

- **Quoted Lean names:** an extern's Lean name may be a string, `extern
  BoolTrue → Bool = "Bool.true"`, for a name with a part that is no
  ProofLang identifier (`true`, `not`, `and`, `or` are keywords). The
  importer writes the string form exactly when it is needed, and the
  generated Lean uses the name as it is. Before, such a constant had no
  ProofLang spelling, and nothing that used it imported.
- **`autoParam T tac` and `optParam T d`** are `T`, as `outParam T` is
  since 0.61.0: a structure field's tactic or default value (`Equiv.mk`'s
  `left_inv`), with no meaning of its own.
- **Not done** from the plan: structure projections on structures with
  parents, which no module of the suite has needed. Most of
  `Mathlib.Logic.Equiv.Defs` stays refused: its statements use a
  definition at the type it unfolds to (`Function.RightInverse g f` as
  `LeftInverse f g`), and an extern does not unfold.

## 0.63.0

The Lean importer reaches coercions. `Mathlib.Order.Monotone.Basic` now
imports 123 theorems (90 in 0.62.0), its order-dual statements included,
`Mathlib.Logic.Function.Basic` 163 (159) and `Mathlib.Data.Prod.Basic` 41
(35), each self-checked and kernel-verified through the generated Lean.
In all, the round-trip suite covers 882 theorems across eight modules.

- **Applications only their type fixes:** an extern's implicit argument
  that no explicit, non-instance argument mentions is found by Lean's
  instance search (`DFunLike.coe {F α β} [DFunLike F α β] e`, a coercion
  `⇑e`, whose `α` and `β` are `outParam`s) or from the expected type
  (`Function.const β` given `β` alone). ProofLang's elaborator does
  neither, so such an application is printed with its type ascribed,
  `(DFunLikeCoe(e): β → OrderDual(β))`, and unification fixes them; an
  application with only implicit arguments (`OrderDual.toDual {α}`) is
  ascribed too.
  An implicit is fixed when an explicit argument's type mentions it, or a
  fixed implicit's does.
- **In the generated Lean,** such an application of an extern (also one a
  ProofLang source writes) is ascribed its type too, `(Function.const ℕ :
  ℕ → (ℕ → ℕ))`: as ProofLang, Lean could not infer the others, but does
  from the expected type. (Not the `@` form: a hand-written extern need
  not list the constant's binders.)
- **Refused**, as operators are since 0.57.0: an extern at an instance
  argument built from the arguments, or that another instance binder in
  scope may provide at the same class arguments
  (`Preorder.toLE_injective_iff`'s `@Preorder.toLE α a₁ = @Preorder.toLE α
  a₂`, which as ProofLang would say `toLE = toLE`; two `FunLike F α β`
  for a coercion): the same class, a prelude class of the same family
  (an `AddGroup` provides no `Preorder`), or a class outside the prelude
  whose instances are data. A decidability instance, or one of a class
  that is a proposition (`Nonempty α`), is never refused.
- **Not done:** a set at `α` used at `OrderDual(α)` (16 of
  `Mathlib.Order.Monotone.Basic`'s theorems): equal only by unfolding
  `OrderDual`, an opaque extern.

## 0.62.0

The native gaps over nested types. A `match` that does not recurse on a
mutual or nested type, and mutual definitions generic in a nested type's
parameter, are compiled without Lean and link strictly offline. The lists
example grows to 15 obligations (11 in 0.59.0), all verified by Lean,
natively and strictly offline.

- **A `match` that does not recurse** on a mutual or nested type
  (`root(r: Rose(ℕ))`: `node(x, _) ↦ x`; before, a `match` on such a type
  had to be a mutual group): the type's recursor, its own motive `λ t, R`
  and every other `λ _, PUnit` (their minors `PUnit.unit`). Its
  parameters may be the definition's (`top(α: Type, r: Rose(α))`).
  Offline, Lean's compilation (`casesOn` and a matcher) is proved equal by
  the same recursor into `Prop`, each case `Eq.refl`.
- **Mutual definitions generic in the parameters** (`count(α: Type, r:
  Rose(α))` with `counts(α: Type, ks: List(Rose(α)))`): the members share
  their leading parameters (the same, with the same types) before the
  matched value, and are compiled under them, each `λ α x, Rose.rec α …`;
  a call of a member must pass them on unchanged. Offline, the proof that
  Lean's compilation equals the native one is at every `α`.
- **Certificates hold every member of a mutual group:** Lean's
  compilation of one member need not mention the others (`count` by
  `brecOn` without `counts`), and the group links offline all at once.
- **Not yet:** mutual theorems generic in the parameters (`mutual theorem
  count_pos(α: Type, r: Rose(α))`), which still need Lean.

## 0.61.0

The Lean importer reaches monotone functions and pairs. The round-trip
suite gains `Mathlib.Order.Monotone.Basic` (90 theorems; 0.60.0 wrote
nothing for it) and `Mathlib.Data.Prod.Basic` (35), each theorem
self-checked and kernel-verified through the generated Lean. With
`Mathlib.Logic.Function.Basic` at 159 (157), `Mathlib.Order.Basic` at 199
(195) and `Mathlib.Order.Lattice` at 97 (91), the suite covers 839
theorems across eight modules.

- **Set builders print:** Lean's `{x | P}` (`Set.ofPred`) as `{x: T | P}`,
  or `{x ∈ S | P}` with a bounding set. The printer had no spelling for
  them.
- **A declaration with no ProofLang spelling** is dropped on its own in a
  bulk import, with what depends on it, and reported with why; before, one
  such declaration left nothing written. A dependent of a dropped
  declaration (by the self-check too) is now reported as depending on it,
  not with the other's reason.
- **Pairs:** Lean's `Prod α β` is ProofLang's `α × β` (an extern `Prod`
  before, another type), and `Prod.fst p`/`Prod.snd p` print as `p.1`/`p.2`.
  `Prod` not fully applied (`Prod α`) stays the extern.
- **At any universe,** as Lean's: `List` and its constructors (since
  0.59.0 at `Type`), and the pair projections.
- **`outParam T`** (and `semiOutParam T`) is `T`: a mark for instance
  search, with no meaning of its own.
- **`imax` levels that reduce:** `imax u v` is `max u v` when `v` is a
  successor (never zero), and `v` when `u` is zero or `u` is `v` (zero
  when `v` is, as before). Other `imax` levels are still refused.
- **Not done** from the plan: Lean names that need quoting (`Bool.not`).
  No module of the suite refuses a declaration for one; ProofLang would
  need a quoted-name syntax. Still refused: coercions whose types only
  instance search determines (`DFunLike.coe`, the order dual's
  `toDual`/`ofDual`), and what uses them.

## 0.60.0

The Lean importer reaches lattices. The round-trip suite gains
`Mathlib.Order.Lattice`: 91 theorems imported, self-checked, and each
kernel-verified through the generated Lean (0.59.0 imported 13 of them).
`Mathlib.Logic.Function.Basic` rises to 157 theorems (154 before) and 6
definitions, `Mathlib.Logic.Relation` to 167 (163), `Mathlib.Order.Basic`
to 195 (193). In all, the suite covers 702 theorems across six modules.

- **Instances of classes outside the prelude** (`[SemilatticeSup α]`,
  `[Lattice α]`): their class is imported as an `extern class`, in a
  theorem's context and in the quantifiers of its statement (an instance
  whose Lean name is inaccessible, `inst✝`, ends the context), so the
  binder reads back as an instance. Under it, `max` and `min` (Mathlib's
  `⊔` and `⊓`, now `Max.max` and `Min.min`) find it by Lean's search. Before,
  such a binder was a plain `∀`, and the self-check refused the theorem.
  Which classes are `extern class` is settled before any declaration is
  converted (every class some declaration takes as an instance), so it
  does not depend on the order of the module's declarations.
- **An explicit binder of a class** (`(x : LE α)`) is an instance entry, as
  ProofLang reads `x: LE(α)` back (a variable before, whose meaning
  differed); the citation still passes it by name.
- **A theorem named like a prelude constant** keeps its namespace
  (`Monotone.max` → `Monotone_max`): as `max` it shadowed the prelude's
  `max` in its own statement.
- **`Set` and `Finset` at any universe**, as Mathlib's (`Set.{u} (α : Type
  u)`), like the prelude's classes since 0.57.0, and the functions over
  them (`card`, the filter and image of `{x ∈ s | P}` and `{f(x) | x ∈
  s}`, `∑`, `∏`): `Set(α)` at `α: Type(u)` was a type mismatch.
- **Refused**, as the operators are since 0.57.0: `max` or `min` at an
  instance built from the arguments (`Subtype.coe_inf`'s, from its
  hypothesis), or one another binder in scope may provide (a class that
  is a proposition, `Nonempty α`, provides none); any other prelude
  function with a dropped instance, at one built from the arguments,
  except a decidability instance (`Finset.filter`'s `DecidablePred`),
  which means the same whichever is found.
- **Not done** from the plan: structure projections on structures with
  parents; `Mathlib.Order.Lattice` did not need them. Its remaining
  refusals are premises with implicit binders (`Subtype.lattice`'s), an
  order two instances may provide, and the theorems that use them.

## 0.59.0

Nesting through `List`, with parameters. ProofLang's `List` gets its
constructors, `nil` and `cons(head, tail)`, and a nested type may take
parameters: `Rose(α)` with `node(label: α, kids: List(Rose(α)))`. The new
lists example (`example/lean_to_prooflang/lists`) has 11 obligations, all
verified by Lean, natively and strictly offline.

- **`List`'s constructors**, Lean's `List.nil` and `List.cons`: in terms
  (`cons(1, nil)`, the element type inferred), in `match` arms, and as the
  cases of `induction` on a list. `List` is the prelude's first inductive
  type; nothing is generated for it in Lean. A module's own `nil` or
  `cons` (a vector's) still comes first, and in a pattern of any other
  type the names bind variables, as before.
- **Natively**, a `match` on a list is `List.rec`, at its two universes
  (the motive's and the element type's), and `cons(x, xs)` is
  `List.cons.{u} α x xs`. The native tactics' `induction xs with | nil =>
  … | cons x rest ih => …` runs on lists too.
- **Nested types with parameters:** mutual definitions, mutual induction
  and mutual `by:` blocks over `Rose(ℕ)` and `List(Rose(ℕ))` use the block
  recursor at the parameters (`Rose.rec ℕ …`). The block is the one whose
  recursor has a motive for every member's type, so a member over `List`
  or a nested `Seq` is not mistaken for it. Offline, Lean's compilation is
  proved equal to the native one at those parameters.
- **A kernel fix:** a nested block with parameters crashed the native
  build: the nesting rebuilds the block's types, and the parameters were
  bound only at the original first type.
- **The importer** reads Lean's `List.nil` and `List.cons` as the prelude
  constructors.
- **Not yet:** a `match` on a nested type that does not recurse (it needs
  the auxiliary types' motives), and members generic in the parameters
  (`size(α: Type, r: Rose(α))`); both still verify with Lean.

## 0.58.0

Finding a lemma to cite. `prooflang find PATTERN` lists the theorems
whose statement contains the pattern, a ProofLang proposition or term in
which each `_` is a hole: `find '_ ∣ _ * _'`, `find '_ * _ > 0'`.

- **Matched on meaning, not text.** The pattern, a proposition or a term
  (`_ × _`), is elaborated in the scope of the searched modules and
  matched against their elaborated IR, in a theorem's goal or in the type
  of one of its context entries, inside `match` arms too: a bound
  variable's name does not matter, an operator matches at any carrier
  (`_ * _` in a group and in ℕ), and a numeral at any type, with what it
  fixes (`_ ∈ {0, 1}` matches a set of reals). Every `_` is a hole, even
  under a binder named `_`.
- **Each match** comes with its statement as a sequent, its obligation id
  (what `submit` takes), the last build's verdict, where it matched (the
  goal, or which hypothesis, variable or instance), and how to cite it:
  `strategy simplify(using = [M.dvd_mul])` for a project theorem,
  qualified (two imported modules may share a name), which `submit
  --strategy` accepts as given.
- **Several projects** are searched together: one whose scope lacks a name
  the pattern uses is skipped; the pattern fails only when it elaborates in
  none.
- **`--lean MODULE`** searches a Lean module instead (`find '_ < _ → _ ≤ _'
  --lean Mathlib.Order.Basic`), as `import-lean --all` imports it: only
  what the importer can express (and self-checks) is searched; each match
  carries its Lean name, cited as `by: exact <name> …`.
- **`--format json`** is one document for agents, pinned by a golden
  (`test/golden/cli/find.json`).
- Outside a pattern, `_` is a name as before: a project's `a = _` is an
  unknown name, not a hole.

## 0.57.0

The Lean importer reaches order theory. The round-trip suite gains
`Mathlib.Order.Basic`: 193 theorems imported, self-checked, and each
kernel-verified through the generated Lean (0.56.0 imported 33 of them).
`Mathlib.Logic.Function.Basic` rises to 154 (128 before). In all, the
suite covers 602 theorems across five modules.

- **The front end:**
  - **The prelude's classes at any universe.** `Preorder`, `LinearOrder`,
    `Monoid`, … are `(α: Type(u)) → Type(u)`, as Mathlib's are, their `u`
    flexible at each use, like any used constant's; `Type → Type` before,
    so `LinearOrder(β)` at `β: Type(u)` was a type mismatch.
  - **Implicit and instance arguments after the explicit ones** are
    filled, as Lean fills them (an implicit by unification, an instance by
    Lean's instance search): `DecidableLE(α)`, whose `[LE α]` follows `α`,
    is a type.
- **The importer:**
  - **η-expansion binders are named apart** from the variables in scope
    (`λ x' ↦ …` under a theorem's own `x`, which it shadowed).
  - **Refused, with the reason**, three cases where the printed ProofLang
    would mean something else in Lean although its hash matched (the
    self-check compares hashes, which do not record instances):
    - an extern with a premise that has implicit binders (`le : ∀ ⦃x y⦄,
      …`), as a theorem's has been since 0.52.0;
    - an operator two instances in scope may provide (`[Preorder α]
      [PartialOrder α]` for `≤`; a topology, finiteness or decidable
      equality provides none): ProofLang's operators take their instance by
      search, so which one `≤` uses is not stated;
    - an operator (`≤`, `+`, `-x`, `|x|`, `↑n`, `∈`, a numeral) at an
      instance built from the declaration's arguments (`(lift f
      inj).toLT`, or an explicit `(x : LE α)` as in `LE.ext`), which
      instance search does not find. A type family (`β : ι → Type`) and an
      instance binder applied to indices (`inst i`) are not such
      arguments.
- **Not done** from the plan: structure projections on structures with
  parents, non-concrete `imax` levels, and quoted Lean names. None of them
  blocked `Mathlib.Order.Basic`; its remaining refusals are mostly
  instance parameters of classes ProofLang cannot name (`StrongLT`'s).

## 0.56.0

Nested types without Lean. A rose tree (a node's children are a sequence
of trees, `node(label: ℕ, kids: Seq(Rose))`) now has native definitions,
induction and `cases`, and links strictly offline. The new roses example
(`example/lean_to_prooflang/roses`) has 10 obligations, all verified by
Lean, natively and strictly offline.

- **Mutual groups over a nested occurrence.** A `mutual definition` or
  `mutual theorem` may be about `Seq(Rose)`, a nested occurrence of the
  block's type: the group has one member per motive of the type's
  recursor (the block's types, then its nested occurrences).
  - The front end takes a group member's type with parameters (`Seq(Rose)`,
    the parameters closed): its cases are the constructors at them
    (`more(head: Rose, tail: Seq(Rose))`), a field of a type of the block
    or of a nested occurrence having the theorem about it.
  - Without Lean, the definitions compile to the recursor at each
    member's motive (`Rose.rec`, `Rose.rec_1`), and the native build adds
    a nested type's auxiliary recursors. Mutual induction, mutual `by:`
    blocks and `cases` on a nested type use the same motives.
  - Offline, Lean's compilation (`brecOn` through the nesting) is proved
    equal to the native one, all members at once.
- **Not yet:** nesting through ProofLang's `List`, which has no
  constructors to match on; nested types with parameters.

## 0.55.0

Hand-written proofs over mutual types, without Lean. The forests example's
tactic module, whose proofs call each other, is now proved by ProofLang's
kernel: the example has all 16 obligations native (11 in 0.53.0), as
well as with Lean and strictly offline.

- **`match x with | .c names => …`** in a `by:` block, on a project
  inductive type, runs natively as `cases` with those alternatives (a
  mutual type's recursor given `λ _, True` for the block's other types). A
  `match` on anything else goes to the prover, as before.
- **A mutual group of `by:` blocks** (each `match x with` over its
  theorem's variable) is proved by the block recursor: the group's
  statements are its motives, and each constructor case is the arm of its
  theorem's `match` for that constructor, run under the fields as the arm
  names them. In an arm, a call of a theorem of the group on a field
  (`have ih := sizeF_doubleF f`) is that field's induction hypothesis; any
  other mention of a theorem of the group leaves it to Lean, since it
  would cite what is being proved. Lean's code is unchanged (the blocks,
  in their `mutual … end`).

## 0.54.0

Indexed families: the remaining native gaps. A written-out vector, a
`match` at an index of its own (`head` on `Vec(ℕ, n + 1)`) and `cases` at
a numeral index (`v: Vec(ℕ, 1)`) are proved without Lean and link
strictly offline. The families example grows to 15 obligations, all
proved with Lean, without it, and strictly offline.

- **The front end:**
  - **Numerals in unification.** Closed arithmetic at ℕ is its value (`0
    + 1` is `1`: `cons(x, nil)` has the type `Vec(ℕ, 1)`), and a numeral
    against `t + c` unifies `t` with the difference (`?n + 1` against `1`:
    `?n := 0`), as Lean's unifier does.
  - **Numeral defaulting** reaches a type variable a numeral's type was
    unified with (`cons(5, nil)`'s `α`), so a written-out vector's element
    type is ℕ before Lean, and its statement is no longer left with holes.
- **Without Lean:**
  - **A `match` at an index of its own** (one ℕ index, no recursive call)
    compiles to the recursor with the motive `λ k t, k = I → R` at `Eq.refl
    I`. A constructor with no arm, whose index cannot be `I`, is closed by
    `Nat.noConfusion`; a wrong one does not check and is left to Lean.
  - **`cases x with | c names => …` and `cases x`** in the native tactics,
    on a project inductive type, at a numeral index too. A constructor
    whose index cannot be it is no case (`Nat.noConfusion`); `m + c = k`
    fixes the field `m := k − c` (`Nat.add_right_cancel`, then `Eq.rec`).
    The alternative's names go to the explicit fields, as Lean's do.
  - **Linking.** Lean's compilation of such a `match` (a matcher over
    `casesOn`) is proved equal to the native one: the motive carries the
    index equation, the impossible cases by `Nat.noConfusion`, the others
    by injecting `m + 1 = n + 1` (`Nat.succ.inj`) and `Eq.rec`, the cast
    the identity by K.
- **Hashes.** A declaration whose numerals' types were holes before (a
  written-out vector's) now states ℕ, so its hash differs from 0.53.0's.

## 0.53.0

Mutual definitions and theorems. Functions defined together on types
defined together (a tree's size calls its forest's, and back), and
theorems proved together by mutual induction, with Lean and without it.
The new forests example (`example/lean_to_prooflang/forests`) has 16
obligations: all verified by Lean and strictly by `verify --offline`, 11
by ProofLang's kernel without Lean (the automated module's 8 among them).

- **The language:**
  - **`mutual definition` and `mutual theorem`.** A run of either in the
    source is one group: any other declaration, a `proof` included, ends
    it. A group's members may call each other, and each one declares its
    result type. A group is one Lean `mutual … end` block, whose recursion
    Lean checks is structural.
  - **Mutual induction.** `strategy induction(on = t)` on a theorem of a
    group proves each constructor case with, for every field whose type
    another theorem of the group is about, that theorem at the field. In
    Lean it is a `match t with` whose arms state those hypotheses as calls
    (`have ih₁ := sizeF_doubleF children`). A theorem so proved is about
    one variable of a type without parameters or indices, and no two of a
    group are about the same type: both are errors with the reason.
- **Without Lean:**
  - **Mutual definitions** compile to the block recursor, one motive per
    type, a call on a field being its induction hypothesis. Each set of
    members that call each other (`size` and `sizeF`, not `sum` and `sumF`
    written in the same run) is compiled on its own, and must define one
    `f(x: T) → R: match x:` per type of the block, `R` not mentioning `x`.
  - **Mutual induction** is the block recursor into `Prop`, the group's
    statements its motives (`λ _, True` for a type no theorem is about).
    It proves the whole group at once and cites none of it.
  - **Linking.** Lean's compilation of a mutual group (`brecOn` over the
    block) is proved equal to the native one, all members at once, by the
    block recursor. So the forests example verifies strictly offline.
- **Not yet:** a hand-written recursive tactic proof (a `by:` block that
  calls its sibling) runs only in Lean; the native tactics run no
  recursion, nor a tactic `match`. Nested types still have no native
  `match` or induction.
- **Hashes.** A mutual definition group is hashed as one: each member's
  hash depends on every member (a reference to one of them hashed as its
  position), so editing one member changes all of theirs, and renaming
  one changes none.

## 0.52.0

The Lean importer reaches more of Mathlib. The round-trip suite gains
`Mathlib.Logic.Relation`: 163 theorems imported, self-checked, and each
kernel-verified through the generated Lean (0.51.0 imported 139 of them).
`Mathlib.Logic.Function.Basic` now imports 128 theorems (100 before). In
all, the suite covers 383 theorems across four modules.

- **The front end's unifier:**
  - **Pattern unification.** A metavariable applied to distinct bound
    variables (`?φ(x, y)` against `Prop`, `Function.swap`'s dependent
    codomain) is the other side abstracted over them, its λ binders typed
    as those variables (the solved implicit argument is part of the
    elaborated term, and its hash). A solution `λ x, g x` is `g`, as
    first-order unification found before.
  - **Universe-polymorphic constants at another level.** A used constant's
    own universe variables are flexible at its use (`Setoid(α: Sort(u))`
    at `α: Type(v)`), even when Mathlib names the using declaration's alike
    (`u_1`): any level they can be (`max(1, u)` is never `Prop`). Lean
    checks the instantiation; this checker may accept a level mismatch
    Lean rejects (one variable used at two levels), never reject what Lean
    accepts. A declaration whose stored IR would mention such a variable
    (`Id(Setoid)`) is an error.
- **The importer:**
  - **Partially applied relations, connectives, set and arithmetic
    operators** (`@Eq α` in `Subrelation r (@Eq α)`, `And p`) are
    η-expanded to `λ x y ↦ x = y`, each side typed as the operator takes it
    (`HPow.hPow ℝ ℕ ℝ x` is `λ y: ℕ ↦ x ^ y`); not a composition or a
    product.
  - **A Π whose domain is a proposition and whose body is not** (an
    inductive predicate's motive, `(x: α) → q(x) → Prop`) stays a function
    type, not an implication, and a function type prints with its binder
    named unless its domain is plainly a type: `q(x) → Prop` would read
    back as an implication, and `Prop` is no proposition.
  - **Refused, with the reason:**
    - an eliminator (an implicit `motive`: `casesOn`, `recOn`, `below`),
      whose motive the generated Lean does not infer;
    - a theorem with a premise that has implicit binders of its own
      (`head : ∀ {a c}, …`), which ProofLang cannot state and whose
      citation meets Lean's implicit lambdas.

## 0.51.0

Obligations as data, and candidate proofs checked one at a time: what an
agent (or a person) needs to work on what a build left open, without
reading Lean.

- **`prooflang obligations [paths]`** lists the obligations the last build
  did not verify (`--all`: every one). Each entry has:
  - its declaration, module and file;
  - its id (the semantic hash of the goal);
  - its span;
  - its context and goal, printed and as IR;
  - its proof as given;
  - its last verdict, with the reason: the newer of Lean's record and the
    last native build's for this goal, else `unbuilt`; `edited` (with the
    previous verdict) when the source changed since, the id hashing the
    goal alone.

  `--format json` is one document, pinned by
  `test/golden/cli/obligations.json`.
- **`prooflang submit <id|Module.theorem> (--strategy S | --by T)`** checks
  one candidate for one theorem's obligation. The candidate replaces the
  theorem's `proof` block, or is added after the theorem, in a copy of the
  project's sources. The copy is built with Lean, or with `--native`
  without it, and the obligation's verdict is reported (`--format json`
  for agents). Nothing is trusted: only a kernel-checked verdict counts.
  - `--apply` writes a verified candidate into the source file.
  - A `by:` block checked natively is never applied: there, a block the
    tactics do not run goes to the prover, which may prove the statement
    though Lean rejects the block (the JSON says `"tacticsChecked":
    false`).
  - An id several theorems' goals share is refused, their names listed.
  - The copy holds the project's modules, its `prooflang.toml` and its
    `generated/` caches; with Lean, the project's Mathlib is passed on
    (`--lean-packages` too). A candidate that stops the build (one that
    does not parse) is refused with its diagnostics.
- **Native records:** `build --native` and `verify --offline` now save
  their records too, in `.prooflang/verification-native.json`, beside
  Lean's, which they never replace.

## 0.50.0

Mathlib's lemmas in `strategy search`. Before, the search was offered only
the project's own theorems (by the shape of their conclusion), so a goal
that one Mathlib lemma closes (`φ(p) = p - 1` from `Prime(p)`) failed. The
automation benchmark's search module gains three such obligations: Lean
closes 10 of its 11 (7 of 8 before), and the native build all 11.

- **With Lean: the library step.** Once per search, on the goal as stated
  (only `intro`s before it, no `∀` left), the search runs Lean's `exact?`.
  It looks the goal up among every lemma the module imports and closes the
  premises from the hypotheses.
  - It runs after the search has failed, on its own heartbeat budget
    rather than the time limit: within the limit, `exact?` (whose first
    call in a file indexes the imports) took the time a search needed for
    what its other steps find (`gauss_search`, `exists_gt_three` on CI).
    A search that fails therefore takes longer than its limit.
  - What it found is stored for replay as `exact <term>`: the proof term
    printed on one line, β-reduced, its proofs shown (`exact
    Nat.totient_prime hp`, `exact Nat.coprime_comm.mp h`), when that
    elaborates back (a heartbeat failure counts as not), else as
    `exact?`.
  - A find that depends on `sorry` (a project theorem with no proof, which
    Lean adds with `sorryAx`) is no find.
- **Natively: the snapshot's theorems by shape** (`native_library.dart`).
  Each theorem of the native environment is keyed by its conclusion's
  relation and the heads of its two sides (`≥`/`>` as `≤`/`<`, a
  predicate by its first and last arguments, an `↔` by each direction).
  One whose conclusion is variables only (`Nat.Coprime.symm`) is offered
  when the goal's hypotheses have the heads of all its explicit premises,
  and those are ranked first among the 8 tried. Each candidate is
  `apply`d and its premises closed by `assumption` only, so the native
  side finds no more than `exact?` would: the ℝ facts of
  `NativeReal.lean`, which Lean has not, and internal names (`_simp_1`,
  `match_1`), which `exact?` skips, are never offered. The index grows
  with the build: each search indexes the theorems proved since the last,
  so what it is offered does not depend on the native cache.
- **Benchmark:** `totient_prime_search`, `prime_two_le_search` and
  `coprime_symm_search` (none closed by v0.49.0, with Lean or natively).
  The automation benchmark is 44 obligations, all of them proved natively.
- **Not done:** the plan's Euler example rewrite. Its cited steps are
  about its own definitions (`Totient`, `Coprime` by `gcd`), not Mathlib's,
  or need `apply` with a function argument (`Nat.Coprime.prod_left`),
  which `exact?` does not unify.

## 0.49.0

Native proofs over reflexive types, and the native tactics' `induction …
with` on parameterized and indexed types. A new example,
`example/lean_to_prooflang/branching`, has infinitely branching trees (a
node with one child per natural number): all 10 obligations are proved
with Lean and natively (v0.48.0 proved none of them natively), and
`verify --offline` links them strictly.

- **Reflexive types natively:**
  - a `match` on one compiles to its recursor; a recursive call through
    a function field (`double(f(n))` at `lim(f)`) is the field's
    hypothesis applied;
  - induction's hypothesis for a function field is a function too (`∀
    n, P(f(n))`);
  - offline, Lean's compilation of such a definition (`brecOn`) is
    proved equal to the native one, a function field's case by
    `funext`. Lean-made certificates now always carry `congr` and
    `funext`, which those proofs use (a certificate had them only when
    Lean's own proofs did).
- **`induction … with` in the native tactics** on a project type with
  parameters (`Tree(α)`, `Le(a, b)`) or indices (`Vec(α, n)`), as Lean's
  `induction` runs it: the indices must be distinct variables and are
  generalized, the hypotheses depending on the variable or its indices
  are reverted with it, and an implicit field (`cons`'s `{n}`) takes no
  case name (`| cons x xs ih`). The families example's tactic proofs now
  run as written.
- **`simp only [f]` on a recursive definition** folds what its unfolding
  leaves of a recursive call back into `f` (`length(cons(x, xs))` to
  `length(xs) + 1`, not a recursor application), as Lean's equation lemma
  states it, so `rw [ih]` finds it.
- **Prover:**
  - a hypothesis whose definition computes to `False` closes any goal;
  - arithmetic computes a recursor application whose major premise is a
    constructor (`size(succ(succ(x)))` is `size(x) + 2`);
  - an induction case uses its hypothesis by modus ponens whenever the
    motive generalizes a binder (the hypothesis is then an implication).
- **Limits:** a function field whose arguments' types depend on other
  fields, and a reflexive indexed family, are left to Lean; a function
  field with several arguments compiles natively but does not link
  offline. Mutual and nested types still have no native `match` or
  induction: ProofLang has no mutual definitions, and Lean's `induction`
  takes neither kind.

## 0.48.0

Native proofs over indexed families. A new example,
`example/lean_to_prooflang/families`, has vectors that carry their length
in their type and predicates defined by rules: all 10 obligations are
proved with Lean and natively (v0.47.0 proved none of them natively), and
`verify --offline` links them strictly.

- **A `match` on an indexed family compiles natively** to its recursor
  (`length(v: Vec(α, n))`). The motive generalizes the indices, so they
  must be distinct parameters that nothing else depends on, and the
  result type must not depend on them. A constructor's implicit fields
  (`cons`'s `n`) are bound by the recursor's case though the arm does not
  name them, and a recursive call's inferred index is the field's own. In
  a recursive match, an arm that reads the matched value or its indices is
  refused (inside the recursor it would read the top-level value: a
  different function than Lean's).
- **Native induction on indexed families:** on `v: Vec(α, n)` or a
  derivation `h: Le(a, b)`, its indices variables, the motive generalizes
  them, each case takes its constructor's indices and each induction
  hypothesis its field's. A binder before the variable that mentions an
  index and that the goal uses (`w: Vec(α, n)` in `length(w)`) goes into
  the motive too, as Lean's `induction` reverts it. When a binder after
  the variable depends on it, a second attempt generalizes only such
  binders, as Lean's `induction` does, and then uses the induction
  hypothesis by modus ponens.
- **Facts and arithmetic:** a hypothesis whose project definition
  computes to a conjunction gives its two parts (`allBelow(cons(x, xs),
  b)`), once: they are not split again (at a literal argument the
  definition would unfold without end). A definition that computes to a
  literal is that number (`total(nil)`).
- **Offline linking:**
  - a theorem's implicit binders (`{n ∈ ℕ}`, `{h: n > 0}`) stay implicit
    in the native statement and in its conversion back, so it links by
    hash (it did not before, native or Lean-made);
  - Lean's compilation of a definition on an indexed family (`brecOn`) is
    proved equal to the native one with the indices generalized.
- **Fixed:** a recursive `match` on a project inductive type whose arm
  read the matched value itself compiled natively to a different function
  than Lean's; it is refused now, as it was for ℕ. Without a recursive
  call it still compiles (every case then runs at the top, where the two
  agree).
- **Limits:** a written-out vector (`cons(5, nil)`) leaves its implicit
  lengths to Lean's inference, so the statement goes to Lean (the reason
  says so); the native tactics do not run `induction … with` on an
  indexed family (the prover proves such a statement instead); mutual
  and nested types have no native `match` or induction yet.

## 0.47.0

Faster repeated native builds.

- **A native proof cache.** `build --native` keeps its proofs, and its
  verdicts on what needs Lean, in `generated/native-cache/`, and the next
  build reuses them: each cached proof is checked by the kernel again,
  against the statement as elaborated now, and one it rejects is proved
  again. An entry is keyed by the ProofLang version, the snapshot's digest,
  the declaration, its module's generated Lean (which holds every proof
  plan) and its statement's term. Nothing in it is trusted: a tampered
  proof fails the kernel, a damaged entry reads as missing, and a cached
  failure only says "needs Lean". A failure is reused only when every
  module's text and the native prover's own sources are as they were (a
  lemma proved since in another module, or a prover changed within a
  version, tries it again); a proof needs neither, the kernel checking it.
  `--explain` proves the failures again for their reasons; `--no-cache`
  neither reads nor writes it. The summary line counts what came from it
  (`…, 41 from the cache`).
- **`PLTERM 1` terms:** a certificate's name, level and term records for
  one term (`writeTerm`, `readTerm`), with no declaration: the cache's
  format.
- **`--explain` names the slowest obligations** of a native build, with
  their times: those the prover worked on, not the cache's answers.
- **What it saves, and what it does not.** On the sequences example a
  second build takes 6.1 s instead of 8.2 s, on the automation example 5.8
  s instead of 6.6 s: the proving. The rest is the snapshot's kernel check
  (about 4 s for the Mathlib snapshot), which every build repeats, since
  nothing is assumed. For that reason the plan's parallel proving of
  modules was left out: each module needs the earlier ones' kernel
  environment, so each isolate would check the snapshot again, more than
  the proving it would share out.

## 0.46.0

A new example, `example/lean_to_prooflang/series`, covers series over ℝ:
Mathlib's `Finset.sum` over `range(n)`, a telescoping sum, the geometric
sum in closed form, `∑ 1/((k+1)(k+2)) = 1 − 1/(n+1)` and its limit 1,
increasing partial sums, and the comparison test's bound. All 11
obligations are proved with Lean and natively, and `verify --offline`
links them. What it took:

- **Finite sums at ℝ in the snapshot:** `Finset.sum_range_succ`,
  `sum_range_zero`, `sum_le_sum` and `sum_nonneg` at ℝ, as
  `ProofLang.Native.Real.Finset.…`: `rw [Finset.sum_range_succ]` finds them
  under Mathlib's name (the generic ones need an instance search).
- **A sum's equations for the native closers:** a sum over `range 0` is
  0, one over `range (m + 1)` (or `Nat.succ m`) the one over `range m` and
  `f(m)`: facts of `linarith`, and values the ring closer substitutes (a
  `simp` base case `(1 − r) · ∑ k < 0, rᵏ = 1 − r⁰`, a step's split).
- **Casts compared as the naturals**, natively: `(N : ℝ) ≤ n` from `n ≥
  N` (`Nat.cast_le`), as `exact_mod_cast` has it.
- **`apply`'s premises β-reduced**, natively: `?a := λ k, a(k)` left `(λ
  k, a(k)) k ≤ …` in a premise, which the prover's closers did not match
  to a hypothesis, so `strategy search` found no proof by such a lemma.
- **In Lean, a goal with a sum** gets `simp only [Finset.sum_range_succ,
  Finset.sum_range_zero] at *` then `ring` or `linarith`, before
  `field_simp`, in `strategy automatic`'s portfolio.

## 0.45.0

Bounded sequences. The sequences example now proves that a Cauchy
sequence is bounded, by the largest of its first terms, and so is a
convergent one: 15 obligations, all with Lean and natively. The largest
term is a recursive definition with `max`, as the other examples define
their sums (the plan's `Finset.sup'` was not needed). What the native
prover lacked for it:

- **`max(a, b)` at ℝ for `linarith`:** at least both (`le_max_left`,
  `le_max_right`). When `maxAbs(u, m + 1)` and `max(maxAbs(u, m), |u(m)|)`
  are one atom (definitionally equal), the `max` form is kept, as its
  facts are read off its head.
- **Negated comparisons over ℕ as facts:** `¬ a < b` is `b ≤ a`, `¬ a ≤
  b` is `b < a` (and `≥`, `>`), as `omega` reads them: the `by_cases h : n
  < N` branch gives `n ≥ N`.
- **Any goal from contradictory ℕ hypotheses**, near the top of the
  closers, as `omega` closes one; one fact is enough (`k < 0`).
- **`a < b ∨ a = b` over ℕ** from `a ≤ b` (`Nat.lt_or_eq_of_le`): a case
  split's disjunction `k < m ∨ k = m` from `k < m + 1`.
- **A variable replaced by its equation** in the goal (`k = m`), then
  closed, as `subst` then a closer: at the top, the latest two equations.
- **First-order unification:** `?u ?k` against `u b` assigns `?u := u`
  and `?k := b`, as Lean's unifier approximates. Before, `apply` (and
  `strategy search`) found `|u(k)| ≤ maxAbs(u, n)` only when unfolding
  happened to fix `?u` first, which hung on the order the statement
  declared its variables in.
- **ℝ lemmas named like ℕ ones** in the snapshot's
  `ProofLang.Native.Real.atReal` (`le_max_left`, `le_max_right`), which the
  native tactics search too; `Nat.lt_succ_iff_lt_or_eq` in the snapshot.

## 0.44.0

More of Lean's tactic language runs natively, enough for the last
Lean-only proof among the examples: `√2` as a supremum. The completeness
example is now proved without Lean in full (16 of 16).

- **`x ∈ s` and `x ∉ s`** in tactic terms, for `s` a `Set α`, elaborated
  as Lean does (`@Membership.mem α (Set α) (Set.instMembership α) s x`).
  With them, `show 0 * 0 < 2` restates `0 ∈ Below2`: `show` unifies up to
  definitional equality, through the definition and set-builder
  membership, and the kernel checks the proof by conversion.
- **`change T` and `change T at h`:** `change T` is `show T`; `at h`
  retypes the hypothesis in place when the types are definitionally equal.
- **Bounded binders:** `∀ x ∈ s, p` is `∀ x, x ∈ s → p`, and `∃ x ∈ s, p`
  is `∃ x, x ∈ s ∧ p`, as Lean expands them.
- **`sSup` and `sInf`** in tactic terms name `SupSet.sSup` and
  `InfSet.sInf`, which Mathlib exports to the root.
- **`push_neg`** at the goal or `at h`: `simp only` with Mathlib's
  `push_neg` rules (`¬(p → q)` to `p ∧ ¬q`, checked before `¬∀` as Mathlib
  does; `¬∀` to `∃¬`, `¬∃` to `∀¬`, `¬(p ∧ q)` to `p → ¬q`, `¬(p ∨ q)`,
  `¬¬p`, `¬ a ≠ b`, and `¬ a ≤ b`, `<`, `≥`, `>` at ℕ and ℝ), two passes
  for the negations a rule brings in. Its rules match syntactically, as
  `simp` matches at reducible transparency: on ℕ, `¬ 3 < n` unfolds to `¬
  3 + 1 ≤ n`, which `Nat.not_le` would otherwise take. It closes only a
  goal it made `True`, not one that became `a = a`, as Lean's does.
- **`simp only` rewrites under a binder by congruence:** a rule whose
  instance mentions the bound variable (`∃ n, ¬ f n ≤ 3`) rewrites the
  binder's body at a fresh, inaccessible local and closes it again,
  through `forall_congr`, or `funext` and `congrArg` (`Exists`), and any
  propositional argument of an application (`¬`, either side of `∧`, `∨`,
  `↔`). Only propositions are opened. `rw` does not, as Lean's cannot
  abstract such an instance. Before, only closed instances under a binder
  and rules about a function (`prime_iff`) were rewritten there.
- **`set x := e with h`** (and `set x : T := e`): a new variable for `e`,
  the goal's occurrences replaced, and `h : x = e`. Lean makes `x` a
  `let`, definitionally `e`; here it is bound, with its equation, and the
  hypotheses keep `e`. So a proof that needs `x` to unfold fails natively
  and is left to Lean, never the other way.
- New snapshot roots: `Nat.not_le`, `Nat.not_lt`, `Classical.not_not`,
  `forall_congr`, and the helpers `not_le_iff`, `not_lt_iff`,
  `not_ge_iff`, `not_gt_iff` (ℝ), `nat_not_ge`, `nat_not_gt` and
  `not_ne_iff`.

## 0.43.0

Comparisons with quotients, natively and in Lean. 0.39.0 cleared
denominators from equations only; inequalities now get the same treatment
when each denominator's sign is known.

- **Natively, a comparison with quotients** `a < b` (`≤`; `>`, `≥` read
  flipped) is multiplied out by its denominators' product `D`: `D · a − D ·
  b` is a quotient-free `Q` up to multiples of `dⱼ · dⱼ⁻¹ − 1`, and `a <
  b` follows from `Q < 0` when `D > 0` or from `Q > 0` when `D < 0`, by
  linear arithmetic over the hypotheses. A denominator's sign comes from
  linear arithmetic, or from its factors' (`x / (a · b)` for `a > 0`, `b <
  0`). Nested quotients (`x / a / b`) and several of them (`x / a + y /
  b`) are cleared together. An unknown sign is refused. Its `linarith`
  calls get the goal's hypotheses and fresh caches, so the atoms' facts
  (`rⁿ ≥ 0`, `√t`, the supremum's) apply. New snapshot helpers
  `cleared_*`, `sign_mul_*` and `cleared_transport_*`.
- **In Lean, the same comparisons:** `div_lt_iff_of_neg` and its three
  siblings join the quotient goal's rewrites, and one more alternative
  clears up to three quotients in turn, each sign by `nlinarith` (`a · b <
  0` for `a > 0 > b`), the atoms' facts before its `linarith`.
- **In Lean, a hypothesis with a quotient** (`x / d < e`, `d > 0`, goal `x
  < e · d`) is multiplied out at the hypothesis then `linarith`, one
  alternative per such hypothesis (at most 4), before `field_simp`.
- **The inequalities example** gets five comparisons with quotients, proved
  with Lean and natively alike (31 obligations).

## 0.42.0

A new example, `example/lean_to_prooflang/sequences`, covers Cauchy
sequences and the geometric series. A convergent sequence is Cauchy, a
Cauchy sequence is bounded from some index on, and the geometric series
converges to `1 / (1 − r)` for `0 ≤ r < 1`, through the closed form of its
partial sums and `rⁿ → 0`. All 9 obligations are proved with Lean and
natively, and `verify --offline` links them. The example was written to
test 0.38.0 to 0.41.0 together, and what it found missing is in this
release.

- **Natively, an atom's value substituted:** from equation hypotheses `a
  = v` (`a` any atom, `geomSum(r, 0) = 0`, a variable too), `L − R = Σ
  cⱼ · (aⱼ − vⱼ)` is a ring identity, the cofactors found by dividing out
  each `aⱼ − vⱼ`. What Lean's `simp_all` or `rw` then `ring` do, through a
  product or a power of the atom. The equations are substituted in rounds,
  so their order does not matter (`f(x) = g(x)` after `g(x) = c`).
- **`xⁿ ≥ 0`** (`n` symbolic, or a numeral past the ring's expansion,
  12) when `0 ≤ x` by linear arithmetic over the hypotheses: natively for
  `linarith` (each base once per call), and in Lean as `pow_nonneg` in the
  same alternative as the supremum's and `√t`'s facts.
- **Natively, a λ applied** (`(λ n ↦ geomSum(r, n))(n)`), as the steps
  leave a sequence given as a function after `intro n`.
- **In Lean, a goal with a quotient** gets `field_simp; linarith`, and
  `rw [div_lt_iff₀ …]` (`div_le_iff₀`, `lt_div_iff₀`, `le_div_iff₀`) then
  `linarith`, `>` and `≥` turned into `<` and `≤` first, last in
  `strategy automatic`'s portfolio but for `decide`.
- **New native ℝ helpers:** `exists_pow_lt_of_lt_one`,
  `pow_le_pow_of_le_one`, `pow_nonneg`, `abs_of_nonneg`, `abs_div`,
  `abs_neg`, `pow_zero`, `mul_add`, `sub_eq_zero_of_eq'`. Regenerated.
- **CI** certifies the new example and verifies it offline.
- **Tests:** the example (with Lean, its baseline, natively), the
  substitutions and their refusal, `xⁿ ≥ 0`, and the quotient
  alternatives.

## 0.41.0

More of the reals' completeness: the infimum, the supremum of a sequence,
and `√2` as the least upper bound of the reals whose square is below 2.
The completeness example has 16 obligations: all are proved with Lean, and
all but `√2` also natively (its tactic proof's `show` goes through a set's
definition, which the native tactics do not unfold).

- **Polymorphic externs at ℝ:** `sInf` (`@InfSet.sInf ℝ
  Real.instInfSet`) and `iSup` for a sequence (`@iSup ℝ ℕ
  Real.instSupSet`), as `sSup` since 0.36.0. Each compiles natively to its
  snapshot instance, links offline at exactly those implicit arguments, and
  is refused at another type.
- **`strategy automatic` knows the infimum:** `Inf(S) ≤ x` from `x ∈ S`
  and a lower bound, and `b ≤ Inf(S)` from a lower bound `b` of a
  nonempty `S` (`csInf_le`, `le_csInf`), natively and in Lean, as the
  supremum's since 0.38.0.
- **And `√t`:** `√t ≥ 0`, and `√t · √t = t` when `0 ≤ t`: a numeral by
  itself (`norm_num` in Lean), else from the hypotheses (the negated goal
  left out, as Lean's `linarith` sees them; `positivity` or `linarith` in
  Lean). In Lean these and the supremum's and infimum's facts come in one
  portfolio alternative, before one `linarith`, as the native one has
  them together. Hypotheses that mention a set only through `Sup(S)` or
  `Inf(S)` give neither's facts.
- **The example:** `inf_bounds`, `inf_greatest`, `value_le_supseq` (`u(n)
  ≤ ⨆ u` for bounded `u`), `supseq_values` (`⨆ u = Sup(Values(u))` by
  definition), `sqrt_two_sup`, and an automated `inf_between`.
- **New native helpers:** `csInf_le`, `le_csInf`, `le_ciSup`, `ciSup_le`,
  `sqrt_nonneg'`, `mul_self_sqrt'`, `lt_of_not_ge`, and the `extern.sInf`,
  `extern.iSup` instances; `Real.sqrt_pos` and `Real.mul_self_sqrt` in
  the snapshot. Regenerated.
- **Tests:** the infimum and `√` facts natively and in the generated
  Lean, an `iSup` extern refused at another type, and the example.

## 0.40.0

`strategy search` is faster in a large context. At each state it tries
cheap tactics first, then `apply` with each offered lemma (best first),
then the rewrites, and the expensive tactics (`simp`, `simp_all`,
`ring_nf`, `nlinarith`, `aesop`) last, each on a fifth of the former
budget below the first state (the full one there, so a one-step `aesop`
proof is found as before). Before, the expensive ones came first, and in a
context of a dozen
hypotheses they spent the search's 30 s on its first state. The
derivatives example's product rule now runs its `strategy search` where
the proof needs it, after `intro ε` and five claims; 0.35.0 had to move it
first, and a fresh `verify` of the example takes 24 s instead of 37 s.

- **The lemma offers** list the lemmas that conclude the goal's shape
  first (ranked by how many of their premises the hypotheses give, as
  before), then the rewrite rules and the goal's definitions. The native
  search tries them in that order too.
- **The search's steps** at each state: cheap tactics, `intro` and
  `induction` on the goal, `apply L <;> assumption` and then `apply L` for
  each lemma (the first closes the premises the hypotheses give, and
  assigns what only they fix: the product rule's search is now that one
  step), `rw [L]` and `simp only [L]`; then `simp_all [L, …]` and the expensive tactics, each on
  8 000 000 heartbeats instead of 40 000 000 below the first state.
- **Tests:** the lemma order and the search's step order and budgets. The
  derivatives example's Lean test, which CI runs with no stored scripts,
  now covers the product rule's search in its large context.
- **Docs:** `doc/proof_engine.md` describes the new order and budgets.

## 0.39.0

The native prover proves field identities over ℝ: any equation with
quotients whose denominators are known nonzero, what Lean's `field_simp`
then `ring` do. Before, only an equation with a quotient as one whole side
(`n / d = r`) was cleared natively. So `x / a + x / b = x · (a + b) / (a ·
b)`, the product rule's split of the difference quotient, nested quotients
(`ε / 3 / a · a = ε / 3`), and `field_simp; ring` blocks of that kind are
now proved without Lean.

- **How:** each `p / d` is read as `p · d⁻¹` with `w = d⁻¹` an atom. With
  `D` the product of the denominators, `D · L = D · R + Σ cⱼ · (dⱼ · wⱼ −
  1)` is a ring identity for cofactors found by cancelling each `dⱼ · wⱼ`.
  The kernel checks it by `ring_eq`, then `L = R` follows from `D ≠ 0` and
  each `dⱼ · dⱼ⁻¹ − 1 = 0`.
- **Denominators** are nonzero by a hypothesis `d ≠ 0`, by `0 < d` or `d
  < 0` from linear arithmetic (constants need none), or as a product or
  power of such. Only those left after the cancellation must be: an
  inverse that cancels out of the equation (`x / y − x / y`) needs
  nothing. The polynomial check runs first, so an equation that is no
  field identity costs no proof search.
- **Refused:** an equation that is no field identity, and one with a
  denominator not known nonzero (`x / y · y = x` is false at `y = 0`).
- **New native ℝ helpers:** `field_cancel`, `field_mul_inv_sub`,
  `field_term_zero` and its negative, `field_mul_ne_zero`,
  `field_pow_ne_zero`, `field_ne_of_pos` and `field_ne_of_neg`. The
  snapshot is regenerated.
- **Tests:** identities with constant, nested, product, power and negative
  denominators, a squared inverse, an inverse that cancels out, and the
  refusals.

## 0.38.0

`strategy automatic` knows the supremum. On a goal or hypotheses that
mention `Sup(S)` (an extern of `sSup`), it takes `x ≤ Sup(S)` from `x ∈ S`
and a bound, and `Sup(S) ≤ b` from a bound `b` of a nonempty `S`, then
does linear arithmetic. The completeness example's automated module no
longer cites the supremum's lemmas: both halves of `sup_between`, and the
monotone sequence's `u(n) ≤ Sup(Values(u))`, are now automatic.

- **Natively**, these are facts `linarith` adds for each `sSup S` atom,
  from the hypotheses that mention `S`: `le_csSup hb hx` for each
  membership `hx` and each other `hb`, and `csSup_le hne hub` for each two
  others and each real argument of `hub`. Each is kept only if the kernel
  accepts it, so the project's `BoundedAbove(S)` and `UpperBound(S, b)`
  count through their definitions.
- **In Lean**, a new portfolio alternative tries each such candidate
  (`(try have := le_csSup hb hx)`), then `linarith`, after splitting a
  bound on `|t|`.
- **Tests:** native end to end (with an unbounded set getting nothing),
  the generated alternative, and the example at 10/10 with Lean, natively
  and offline.

## 0.37.0

ProofLang says why a proof failed. A structured proof's failure names the
claim or closing step at fault, with its statement. With `--explain` it
also shows the goal and context there, and what was tried. Before, a
failure said "no native proof found", and a Lean error in a claim was
reported at its theorem.

- **Natively**, a failure is located at the innermost claim, `obtain` or
  closing step that failed: `claim two (b < a): no native proof found`.
  The claims are proved in source order before the closing step, so the
  first failing step is the one named, as with Lean. A claim's own closing
  step is named by the claim: `claim outer, the closing step (…)`.
- **`build --native --explain`** prints, for each failure (`explain X —
  …`), at that step:
  - the goal, with its hypotheses (`goal: a: ℕ, b: ℕ, h: a ≤ b ⊢ b < a`);
  - each of the prover's strategies and how it ended;
  - the lemmas `strategy search` applied or skipped (and why), the
    rewrites tried by hypotheses, and the class portfolio.
  The native manifest records the located reason only, with or without
  `--explain`.
- **With Lean**, an error inside a claim is reported at the claim (a new
  source-map kind, `claim`, with a label), and named by it: `Lean, at
  claim b₁: …`. An error on an alternative of a `strategy automatic`
  portfolio (a claim's, a closing step's, a theorem's) reads `` `strategy
  automatic` did not close it (11 alternatives; the last, `field_simp`:
  …) ``, not the misleading "`field_simp` made no progress". When an
  earlier alternative escaped `first` (a heartbeat timeout), it says that
  one stopped the portfolio.
- **`verify --explain`** lists the alternatives Lean ran, in order up to
  the one reported, as the diagnostic's hints; the goal Lean reports stays
  in the first hint.
- **Golden tests** of the native explanations
  (`test/golden/explain/*.explain.txt`, regenerated with
  `UPDATE_GOLDENS=1`), and of the Lean mapping and messages.

## 0.36.0

A new example, `example/lean_to_prooflang/completeness`, covers the
completeness of the reals. The supremum bounds a set, is its least bound,
and has elements just below it, and a monotone bounded sequence converges
to the supremum of its values. Mathlib's `sSup` is named by an extern.
All 10 obligations are proved with Lean and natively, and `verify
--offline` links them to their ProofLang statements.

- **Polymorphic constants ProofLang knows at one type**
  (`native_externs.dart`): `sSup` at ℝ, as `@SupSet.sSup ℝ
  Real.instSupSet`. One table says it for both of the following.
- **Natively, an extern of one** declared at that type (`Set(ℝ) → ℝ`)
  compiles to the native snapshot's instance: `ProofLang.Native.Real.extern
  .sSup := @SupSet.sSup ℝ _`, whose value must be that term. At another
  type, or for any other constant with universe parameters or implicit or
  instance arguments, the extern is refused, with that reason. Before,
  `sSup` was "not in the native snapshot" (it is an export of
  `SupSet.sSup`). A constant with implicit arguments but no universes used
  to compile, ill-typed, and fail the kernel.
- **Offline linking** reads `@SupSet.sSup ℝ Real.instSupSet S` back as the
  extern `Sup(S)`, so the statements' hashes match. The implicit arguments
  must be exactly those: a certificate with another instance states
  something else, and does not link. With two such externs in a project,
  neither links (a certified term could be either's). Its meaning is
  checked against Mathlib's pins.
- **New native ℝ helpers:** `le_csSup`, `csSup_le`,
  `exists_lt_of_lt_csSup` and `sub_lt_self`; the snapshot is regenerated.
- **CI** certifies the new example and verifies it offline.
- **Tests:** the example with Lean, its baseline, natively, and a
  polymorphic extern without an instance.

## 0.35.0

The derivatives example has the product rule, the chain rule with an
affine inner function, continuity, and a bound near `a`. All 19
obligations are proved with Lean and natively; v0.34.0 had 14. The
automated module proves continuity and the product rule with structured
steps, and no longer cites the triangle inequality.

- **Native `linarith` in large contexts** (the product rule's last step
  has thirty facts):
  - `|p + q| ≤ |p| + |q|` of each `|p + q|` atom, so a sum of bounded
    terms is bounded with no `abs_add_le` cited.
  - The atoms of the negated goal and the latest facts are read first,
    within the 24 atoms whose facts `linarith` adds. A quotient by a
    constant (`ε / 3`) is cancelled past that limit too.
  - `nlinarith` ranks the facts to multiply by the goal's atoms they
    share, less those they bring.
  - The facts alone are tried before the atoms' facts are added. A fact
    too large to read as a polynomial is left out, not the certificate.
  - Atoms are compared argument by argument under the same head (`|A·B|`
    and `|C·D|`), and distinct ring operations below an atom are not sent
    to the kernel. The product rule's `linarith` went from 151 s (and a
    failure) to 7 s.
  - An equation's two facts are not both used with the same weight, since
    together they cancel.
- **Lean's `|·|` hints** list the goal's terms first, then the latest
  hypotheses', 12 at most (8, in context order, before). `|p · q|` brings
  `abs_mul p q`, and `|p + q|` brings `abs_add_le p q`.
- **`strategy search` applying a lemma natively** unifies the premises
  that mention its open arguments with the hypotheses first. After `apply
  deriv_continuous`, `HasDerivative(g, ?d, a)` fixes `?d` from `hg`.
  Before, the prover filled `?d : ℝ` with the first real at hand.
- **A theorem restating an earlier one, with steps,** cites it natively
  over its own context. It was applied to the steps' locals too, and the
  kernel rejected the proof.
- **Native `apply` and `exact`** postpone a numeral argument whose type
  is still open (`min 1 (ε / …)`), so a later argument fixes it at ℝ
  rather than ℕ.
- **New native ℝ helpers** for the tactic proofs: `div_mul_cancel₀`,
  `one_pos`, `abs_nonneg`, `abs_sub_le'`, `mul_le_mul_of_nonneg_left`,
  `mul_lt_mul_of_pos_left`/`right`, `mul_div_assoc'`, `mul_div_mul_left`
  and `mul_sub`.
- **Tests** for each of the above, natively and in the generated Lean.

## 0.34.0

ProofLang has structural induction on user-defined types. A new example,
`example/lean_to_prooflang/trees`, proves six theorems about binary trees
(leaves and size, mirroring) and lists of naturals (length, appending).
Each is proved twice, by Lean tactic blocks and by `induction t` steps,
and all 12 obligations are proved with Lean and natively. v0.33.0 proved 4
of the 6 tactic proofs natively, and the automated module did not compile.

- **`induction t`** on a variable of a project inductive type, without
  parameters or indices: one block per constructor, in the type's order,
  `leaf:` or `node(l, r), ihl, ihr:`, with an induction hypothesis per
  recursive field.
  - The cases must match the constructors, their fields and recursive
    fields. A mismatch is an error that says what was expected.
  - `t` is not nameable in the cases, and no hypothesis may mention it.
  - A type with constructors `zero` and `succ(n)` takes `zero:` with
    `succ(k), ih:` or with ℕ's `succ k, ih:`: both are its constructors'
    cases.
  - A field that holds the type other than directly (`f: ℕ → T`) is
    refused, as mutual types are.
  - Lean: `induction t with | leaf => … | node l r ihl ihr => …`.
  - Natively: `T.rec`, each minor premise taking the fields, then the
    hypotheses.
  - `IrStructuralInductionProof` (JSON kind `structuralInduction`) and
    `StructuralInductionPlan`.
- **Native tactics:** `induction xs with` on a project inductive type, by
  its recursor. The cases are matched to the constructors in order: the
  recursor's minor premises are not named after them.
  - Only the project's own types: Lean's `induction` takes a type's
    `@[induction_eliminator]` (Mathlib's for ℤ), whose cases differ.
  - One alternative per constructor. An unknown or repeated one is
    refused, as Lean refuses it.
  - A case with fewer names than binders (`| node l r =>`) leaves the
    rest unnamed. Before, the reverted hypotheses took the names meant for
    the binders, under the wrong types.

## 0.33.0

ProofLang has case analysis on a number's shape: `cases n:`, with a block
for `0:`, …, `c − 1:` and one for `k + c:`. The recursion example's
structured proofs use it, `fib_pos` going from 20 lines to 13 and
`fib_lt` from 24 to 13. The example adds `odd_part`: every `n ≥ 1` is
`2ᵏ · m` with `m` odd. All 10 obligations are proved with Lean and
natively.

- **`cases n:`:** a closing step on a variable `n` of ℕ in context.
  - Each block proves the goal at its shape. The hypotheses that mention
    `n` come again at that shape, under their names, and `n` is not
    nameable in the blocks.
  - Lean: `revert` the hypotheses, `match n with | 0 => … | k + c => …`,
    then `intro` them in each case.
  - Natively: `Nat.rec` nested `c` deep, each with its hypothesis unused.
  - A goal that casts `n` to another number type is refused (`induction`
    handles it).
  - Nested in a case: a `cases m:` or `induction m strong` reverts only
    what Lean still has, not the hypotheses the enclosing `cases` replaced.
    `cases n:` on the variable an enclosing case analysis replaced is an
    error. Natively, a strong induction under a replaced hypothesis on its
    variable needs Lean.
  - `IrShapeCasesProof` (JSON kind `shapeCases`) and `ShapeCasesPlan`.
- **ℕ, natively:**
  - `/` and `%` with their facts, `b · (a / b) + a % b = a` and `a % b <
    b` for a positive numeral `b`, as over ℤ since 0.30.0.
  - `L ≤ R` by contradiction: with `R < L` among the facts, `1 ≤ 0` by the
    simplex. Over ℕ the negation is tight, so `n / 2 ≥ 1` follows from `n
    ≥ 1` and `n % 2 = 0`, which needs the integers.
  - The case split on a term's values also uses the facts of `/` and `%`
    for its bounds.
  - An `∃` goal tries the hypotheses that conclude it (a strong
    induction's `ih`) before small witnesses. `∃ k, m` nests that search
    17 × 17 deep, which took `odd_part` to 160 seconds and 7 GB; it now
    takes 16 seconds.
- **Native tactics:** `match n with` on a natural number, with the cases
  `0`, …, `k + c`. The hypotheses that mention `n` are reverted and
  introduced again. Any other `match` goes to the prover, as before.
- **`strategy automatic` in Lean:** `decide` last, for a goal that
  mentions no variable (`fib(1) < 2^1`). It comes after every other
  alternative, `field_simp` and `subst_vars` included, because evaluating
  a large number can run out of heartbeats, which `first` does not catch.
- **The snapshot** adds `Nat.div_add_mod`, `Nat.div_lt_self`,
  `Nat.div_pos`, `Nat.le_of_not_lt` and `Nat.mod_two_eq_zero_or_one`.

## 0.32.0

ProofLang has strong induction. A new example,
`example/lean_to_prooflang/recursion`, proves that `fib(n) ≥ 1` for `n ≥
1`, `fib(n) < 2ⁿ` (the hypothesis at `n − 2` and `n − 1`), the sum of the
Fibonacci numbers, and that every `m ≥ 2` has a prime factor, without
Mathlib's lemma. Each theorem has a Lean tactic version and a
structured-steps version. All 8 obligations are proved with Lean and
natively. v0.31.0 proved 1 of the tactic module's 4 natively (it could
not compile `fib`), and the automated module did not parse.

- **`induction n strong, ih:`:** a closing step with one block, `ih: ∀ k ∈
  ℕ: k < n → G(k)` in context.
  - A hypothesis that mentions `n` is generalized, as Lean's `induction`
    does: it stays in context, and `ih` asks it of each `k`.
  - Lean: `induction n using Nat.strongRecOn with | ind n ih => …`.
  - Natively: `Nat.strongRecOn`, its motive the goal and the generalized
    hypotheses as functions of `n`.
  - `IrStrongInductionProof` (JSON kind `strongInduction`) and
    `StrongInductionPlan`.
- **Course-of-values definitions natively:** a `match` on ℕ with arms `0`,
  …, `c − 1` and `k + c` (up to 4) compiles natively, by `Nat.rec` over a
  window of `c` values. So `fib(k + 2) = fib(k) + fib(k + 1)` holds by
  unfolding. Offline verification links Lean's compilation to it by a
  proof over the windows.
- **ℕ, natively:**
  - Linear arithmetic combines any number of facts. When one or two do not
    suffice, the exact simplex finds natural coefficients. A fractional
    solution is scaled by its common denominator, which then cancels
    (`Nat.le_of_mul_le_mul_left`).
  - `a − b + b = a` where `b ≤ a` follows (`Nat.sub_add_cancel`), as
    `omega` has it.
  - `a ≠ b` hypotheses split into `a < b` and `a > b` (at most two).
  - A disjunction `t = c₀ ∨ … ∨ t = cₙ` of consecutive numerals holds case
    by case from bounds on `t`, as over ℤ since 0.30.0.
  - `a < b ∨ a ≥ b` by `Nat.lt_or_ge`, and `P ∨ ¬P` by `Classical.em`.
  - `b^(x + c)` is `b^c · b^x` (up to `c = 16`), for the ring and the
    linear closers.
  - A variable replaced by its equation may leave an identity by
    unfolding (`fib(0) = 0` once `n = 0`).
- **ℝ, natively:** the ring rewrites `x^(k + 1)` to `x^k · x` by Mathlib's
  `pow_succ`, as ℤ's does since 0.31.0. The sums example drops two
  `power` claims, and Bernoulli's is proved by `strategy automatic`.
- **Native tactics:** `obtain p : T := t` (the term at `T`), projections
  in a chain (`hd.2.1`), and an ascription inside an ascription cast whole
  (`((k + 1 : ℕ) : ℝ)`).
- **`strategy automatic` in Lean:** `exact Classical.em _` first, for a
  goal `P ∨ ¬P` only.
- **The snapshot** adds `Nat.strongRecOn`, `Nat.le_of_mul_le_mul_left`,
  `Nat.sub_add_cancel`, `Nat.lt_or_ge`, `Prod` with its constructor and
  projections, and the ℝ helper `pow_succ`.

## 0.31.0

ProofLang has an `induction` step. A new example,
`example/lean_to_prooflang/sums`, proves six theorems by induction:
Gauss's sum, the sums of the odd numbers, of the squares and of the powers
of two, `n < 2ⁿ`, and Bernoulli's inequality over ℝ. Each is proved twice,
by Lean tactic blocks and by `induction` steps, and all 12 obligations are
proved with Lean and natively. v0.30.0 proved 5 of the 6 tactic proofs
natively, and the automated module did not parse. The integers example's
automated module proves `congruent_pow` by an `induction` step too: 24
obligations, all proved with Lean and natively.

- **`induction n`:** a closing step on a variable `n` of ℕ in context,
  then a `zero:` block (the goal at `0`) and a `succ k, ih:` block (the
  goal at `k + 1`, with `k : ℕ` and `ih`, the goal at `k`).
  - Lean: `induction n with | zero => … | succ k ih => …`. A predecessor
    named as `n` is renamed (`k'`).
  - Natively: `Nat.rec`, its motive the goal as a function of `n`.
  - No hypothesis may mention `n`, as Lean would move it into the goal.
  - In the `succ` case, a cast `↑n` becomes `↑k + 1`, the casts at the
    leaves, as everywhere else. Lean's case starts with `simp only
    [Nat.cast_succ]` (those casts exactly, unlike `push_cast`), and
    natively the case's proof is carried over by `Nat.cast_succ`.
  - `IrInductionProof` (JSON kind `induction`) and `InductionCasesPlan`.
- **Native tactics:** `push_cast` moves casts ℕ → ℝ to the leaves, and
  leaves the goal as it is when there is nothing to move, as Lean's does.
- **Natively:**
  - The ℤ ring rewrites `x^(e + 1)` to `x^e · x` by Init's `Int.pow_succ`.
    At ℤ this is no definitional equality.
  - The rewrite portfolio also rewrites with all the equations in context
    at once, then closes the goal by an assumption.
- **The snapshot** adds `Int.pow_succ`, and the ℝ helpers `natCast_succ`,
  `natCast_add`, `natCast_mul`, `natCast_zero`, `natCast_one` and
  `mul_le_mul_of_nonneg_right`.

## 0.30.0

A new example, `example/lean_to_prooflang/integers`, covers number
theory over ℤ: divisibility with negatives, parity, Euclidean division
(`/` and `%`), congruences kept by `+`, `·` and powers, and Bézout's
identity from Mathlib. All 23 obligations are proved with Lean and
natively. v0.29.0 proved 3 of the tactic module's 13 natively, and the
automated module did not compile.

- **The language:**
  - `use` on a goal `a ∣ b` gives the `c` of `b = a · c`, as Lean's
    `refine ⟨c, ?_⟩` does. The number type comes from a side whose type
    shows: a variable, an operation on one, or a cast.
  - A `have` may be proved by structured steps of its own, indented under
    it (`use`, `obtain`, …, then a closing step).
- **The native elaborator and tactics:**
  - `/`, `%` and `∣` at ℤ, with Lean's instances (`Int.instDiv`,
    `Int.instMod`, `Int.instDvd`).
  - Negation in tactic terms (`⟨-k, …⟩`), at Lean's precedence
    (`prefix:75`).
  - `left` and `right` on a goal `P ∨ Q`.
- **`strategy automatic`:**
  - A variable with an equation (`x = P` or `P = x`, where `P` does not
    mention `x`) is replaced by it before `ring`.
    - In Lean this is a new alternative, `subst_vars; ring`.
    - Natively, each variable is rewritten once, through `congrArg`.
  - Natively, an equation over ℤ is proved as an integer combination of
    the equations in context, the coefficients found by exact Gaussian
    elimination (`a + c − (b + d) = n · (k + m)` from `a − b = n · k` and
    `c − d = n · m`).
  - Natively, the ℤ closers know the facts of each `a / b` and `a % b`:
    `b · (a / b) + a % b = a`, and `0 ≤ a % b < b` for a positive numeral
    `b`.
  - Natively, a disjunction `t = c₀ ∨ … ∨ t = cₙ` of consecutive numerals
    holds case by case, from bounds on `t` (`n % 2 = 0 ∨ n % 2 = 1`).
  - Natively, `a ≠ b` over ℤ follows from `a < b` or `b < a`.
- **`ring` over ℤ, natively:** it now compares the two normal forms as a
  `Bool` the kernel evaluates (`Expr.eq_of_toPoly_eq`). Comparing them by
  definitional equality overflowed the stack on `a · k · m = a · (k · m)`.
- **The snapshot** adds `Lean.Grind.CommRing.Expr.eq_of_toPoly_eq`, the
  ℤ instances of `/`, `%` and `∣`, and `Int.mul_ediv_add_emod`,
  `Int.emod_nonneg`, `Int.emod_lt_of_pos`, `Int.emod_two_eq`,
  `Int.ne_of_lt`, `Int.ne_of_gt` and `Int.lt_or_le`, among others.

## 0.29.0

A new example, `example/lean_to_prooflang/derivatives`, defines the
derivative by ε–δ difference quotients. It covers constants, the identity,
linear functions, `x²`, sums and constant multiples. Every quotient divides
by `x − a`, which is only known to be nonzero. All 14 obligations are
proved with Lean and natively. v0.28.0 proved 10 of them with Lean and 2
natively.

- **Native tactics:**
  - `zero_div` and `div_self` are available at ℝ for `rw`.
  - `field_simp` on a goal `n / d = r` leaves `n = r · d` for the `ring`
    after it, and on `r = n / d` it leaves `r · d = n`, taking `d ≠ 0` from
    a hypothesis. On any other goal, and with `at`, it is the prover, as
    before.
  - When the plain identity fails, `ring` reads `p / d` as `p · d⁻¹`, so
    `(u − v) / d = u / d − v / d`. At ℝ this is no definitional equality,
    so the rewrite is proved by `div_eq_mul_inv` and congruences.
- **`strategy automatic`:**
  - A function the hypotheses define is rewritten before `ring`.
    - In Lean this is a new alternative, `simp only [hs] <;> ring`, after
      the applied hypotheses. It takes `∀ y: F(y) = P` and `F(a) = P`.
      It leaves out any equation whose `P` mentions its own `F`, or that
      lies on a cycle through the others, so `simp only` terminates.
    - Natively, `F` in `∀ y: F(y) = P` is replaced through `funext h`, in
      passes, so that the definitions apply in any order.
  - Natively, a quotient side `n / d` with `d ≠ 0` in context is cleared
    to `n = r · d`, which the other closers prove.
  - Natively, `f(…, A, …) = f(…, B, …)` follows from a hypothesis `A = B`.
  - Natively, past its limit of 6 facts, `nlinarith` multiplies the
    inequalities that share the most atoms with the negated goal. Before,
    it took the latest 6.
- **The continuity example:** the automated `linear_continuous` is now a
  `calc:` chain and drops two claims. Its native build went from 20 s to
  13 s.
- **The snapshot** adds `Real.instInv` and the ℝ helpers `zero_div`,
  `div_self`, `div_eq_of_eq_mul'`, `eq_div_of_mul_eq'`, `div_eq_mul_inv'`,
  the congruences and `eq_of_rewritten`.

## 0.28.0

- **`obtain` in parts:** `obtain x ∈ T, h₁: P₁, h₂: P₂` claims `∃ x ∈ T:
  P₁ ∧ P₂` and puts each part in context under its own name.
  - The parts nest to the right, as `∧` parses.
  - A last part that is an `∧` itself stays whole.
  - A part cannot name the parts before it, since together they are one
    `∧`.
  - Lean: `obtain ⟨x, h₁, h₂⟩ : …`.
  - Natively: `Exists.elim`, whose λ gives `And.left` and `And.right` of
    the whole fact to a λ over the parts.
  - A name repeated among the witness and the parts is an error (PL2019).
  - `IrObtain.hypotheses` replaces `hypothesis`, and `parts` splits the
    fact.
  - The IR's JSON format is now version 2, because an `obtain` step's
    `hypothesis` became `hypotheses`, a list.
- **`ContinuityAutomated.prooflang` is ten lines shorter.** Its three
  `obtain`s of `δ > 0 ∧ …` name the parts directly, so the `have` claims
  that took them apart are gone. The file is still 7/7 and the example
  13/13, with Lean and natively.

## 0.27.0

A new example, `example/lean_to_prooflang/continuity`, covers ε–δ
continuity at a point: constants, the identity, linear functions, sums,
compositions, and a function positive at a point is positive nearby. Each
theorem has a Lean tactic version and a structured-steps version. All 13
obligations are proved with Lean and natively. v0.26.0 proved 11 of them
with Lean and 9 natively.

- **`strategy automatic` in Lean:**
  - For each `|t|` in the hypotheses or the goal (up to 8),
    `linarith` is given `abs_nonneg`, `le_abs_self` and `neg_abs_le`.
  - A bound on `|t|` in the goal is first split with `refine abs_lt.mpr
    ⟨?_, ?_⟩` or `abs_le`. `refine` works through `>`, which `rw [abs_lt]`
    does not match.
  - `field_simp` is the last alternative, after the applied hypotheses: a
    heartbeat timeout escapes `first`. `Mathlib.Tactic.FieldSimp` joins
    the base imports.
- **Native tactics:** a term `by` at a tactic's top level takes the rest
  of its line, `;` included, as in Lean. For example, `have e : … := by
  rw [h]; ring` and `exact by rw [h]; ring` run `ring` inside the `by`.
  The same goes for a `case … =>` or `next =>` body.
- **Native `linarith`:**
  - `min(a, b) ≤ a` and `min(a, b) ≤ b`.
  - `|p · q| = |p| · |q|`.
  - `d · (x / d) = x` for a denominator whose positivity follows from the
    facts, not only for positive constants. Inside that positivity proof,
    a second non-constant denominator is not expanded, so the search
    cannot recurse forever.
- **Native `nlinarith`:** past 6 facts, it multiplies only the
  inequalities, not the two halves of an equation, and only the latest 6,
  the negated goal among them. Before, it multiplied nothing.
- **Speed:** two atoms skip the kernel comparison when they cannot be
  equal: distinct locals that are not `let`s (`f(x)` and `g(x)`), or
  distinct heads among `|·|`, `min`, `max`, `/`, `⁻¹` and `^`. Casts and
  definitions are still compared. The native build of the new example
  went from 76 s to 20 s.
- **The snapshot:**
  - adds `Real.instMin`;
  - adds `min_le_left`, `min_le_right`, `lt_min` and `abs_mul` at ℝ, in
    `NativeReal.lean`;
  - adds `lt_min` to the prover's lemmas.

## 0.26.0

The structured proof language gains contradiction and two-way proofs.
`LimitsAutomated.prooflang` now also proves `limit_unique` with ProofLang's
steps, and its theorems have no Lean tactic lines left: 14 of 14 with Lean
and natively (20 of 20 for the example).

- **`suppose h`** proves by contradiction: `h: ¬G`, and the goal becomes
  `False`. Lean: `refine Classical.byContradiction (fun h => ?_)`, which
  keeps `h: ¬¬q` on a goal `¬q` (Batteries' `by_contra` would give `h: q`).
  Natively: `Classical.byContradiction`.
- **`cases h: P ∨ Q`** is a closing step with `left:` and `right:` blocks.
  The disjunction is proved by `strategy automatic`; each block is a
  structured proof with `h` in context. Lean: `obtain h | h : P ∨ Q := by
  …`, then bullets. Natively: `Or.elim`.
- **`split`** is a closing step on `A ∧ B` or `A ↔ B`, its two blocks
  proving the parts. Lean: `refine ⟨?_, ?_⟩` or `constructor`. Natively:
  `And.intro` or `Iff.intro`.
- **Fixed: Lean's `strategy search` inside a structured proof.** A
  declaration's heartbeats count from its start. A search, which runs
  unlimited under its own `set_option`, could leave the rest of the
  declaration over the default budget, so it timed out after the search
  had succeeded (`squeeze`'s last step). A theorem whose proof is
  structured and contains a search now gets fifty times the default
  budget (`set_option maxHeartbeats 10000000 in`). It is finite, so a
  runaway tactic elsewhere in the proof still fails that theorem rather
  than the whole module. The search itself bounds itself by depth and
  time.
- **The prover:** `le_max_left`/`le_max_right` join its lemmas (a common
  index `max(N₁, N₂)`), and `NativeReal.lean` gains `le_or_gt` at ℝ.

## 0.25.0

∀ and ∃ in ProofLang's own structured proofs. `example/lean_to_prooflang/limits`
gains `LimitsAutomated.prooflang`: four ε–N theorems written with these
steps and `strategy automatic` instead of Lean tactic blocks. Lean and
`build --native` both prove all 8 of its obligations (14 of 14 for the
example).

- **New proof steps** (soft keywords; `doc/language_spec.md` §6.1). Each
  later step, and the closing one, works in the context and on the goal
  the earlier steps leave.
  - `intro x, h` introduces the goal's `∀` variables and `→` premises,
    looking through definitions.
  - `obtain x ∈ T, h: P` proves the claim `∃ x ∈ T: P`, then puts its
    witness and fact in context.
  - `use e` answers an `∃` goal.
  - In Lean they are `intro`, `obtain ⟨x, h⟩ : ∃ … := by …` and
    `refine ⟨e, ?_⟩`. Natively they are a λ, `Exists.elim` and
    `Exists.intro`.
- **`strategy automatic` applies hypotheses.**
  - **In Lean:** each hypothesis that is a `∀`, an implication or a defined
    proposition gives one portfolio alternative, `apply_assumption only [h]
    <;> first | assumption | linarith | omega | positivity | norm_num`.
    These come right after `assumption`, so they fail fast before the
    expensive tactics.
  - **Natively:** the hypothesis's conclusion is matched against the goal,
    through definitions and under binders (an `∃`'s predicate), and its
    premises are closed. A `≥`/`>` fact also matches a `≤`/`<` premise
    (`max(N₁, N₂) ≤ n` from `n ≥ max(N₁, N₂)`), and `le_of_max_le_left`
    (and `right`) join the lemmas.
- **`max`/`min` in statements** elaborate natively: the prelude maps them
  to `Max.max`/`Min.min`.
- **`linarith` proves `|t| < e`** (and `≤`) as `-e < t` and `t < e`
  (`abs_lt_intro`, `abs_le_intro`).
- **The Mathlib snapshot:** 14,655 declarations.

## 0.24.0

Numbers of different types meet as in Lean. **This changes the meaning
(and hash) of statements that mixed number types with arithmetic.**

- **Coercions at the leaves** (Lean's `binop%`/`binrel%`).
  - An arithmetic expression (`+ - * / %`, negation, the base of `^`) is
    one tree, and so are a comparison's two sides (`= ≠ < ≤ > ≥`).
  - Each leaf (a name, numeral, call or ascription) is elaborated on its
    own. The tree's type is the largest number type among the leaves and
    the expected type, and each smaller leaf is cast there.
  - So `u(n) = 1 / (n + 1)` with `n ∈ ℕ`, `u: ℕ → ℝ` is real division,
    `1 / (↑n + 1)`. Until 0.23.0 the smaller operand was cast whole,
    `↑(1 / (n + 1))`: natural division cast afterwards, 0 for every
    `n ≥ 1`.
  - Natural division under a cast now takes an explicit ascription,
    `(1 / (n + 1) : ℕ)`. A call's arguments keep their own types.
  - A leaf also takes a declared `coercion f` (`-p` at ℤ is `-f(p)`).
  - Two forms Lean rejects are now errors, with a hint, instead of a cast
    of a whole side: `∣` between different number types (`n - 1 ∣ a` was
    `↑(n - 1) ∣ a`, truncated subtraction), and `|·|` on ℕ (no additive
    group in Mathlib; it failed only later, in Lean).
  - The native tactics' terms insert casts the same way since 0.23.0, so
    statements and tactic blocks now agree.
- **The limits example** states `u(n) = 1 / (n + 1)` as a textbook does
  (it needed `1 / ((n: ℝ) + 1)`), still 6/6 with Lean and natively.
- **Docs:** the rule in `doc/type_system.md` and `doc/language_spec.md`.

## 0.23.0

ε–N limits natively. The new example `example/lean_to_prooflang/limits`
covers constant sequences, sums, uniqueness of limits, eventual
boundedness, the squeeze theorem and 1/(n+1) → 0. It proves **all 6**
obligations without Lean (v0.22.0 proved none). Lean and `verify --offline`
verify all 6 too.

- **The native elaborator.** `|x|` (`@abs ℝ Real.lattice
  Real.instAddGroup`) and the casts ℕ → ℝ, ℕ → ℤ, ℤ → ℝ (`Nat.cast`,
  `Int.cast`) elaborate as Lean writes them. The importer reads them back
  (`|x|`, `↑x`), so certified statements with them link by hash.
- **Terms in tactic blocks.**
  - `|t|`, the ascription `(t : T)`, and `ℕ`/`ℤ`/`ℝ` as type names.
  - Lean's `binop%` cast: a name of a smaller number type is cast up to
    meet the other operand (`(N : ℝ) ≤ n`).
  - `max`/`min` are `Max.max`/`Min.min` (`export Max (max)`).
  - `refine ⟨N, fun n hn => ?_⟩`: a hole under binders is a function of
    them, and its goal has them in context, as in Lean.
- **Mathlib's names at ℝ.** A name whose Mathlib lemma has instance
  arguments the tactics cannot synthesize falls back to its ℝ fact. This
  now also holds in dot notation (`abs_lt.mp`) and in `rw` rules, bare
  (`rw [abs_lt]`) or applied (`rw [abs_of_pos h]`). `NativeReal.lean`
  gains those facts under Mathlib's names (`abs_lt`, `abs_sub_comm`,
  `div_lt_iff₀`, `exists_nat_gt`, `Nat.cast_le`, `le_max_left`, …).
- **`linarith`.**
  - It knows facts about the atoms it cannot see into: a cast is
    nonnegative, `|t|` bounds `t` and `-t`, and `d · (x / d) = x` for a
    positive constant `d` (so `ε / 2` is `½·ε`).
  - It runs one level deeper on ℝ comparisons too, linear round only, so
    `positivity` proves `0 < 1 / (↑n + 1)` by `div_pos`.
  - On an ℝ comparison it now comes before the lemmas, within its own
    budget: their premise searches could use up the strategy's fuel on
    goals with many hypotheses. Other goals (refuted from contradictory ℝ
    hypotheses) still try it after the lemmas.
- **Ascriptions put casts at the leaves**, as Lean's `binop%` does:
  `(n + 1 : ℝ)` is `↑n + 1`, and `(1 / 2 : ℝ)` is real division.
- **`ring`** proves `f(A) = f(B)` from the identity `A = B` (`ring_nf`
  under `|·|`).
- **Fixed:** a `ring` proof over ℝ mixing sums and differences (`x + y - a
  = x - a + y`) overflowed the kernel's stack when checked. The kernel
  compared two unevaluated normal forms by lazy unfolding. The proof now
  checks a `Bool` comparison (`Expr.eq_of_toPoly_eq`), which the kernel
  evaluates.
- **The Mathlib snapshot** imports ℝ's `Archimedean` instance: 14,653
  declarations.
- **The CI** certifies the new example with Lean and verifies it offline.

## 0.22.0

ℝ natively: `ring`, `linarith` and `nlinarith`. The new example
`example/lean_to_prooflang/inequalities` (ring identities, linear and
nonlinear inequalities, a `calc`) proves **all 26** obligations without
Lean (v0.21.0 proved 2), and verifies 26/26 with Lean and offline too.

- **Ring identities over ℝ** (`native_real.dart`). They go through
  `grind`'s commutative-ring normaliser (`Lean.Grind.CommRing`, in
  `Init`), over ℝ by Mathlib's `CommRing.toGrindCommRing`. Both sides are
  reified, the kernel evaluates their normal forms, and the reified terms
  unfold to the goal's sides (`ring_eq`).
- **Linear arithmetic over ℝ**, by contradiction as Mathlib's `linarith`
  does it.
  - The negated goal joins the hypotheses (`≤ < = ≥ >` and their
    negations), each read as `0 ≤ p` or `0 < p`.
  - An exact rational simplex (`native_simplex.dart`) finds a Farkas
    certificate: natural coefficients under which the facts sum to
    something positive that is zero as a polynomial.
  - The proof scales and sums the facts with small ℝ lemmas, and the ring
    normaliser proves the sum zero.
  - An equation goal is two inequalities. Any other goal is proved from
    contradictory hypotheses, as `linarith` does after `exfalso`.
- **Nonlinear arithmetic** (`nlinarith`'s preprocessing). When the linear
  facts do not suffice, the products of pairs of facts (up to six facts)
  and the squares of the atoms, their sums and differences join them.
  `linarith [t, …]` and `nlinarith [t, …]` take their terms as
  hypotheses; one that does not elaborate natively is left out.
- **Where they run.** The prover tries both on its goals, so `ring`,
  `linarith`, `nlinarith`, `positivity` and `strategy automatic` close
  these goals without Lean. Linear arithmetic comes after every older
  closer, so goals proved before still are, and only near the top. Each
  runs within a reduction budget of its own: one that fails leaves the
  rest to the closers after it.
- **The Mathlib snapshot** gains the ℝ helper lemmas of `NativeReal.lean`
  (the reflection lemma, and the certificates' scaling, summing and
  contradiction lemmas), each with its proof: 14,574 declarations.
- **The CI** certifies the new example with Lean and verifies it offline,
  strictly.

## 0.21.0

Euler and Euclid natively. `example/lean_to_prooflang/euler` proves **all
18** obligations without Lean (from 0), and `…/euclid` **all 12** (from
9).

- **Finite sets in the native elaborator.**
  - `Finset`, `range`, `card`, `filter`, images and `∏`/`∑`, as Lean
    writes them. A polymorphic standard function's implicit binders take
    the IR's type arguments by name (`Finset.prod {β α}` against the IR's
    `∏ α β`), and its universes are read from them.
  - Instance arguments are synthesized: decidability as Lean's search
    finds it (`gcd n r = 1` by `Nat.instDecidableCoprime`, through the
    reducible `Nat.Coprime`; equality and order on ℕ; the connectives),
    `DecidableEq ℕ`, and classes through the resolver. A filter by a
    predicate with no known decision is outside the fragment.
  - Membership and bounded quantifiers over a `Finset` go through
    `SetLike` (`@SetLike.instMembership (Finset α) α …`).
- **Tactics.**
  - Lean's `calc`, its steps chained by `Eq.subst` when one side is an
    equation, else by the relation's transitivity (`Nat.ModEq.trans`,
    `le_trans`, …).
  - `conv_lhs`/`conv_rhs => rw […]`, which rewrite one side only.
  - `rw [d]` with a definition `d` unfolds it (Lean's equation lemma).
  - Terms: `a ≡ b [MOD n]` (and `[ZMOD n]`), `∏ x ∈ s, f` / `∑`, and
    `(t).2`.
  - A `fun` argument at a binder type still open waits until the
    expected type fixes it, as Lean postpones it
    (`Nat.Coprime.prod_left fun r hr => …`).
  - `have T := by …` completes `T` (its pending instances, its solved
    metavariables) before the block runs. A proof left with a free
    variable fails inside the tactics, naming it, instead of reaching
    the kernel.
- **The prover.**
  - Implications, as `omega` uses them: modus ponens to saturation, then
    a case split on an implication's premise when it is an order
    comparison over ℕ, with contradictory comparisons closing a branch.
  - Witnesses from `∃` hypotheses: each eliminated, the `∀` hypotheses
    instantiated at its variable, and the variable tried as the witness
    of an `∃` goal.
  - `Nat.factorial_pos` among the lemmas it applies.
- **Plans.**
  - `strategy search` tries `apply L` with each of the lemma index's
    offers, its premises left to the prover.
  - After the prover, a strategy tries `rwa [← h]` and `rwa [h]` for each
    equation hypothesis.
- **The Mathlib snapshot** gains `Finset` and its lemmas, congruences, the
  totient, the `Trans` instances `calc` takes, and Mathlib's
  group-theoretic `Nat.ModEq.pow_totient` with its whole proof (units of
  `ZMod n`, Lagrange): 14,555 declarations, every theorem with its proof,
  re-checked on each native build (Euler's: about 5.7 s).
- **Fixed:** induction over an inductive type took a field for a recursive
  one when its type *unfolded* to the type (`h : p ∣ m` of
  `Exists.intro`, a hidden `∃`), and built a proof the kernel rejected.
  Recursive fields are now read without unfolding.

## 0.20.0

Type classes natively. The 20-module benchmark proves **all 23**
obligations without Lean, and `example/prooflang_project` all 4.

- **An instance resolver** (`native_instances.dart`): a breadth-first
  search from the instances at hand through the classes' parent
  projections (`Group.toDivInvMonoid`, `MulOneClass.toMul`, …).
  - Instances at hand are local (an instance parameter) or global (a
    definition typed `C T`, such as `Nat.instCommMonoid`).
  - Lean's instance attributes are not in the kernel's environment, so
    the path may differ from Lean's. It is definitionally equal, and
    checked.
  - Where Lean could take a different instance, the statement is refused
    (outside the fragment) rather than elaborated with another one, since
    statements link by a hash that leaves instances out. That covers a
    local instance at ℕ, ℤ or ℝ, whose own instances the native side
    writes, and two local instances at one carrier. Local instances are
    tried innermost first, as in Lean.
  - The resolver is shared per environment, and its global instances are
    indexed by their first argument.
- **In the native elaborator:**
  - instance parameters (`inst: Group(G)`);
  - class applications (`Group(G)`);
  - operations, order and powers at a class's carrier (`e * a`, `a ≤ b`);
  - `0` and `1` through `Zero`/`One`;
  - class functions such as `inv` (`Inv.inv`), their instances resolved.
- **In the tactics:**
  - a lemma's instance arguments are synthesized as soon as their class is
    known (`exact inv_inv a`);
  - a rule's instances are pending until matching fixes them (`rw
    [mul_one]`), and are synthesized during unification;
  - `0`/`1` at a class carrier (`h 1`);
  - `unfold … at h` and `at *`.
- **Over a class, strategies** try a small portfolio when the prover alone
  fails: the unit and inverse laws on the goal, or a `∀` hypothesis at
  the unit, simplified so, closing it. This closes `identity_is_unique`.
- **Sets:** the empty set literal `{}`.
- **The Mathlib snapshot** has the algebraic classes, their parent
  projections, and the group laws.
- **Fixes:**
  - substitution into open terms is shared as `instantiate1Open` in the
    kernel's expression library (used by the elaborator, the resolver and
    the tactics, never by the kernel);
  - a rewrite's universe is read after matching (a rule at an unsolved
    universe, `mul_one.{?u}`, no longer reaches the kernel);
  - a candidate lemma whose instances are not found gives way to the next
    one (Mathlib's `mul_self_nonneg` to its ℝ fact).
- **Tests:** the resolver (`native_instances_test.dart`), class tactics,
  and pins of the benchmark's 23 and the ProofLang project's 4.

## 0.19.0

ProofLang's own structured proofs run natively, and the tactic subset
grows to cover Euclid: 9 of its 12 obligations need no Lean, Euclid's
theorem included.

- **Claims and calculations natively** (`native_plans.dart`). Every
  plan goes through one prover: strategies, `by:` blocks, citations,
  claims and `calc:` links.
  - Each claim and link is proved as a closed statement of its own.
  - Claims are assembled as β-redexes under the context, so no proof is
    repeated.
  - Links are chained by `Eq.subst`, or by the carrier's transitivity for
    `≤`/`<` (ℕ, ℤ, ℝ).
  - `strategy simplify/rewrite(using = […])` runs as `simp only`/`rw`
    through the tactics, then the prover.
- **Tactics:**
  - `have` (named, `this`, `:= by` blocks), `show`, `refine` with `?_`,
    bullets `·`, `subst`, `by_cases`, `simpa … using`;
  - `rcases`/`obtain` with `|` alternatives;
  - `rw`/`rwa`/`simp only` with rules (`←`, `at h ⊢`). Matches are found
    by unification and proved through `congrArg` (`propext` for `↔`). A
    rule `f x = …` rewrites under binders through `funext`, and `simp
    only` unfolds definitions;
  - `induction` generalizing the hypotheses on its variable, and
    `induction … using Nat.strongRecOn`.
- **Lean terms:** a Pratt parser with Lean's precedences.
  - `∀`/`∃`/`fun` binders, their types found by unification (a local is
    retyped once its type is solved).
  - `¬`, connectives, relations, `∣`, arithmetic, `@f`, `(t).f`, and dot
    notation on constants.
  - A `by` inside a term is postponed until its type is known.
- **The prover behind tactics** splits `a ≠ b` into `a < b` and `a > b`,
  refutes contradictory hypotheses (`1 ≤ 0`, then
  `Nat.not_succ_le_zero`), and introduces a goal's premises. Each proof
  it returns is checked before it stands for a goal.
- **`extern` constants** (`NatPrime = Nat.Prime`) elaborate to the
  library constant, and the Mathlib snapshot gains `Nat.Prime`,
  `Nat.factorial` and the lemmas Euclid cites.
- **Fixes:**
  - β-reduction with an open argument (inside an eliminator's binders) no
    longer captures variables;
  - when a block's tactics run out with goals left, those goals go to the
    prover as the tactics left them;
  - the engine's inferences do not check universe parameters, since its
    terms carry universe metavariables.
- **Tests:** tactic tests for each addition (fallback off where possible),
  claims and `calc` through `build --native`, and a pin of Euclid's 9.

## 0.18.0

Sets, structures and `sqrt` natively, and destructuring patterns in `by:`
blocks.

- **Sets in the native elaborator,** as Lean elaborates them with
  Mathlib:
  - `x ∈ A` and `x ∉ A` through `Set.instMembership`;
  - `⊆` as the lattice order `≤`, and `∪`/`∩` as `max`/`min`;
  - `{x ∈ T | P}` as `Set.ofPred`;
  - quantifiers bounded by a set: `∀ x ∈ S, P` is `∀ x, x ∈ S → P`, and
    `∃ x ∈ S, P` is `∃ x, x ∈ S ∧ P`.
- **The Mathlib snapshot,** `mathlib_snapshot.plcert.gz`, was the ℝ one.
  It now has sets, the `Set` lemmas `by:` blocks cite, and `Real.sqrt`:
  11035 declarations, 3.8 s to check. It is used for projects that
  mention ℝ or sets.
  - The `Set` lemmas take no instance arguments, so the tactics apply
    them by unification.
  - The tool's flag is now `--mathlib`.
- **Structures in `build --native`:** a project structure is compiled
  and added to the kernel, with its projections, and `s.f` elaborates to
  `S.f`.
- **Standard functions** whose arguments are all explicit, such as
  `sqrt`, elaborate to their Lean constants.
- **Tactics:**
  - `rintro`, `obtain p := t` and `rcases t with p`, with name, `_`,
    `rfl` and `⟨…⟩` patterns: `∃` by `Exists.elim`, `∧` by its
    projections, and `rfl` substituting a variable through `Eq.mpr`;
  - `+ - *` in terms, at ℕ, ℤ and ℝ.
- **Trailing implicit arguments, as Lean fills them:** once a term's
  explicit arguments run out, only the implicit binders its type shows are
  filled. Definitions are not unfolded to find more, so `Set.Subset`'s
  strict-implicit `∀ ⦃x⦄` is not taken for an argument.
- **The certificate exporter** checks that every root exists before
  writing anything, so a bad root no longer truncates a snapshot.
- **The 20-module benchmark: 22 of 23** natively (from 16). The one left,
  `identity_is_unique`, has a `Group(G)` instance parameter.

## 0.17.0

Hand-written `by:` blocks run natively, for a subset of Lean's tactics.

- **A native tactic engine** (`lib/src/native/native_tactics.dart`) runs
  a `by:` block's Lean tactic text and builds a kernel proof term. It
  covers:
  - `intro`, through `¬` and definitions that unfold to `∀`/`→`;
  - `exact` and `apply`, with terms built from hypotheses and library
    constants, `_`, numerals, `⟨…⟩`, dot notation (`h.symm`, `h.1`) and
    nested `by`;
  - `rfl`, `unfold`, `by_contra`, `constructor`, `exfalso` and
    `assumption`;
  - `induction n with | zero => … | succ k ih => …` on ℕ.
- **How terms elaborate.** Implicit arguments and universe levels are
  metavariables, solved by first-order unification. That includes
  higher-order patterns (`?p x`) and unfolding a head definition one step.
  There is no instance search. A Mathlib lemma whose instances only search
  would find, such as `mul_self_nonneg`, gives way to its ℝ fact.
- **As Lean runs them:**
  - goals come in Lean's order, with dependent premises (an `∃`'s witness)
    last, and a goal a sibling's tactics solved is closed already;
  - unnamed hypotheses are inaccessible;
  - bare `intros` introduces every binder;
  - `by_contra` on `¬q` introduces `q`;
  - dot notation looks at the type as written first (`h.symm` on `a ≠ b`
    is `Ne.symm`);
  - universe levels are fixed through the types of assigned
    metavariables (`absurd`, `False.elim`).
- **Any other tactic,** or one that fails, hands its goal to the native
  prover. That includes terms outside the subset, `<;>`, and trailing
  comments. So `simp`, `omega`, `ring` and `norm_num` close what the native
  closers close. What neither manages is left to Lean, with the first
  tactic that did not run in the reason.
- **`f ∘ g`** elaborates natively, as `Function.comp`.
- **More ℝ facts:** `mul_pos`, `add_pos`, `lt_trans`, and transitivity
  across `<` and `≤`.
- **The `Init` snapshot** has the tactics' constants (`Function.comp`,
  `Classical.byContradiction`, …) and common lemmas `by:` blocks cite
  (`Nat.add_comm`, `not_or`, `not_exists`, …).
- **Benchmarks:** the automation benchmark proves **41 of 41** natively
  (from 38), its `Support` `by:` blocks included. The 20-module benchmark
  proves **16 of 23** (from 2), pinned by
  `test/native/native_examples_test.dart`.
- **Tests:** `native_tactics_test.dart` runs each tactic with the prover
  fallback off, so the tactics themselves are tested. The native tests
  share a module fixture (`native_support.dart`).

## 0.16.0

Native proving reaches ℝ, and ring identities over ℤ: every obligation of
the automation benchmark that is not a `by:` block is proved without Lean.

- **An ℝ snapshot**, `lib/src/native/real_snapshot.plcert.gz` (7052
  declarations, 3.5 MB gzipped, 2.7 s to check). It holds the `Init`
  roots, Mathlib's `Real` and its instances, and the facts of
  `NativeReal.lean`. `build --native` uses it only for projects that
  mention ℝ.
- **ℝ facts by matching.** `NativeReal.lean` instantiates Mathlib lemmas
  at ℝ: `sq_nonneg`, `mul_self_nonneg`, `mul_nonneg`, `add_nonneg`,
  `le_trans` and `le_refl`.
  - Lean fills in their class arguments by instance search, once, when
    the snapshot is made.
  - The native prover then applies them by first-order matching, with no
    instance search of its own.
  - Their proofs are in the snapshot, and the kernel re-checks them.
  - `≥` and `>` goals are matched as the lemmas' `≤` and `<`.
- **A native certificate carries only what its proofs depend on**, not
  the whole snapshot. Over ℝ that is still most of it: `Real`'s own
  construction, from Cauchy sequences, is about 5500 declarations.
- **ℝ in the native elaborator,** as Lean elaborates it with Mathlib:
  - `+ - * /`, `^` by a natural number, negation, and `≤ < ≥ >`;
  - numerals through `Zero.toOfNat0`, `One.toOfNat1` and
    `instOfNatAtLeastTwo`.
- **Ring identities over ℤ** by reflection through `grind`'s ring engine
  (`Lean.Grind.CommRing`, in `Init`): `(x + y)^2 = x^2 + 2xy + y^2`. The
  elaborator now writes `^` on ℤ, through `Int.instNatPow`.
- **The exporter elaborates a `.lean` file** (`ProofLangCertify.lean
  <out> File.lean -- roots`), so a snapshot can carry helper theorems
  without adding a module to the Mathlib workspace.
- **Automation benchmark: 38 of 41** with no Lean (from 34), adding
  `square_of_sum`, `square_nonneg`, `le_trans_three` and
  `mul_nonneg_of`. The three left are the `Support` module's `by:`
  blocks.
- **The `Init` snapshot** has 2683 declarations (0.7 s to check), with
  the ring engine.

## 0.15.0

Every kind of project type links strictly offline, and compiles natively.

- **Classes link by digest**, as structures whose projections take `self`
  as an instance argument (`Pointed.point : {α} → [self : Pointed α] →
  α`). A theorem over a class verifies strictly, with no
  `--trust-elaboration`.
- **Structures with parents link.**
  - `Ext extends Base` compiles as Lean declares it: the subobject field
    `toBase`, then the structure's own fields.
  - An inherited field access, `Base.x (Ext.toBase e)` in Lean, converts
    back to ProofLang's flattened `e.x`, so the statement links by hash.
  - A class's class parent is an instance field (`[toBase : Base α]`),
    as Lean binds it.
  - A projection the certificate leaves out (no meaning uses it) need
    not be there; the type and constructor must be, and any projection
    present must match.
  - Overlapping parents (a diamond) are refused.
- **Indexed, mutual and nested inductive types** compile natively and
  link offline.
  - Indexed families (`Vec(α) → ℕ → Type`) take their constructors'
    result types.
  - A `mutual` group compiles as one block, in source order, as Lean's
    `mutual … end`. The native build adds the group to the kernel once.
    Its types must have the same parameters (names, types, binder
    infos), or the group is refused.
  - Nested types (`node(children: List(Rose))`) compile `List` at the
    block type's universe. The kernel counts the auxiliary types
    (`Kernel.nestedTypeCount`), and offline linking takes the derived
    flags from the certified type, which the kernel already checked.
  - Theorems over all of them are proved natively, and kernel-checked.
  - A `match` on an indexed, mutual, nested or reflexive type is left to
    Lean, with that reason; native induction skips such a variable for
    the next one.
- **Tests:** strict offline linking of each kind
  (`offline_verify_types_test.dart`), and native compilation of the
  mutual, indexed and nested types.

## 0.14.0

Native proving covers every obligation over ℕ, ℤ and the project's types
in the automation benchmark.

- **Case analysis on a remainder.** For a divisibility `d ∣ e(n)` by a
  small numeral (up to 12), the proof splits `n = n % d + d·(n / d)`
  (`Nat.mod_add_div`, with `n % d < d` from `Nat.mod_lt`).
  - It proves `∀ r, r + i < d → ∀ q, G(r + i + d·q)` for i = d down to 0:
    the last case is vacuous (refuted by `Nat.le_add_left`), each other
    one a `Nat.rec` whose zero case `G(i + d·q)` is a polynomial
    divisibility.
  - The case at `n % d` and `n / d` is then carried back to `n` along
    `Nat.mod_add_div`.
- **`Init` lemmas, applied by first-order matching:** `Nat.le_of_dvd`,
  `Nat.dvd_trans`, `Nat.dvd_add`, `Nat.dvd_mul_right`/`left`,
  `Nat.dvd_refl` and `Nat.pos_of_ne_zero`.
  - The lemma's conclusion is matched against the goal (its variables as
    holes).
  - Each premise is closed by any closer, or matched against a hypothesis,
    which also fixes variables the conclusion leaves open
    (`Nat.dvd_trans`'s middle term).
- **Automation benchmark: 34 of 41** with no Lean (from 32), adding
  `six_dvd_three_consecutive` and `le_of_dvd_pos`. Both are left open by
  Lean's strategies, so native proving now closes **five** such
  obligations.
  - What remains needs ℝ (four obligations) or is a hand-written `by:`
    block (three).
- **Snapshot:** 1502 declarations, with the remainder and divisibility
  lemmas.

## 0.13.0

Native proving reaches instance laws and divisibility.

- **Instance laws, natively.** `build --native` proves them like
  theorems: a law's obligation is its statement at the instance's fields.
  - Laws compile natively as the definitions `λ params, statement`.
  - The prover unfolds a project definition at the head of a goal to
    reach its binders, and β-reduces applied λs (an instance's
    `op := λ a, b ↦ a + b`) before arithmetic.
  - The elaborator translates λs.
  - Proved laws link by hash, as since 0.12.0.
- **Divisibility over ℕ.** `a ∣ b` elaborates as Lean's
  `@Dvd.dvd ℕ Nat.instDvd a b`, which is `∃ c, b = a * c`.
  - The witness is found by polynomial division (`b / a`), or from a
    divisibility hypothesis `a ∣ b'`, eliminated (`Exists.elim`) to
    `b' = a * k`: `k + (b − b') / a`, or `k · (b / b')`.
  - Its equation is closed by any closer. The search is untrusted; the
    kernel checks the result.
  - Closed divisibility is decided (`¬ (3 ∣ 7)`, through Init's
    `Nat.decidable_dvd`).
- **Substitution:** an equation hypothesis `x = P` (x a variable) is
  rewritten into the goal (`Eq.mpr (congrArg …)`), then ring
  normalisation. That reaches products, which linear combinations cannot
  (`b · c = a · (k · c)` from `b = a · k`).
- `Nat.zero` is 0 to the normalisers: an induction's base case is stated
  at it.
- **Automation benchmark: 32 of 41** with no Lean (from 30), adding
  `dvd_mul_succ` and `two_dvd_consecutive`. The latter is the third
  obligation that only native proving closes (Lean's strategies leave it
  open).
- **20-module benchmark:** its instance law `right_unit` is now proved
  natively, the first of that benchmark.
- **Snapshot:** 1457 declarations.

## 0.12.0

Strict offline verification covers structures, laws and instance laws.
Every example project now verifies with no `--trust-elaboration`.

- **Structures link by digest.** The native elaborator compiles a
  structure as Lean declares it: the type, its constructor `S.mk` (the
  parameters implicit), and projections `S.f := λ params self, self.i`
  with `abbrev` hints. A certified structure must equal that, and its
  constructor and projections link with it. Structures with parents or
  dependent fields, and classes, are left out.
- **Field accesses convert back.** The importer turns a project
  structure's projection function (`Point.x a`), or a kernel projection on
  it, into the field access `a.x`, as ProofLang elaborates it. So
  definitions over structures (`Distance`) convert back and link by hash.
- **Laws link** as the definition `λ params, statement`, proved equal to
  Lean's (definitionally, so with no axioms).
- **Instance laws link by hash.** Each law's theorem, the law at the
  instance's fields, converts back to the obligation's statement, like a
  theorem. A law that converts to another form stays unlinked, with both
  forms shown: refused strictly, accepted with `--trust-elaboration`, as
  before. That covers a field given through a definition, or numerals.
- **Projections applied to arguments** (a function-valued field,
  `m.op(a, b)`) convert back too. A class's fields stay constants, as
  ProofLang elaborates them.
- **The native elaborator** also handles function types, applications of
  variables, and standard types (`ℝ`) when the environment declares them.
- **Strict results:** the 20-module benchmark verifies **23/23** (19/23 in
  0.11.0). CI's offline job no longer uses `--trust-elaboration`.
- **Tests:** a Lean-backed `offline_verify_structures_test.dart` (a
  structure, a definition over it, a law and an instance, all linked by
  hash; a tampered projection is refused).

## 0.11.0

Strict offline verification covers recursive definitions, and native
proving covers integers.

- **Lean's recursive definitions link by proof.**
  - Lean compiles structural recursion through `brecOn` and matchers,
    which neither convert back to ProofLang nor equal its native
    compilation. Offline verification now *proves* such a definition equal
    to ProofLang's native compilation at every argument
    (`lib/src/native/native_linking.dart`), and the kernel checks the
    proof.
  - The proof is built from the native compilation's shape, not searched
    for. It is the recursor, each case the native case body applied by
    `congr` to the induction hypotheses, since Lean's step is
    definitionally the native one. A plain definition just needs
    definitional equality.
  - The meaning closure then follows the native value instead of Lean's
    auxiliaries (`meaningClosure`'s new `meaningOf`).
  - Native constructors take the type's parameters as implicit, as Lean's
    do, so a Lean-made inductive type links to the native one by digest.
  - Strict results: **Euclid 12/12** (from 10/12), the **20-module
    benchmark 19/23** (from 18/23), and the offline tests' `gauss` and
    `size_leaf`. The CI offline job now verifies Euclid strictly.
  - A definition that differs anywhere (base case, step, type) never links
    (`test/native/native_linking_test.dart`).
  - The linking theorem may depend only on Lean's three standard axioms.
    Its proof uses the certificate's `congr`, and a hostile certificate
    could declare `congr` as an axiom with a forged statement to let a
    wrong step through. A genuine theorem, whatever it states, is proved,
    so only axioms can make a link false. The verifier's own declarations
    take names the certificate does not use.
  - Native certificates from earlier versions, with explicit constructor
    parameters, still link.
- **Linear arithmetic over ℤ, natively**, by reflection through Init's
  `Int.Internal.Linear` (the engine of Lean's `grind`), which refutes:
  `a ≤ b` holds when `b + 1 ≤ a` normalises to a positive constant `≤ 0`.
  - Hypotheses combine as over ℕ (scaled by repeated addition, so no sign
    conditions), equations come from `≤` both ways, and closed integer
    goals are decided.
  - Integers elaborate (numerals, `+ - *`, negation, `≤ < ≥ >`, `=`) at
    Lean's instances, wherever the left operand's type is ℤ.
  - Automation benchmark: **30 of 41** with no Lean, with
    `lt_of_lt_of_le_ints` added.
- **The `Init` snapshot** grows to 1451 declarations, with the integers.

## 0.10.0

Setting up Mathlib is a ProofLang command.

- **`prooflang setup-mathlib`** installs the Mathlib that `build` and
  `verify` use. It writes a Lake workspace pinned to ProofLang's Mathlib,
  generated from the toolchain pins, then runs `lake update` and `lake exe
  cache get`, which downloads the prebuilt files, so nothing is compiled.
  - The default folder is the platform's native cache, the first folder
    builds look in, so no configuration is needed afterwards:
    `~/Library/Caches` on macOS, `$XDG_CACHE_HOME` or `~/.cache` on Linux,
    `%LOCALAPPDATA%` on Windows.
  - `--list` shows the folders ProofLang looks in, numbered, with their
    state: ready, unusable (another version, or the prebuilt files
    missing), or not set up.
  - `-i` / `--interactive` lists them and asks: a number, a folder of your
    own, or Enter for the default.
  - `--select <n>` installs into the n-th listed folder, and `--dir
    <folder>` anywhere else. For a folder ProofLang does not look in, it
    says how to point ProofLang there, in this platform's shell syntax.
  - It checks that Lean is installed first (if not, it prints elan's
    install command for the OS) and warns when less than 8 GB is free.
  - A folder already holding the Mathlib is left as it is; `--force` redoes
    it, and `--dry-run` shows the steps without running them.
  - A folder holding anything other than a ProofLang Mathlib workspace (a
    Lean project of your own, say) is refused unless `--force`, so its
    lakefile and toolchain are never replaced by accident.
  - Afterwards, it says which Mathlib `build` will actually use, as the
    locator decides: `$PROOFLANG_LEAN_PACKAGES`, or an earlier folder,
    takes precedence over a new one.
  - A `~` typed at the interactive prompt is the home directory.
- **The kernel is about 9× faster on Mathlib proofs.**
  - Lazy δ-reduction now keeps a failure cache, as Lean's kernel does.
    When two applications with the same head definition have arguments
    that are not equal, that comparison is not retried at each further
    unfolding.
  - Without the cache, one `simp` proof (`Rat.neg_divInt_neg`) took 21.7 s
    of the 25.5 s that checking a certificate with Mathlib's reals took.
    That certificate (6958 declarations) now checks in 2.7 s.
  - This speeds up `verify --offline`, and the Lean test suite drops from
    167 s to 96 s locally (52 s on two cores).
- **"No Mathlib found"** errors now point to `prooflang setup-mathlib`.
- **CI installs its Mathlib with `prooflang setup-mathlib`**, so every run
  tests the command with the real Lake.
- `tool/setup_mathlib.sh` and `tool/mathlib-workspace/` are removed; the
  command replaces them.

## 0.9.0

Native building reaches the project's own inductive types and polynomial
inequalities from hypotheses.

- **Inductive types, natively.** A project inductive type compiles to a
  kernel inductive type, if it is parameterised and not indexed, mutual or
  nested. The kernel checks it and generates its recursor, which
  `Kernel.generatedRecursor` now exposes to certificate producers.
- **Structural recursion on them:** a `match t:` with one arm per
  constructor compiles to the type's recursor. Recursive calls on
  recursive fields become induction hypotheses (`size`, `mirror`).
- **Induction on them:** one case per constructor, with a hypothesis per
  recursive field.
- **Congruence on constructors:** `c(x…) = c(y…)` field by field, each
  field by any closer, combined with `congr`. `Nat.succ` is now one case
  of it.
- **Equations at their inferred type.** The kernel types the left side
  under the binders in scope, so `=` works between trees, propositions and
  so on, not only at ℕ.
- **Offline linking:** a native inductive type and its constructors link
  by recompilation and digest comparison, like native definitions, and
  its recursor links with it.
- **Polynomial inequalities from hypotheses:** each side is normalised to
  a sum of monomials, proved by ring normalisation, and the monomials are
  the atoms of the linear combination. Recursive definitions unfold on the
  goal only, one step, so an induction step meets its hypothesis.
- **Faster searches:** heuristic comparisons (is this hypothesis the goal,
  is this atom known) run within a small reduction budget. The native
  build of the automation benchmark drops from 17 s to 1.3 s.
- **Faster CI:**
  - The offline-verification tests build their Lean certificate once per
    group, not once per test.
  - Only the two tests about library linking use the certificate with
    Mathlib's reals; the others use one of `Init` alone, which checks in
    well under a second instead of about 30 s. The file drops from 252 s
    to 108 s locally.
  - Disk is freed only as far as needed: unused toolchains are removed
    one at a time, until 15 GB are free.
  - The Lean test files run in parallel, one per core. The offline tests
    are split into three files so that their slow checks of Mathlib's
    reals run side by side: 167 s to 94 s locally for the whole Lean suite.
  - Documentation-only changes run no CI.
- **Automation benchmark:** 29 of 41 obligations are proved with no Lean,
  up from 25. The new ones are `size_mirror`, `mirror_mirror`,
  `pow2_ge_square` and `pow2_ge_square_search`; the last two are
  obligations Lean's strategies leave open.

## 0.8.0

Native proving reaches non-linear arithmetic and hypotheses, so most
natural-number induction steps close with no Lean.

- **Ring identities over ℕ**, by reflection through Init's
  `Nat.Internal.SOM` (sums of monomials). Powers with a literal exponent
  are expanded as `Nat.pow` computes, and the project's definitions are
  unfolded, recursive ones at a successor included.
- **Linear combinations of hypotheses**, each checked by the kernel:
  - an equation from an equation hypothesis, scaled, by ring
    normalisation;
  - an inequality from one or two scaled order hypotheses (`≤ < ≥ >`, and
    equations both ways), by linear arithmetic;
  - an equation from `≤` both ways.
- **Linear arithmetic over powers:** `2^(k + 1)` is `2^k * 2`, so the
  `pow2` induction steps are linear in `2^k`.
- **Automation benchmark:** 25 of 41 obligations are proved with no Lean,
  up from 16. The new ones are `gauss`, `sum_odd_square`, `pow2_pos`,
  `pow2_gt` and their search variants, `double_sq` and
  `mul_comm_add_zero`.
- **The `Init` snapshot** grows to 858 declarations. It is now generated by
  `tool/native_snapshot.dart`, whose root list records what native proofs
  may use.

## 0.7.0

Building without Lean, for the natural-number fragment: ProofLang proves
obligations itself, certifies them, and verifies the certificate with its
own kernel, with no Lean installed.

- **`prooflang build --native`.** For each obligation it either produces a
  proof term, checked by the kernel, or reports why Lean is needed. It
  writes a certificate in the `build --certify` format, into its own
  `generated/certificate-native/` (a Lean-made certificate is never
  replaced), then verifies it
  exactly as `verify --offline` does.
- **Native elaboration** (`lib/src/native/native_elaborator.dart`):
  ProofLang IR to kernel terms.
  - It covers ℕ with `+ - * / % ^` and `= ≠ < ≤ > ≥`; the connectives
    `∧ ∨ ¬ → ↔`; `Prop` variables; and `∀`/`∃` over ℕ.
  - The project's definitions compile natively too, structural recursion
    on ℕ to `Nat.rec`.
  - `verify --offline` links such a definition by compiling it again and
    comparing digests. That covers the recursive definitions the importer
    cannot convert back.
- **Native proving** (`native_prover.dart`), with untrusted output, always
  kernel-checked:
  - assumptions, and the components of conjunctions;
  - `rfl` by computation, and `≤` reflexivity;
  - `decide`;
  - linear arithmetic over ℕ by reflection (Init's `Nat.Internal.Linear`),
    with project definitions unfolded;
  - `∧`, `∨`, and `∃` with small witnesses;
  - citation;
  - induction on ℕ, closing steps also by congruence from the hypothesis.
- **The `Init` snapshot** (`lib/src/native/init_snapshot.plcert`): 707
  declarations, proofs included, re-checked by the kernel on every native
  build.
- **The certificate writer** (`lib/src/kernel/kernel_writer.dart`) writes
  `PLCERT 1` from Dart. Terms are shared by identity, so binder infos are
  never merged.
- **Automation benchmark:** a native column. 16 of 41 obligations are
  proved and verified with no Lean (`test/native/native_benchmark_test.dart`,
  run in the non-Lean CI job).
- **Manifest:** an `unproved` map says why each obligation needs Lean.
  `verify --offline` reports it.

## 0.6.0

Verification without Lean: proof certificates, re-checked down to `Init` by
ProofLang's own kernel.

- **ProofLang's kernel** (`lib/src/kernel/`). A type checker for Lean's core
  calculus, in Dart, in a layer that imports nothing else in the package.
  - **Levels:** exact equivalence and `≥`, by case analysis on `imax`.
  - **Reduction:** β, ζ and δ (lazy, by definitional height); ι with the K
    rule and structure η; quotients; and Lean's `Nat` literal arithmetic.
  - **Definitional equality:** proof irrelevance, η, structure η and
    unit-like types.
  - **Inductive types:** positivity and universe checks. The kernel
    *generates* each recursor and accepts a certificate's only if identical.
    Nested inductives are eliminated into auxiliary types, as Lean does,
    and type annotations are stripped from the recursors' locals.
  - **Fuel:** every reduction is metered, and running out is a rejection.
  - **Kernel pins:** the 254 declarations the kernel gives a meaning to
    (`Nat` and its literal arithmetic, `Bool`, `Eq`, the quotients, the
    standard axioms, and their meaning closure) must be exactly Lean's. A
    certificate cannot redefine `Nat.add` or declare `propext : False`.
  - **Strict input:** numbers are unsigned decimal, and the recursive and
    reflexive flags are computed, never taken from the certificate.
- **Certificates** (`PLCERT 1`, written by `ProofLangCertify.lean`). A
  theorem's proof and everything it depends on, down to `Init`,
  hash-consed and in dependency order.
  - `prooflang build --certify` writes `generated/certificate/`: the
    certificate, a manifest (each generated module's text hash, without the
    header, and each obligation's id), and the search scripts the build
    replayed.
  - `prooflang check-certificate <file>` checks a certificate on its own.
- **`prooflang verify --offline`.** It checks the certificate with the
  kernel, without Lean, Lake or Mathlib. The certificate's producer is not
  trusted.
  - Each obligation must be certified for exactly this generated source.
  - Its axioms are audited. A project axiom must state the ProofLang axiom.
  - Its statement must *mean* the ProofLang theorem (`link: hash`):
    - converted back through the importer, it has the theorem's semantic
      hash;
    - every library declaration in its meaning closure matches the
      **library pins**, which digest all 141,127 non-theorems of the
      standard library's Mathlib environment (reproducible with
      `tool/pin_library.dart`);
    - every project definition converts back to its ProofLang hash.
  - **Otherwise** (a recursive definition, a structure, an instance law,
    an unpinned constant) it fails, with `link: source` and an explanation.
    `--trust-elaboration` accepts it as Lean's elaboration of the source.
  - Records gain `checker` and `link`.
  - Strict results:
    - Euler: 18/18.
    - Euclid: 10/12 (its recursive `factorial`).
    - Benchmark: 18/23.

    With `--trust-elaboration`, all three verify in full.
- **CI:** the Lean job certifies the benchmark and both examples. A new job
  with *no Lean installed* verifies them with `verify --offline`.
- **Importer**, found by linking statements back:
  - Mathlib's set relations `≤`, `max` and `min`, at exactly the `Set`
    instances, read as `⊆`, `∪` and `∩`.
  - Standard-library constants with implicit and instance parameters
    (`Finset.prod`, `Finset.image`) map to their entries, instead of
    becoming externs.
  - `Set.ofPred` / `setOf` read as the set builder `{x : α | P}`.
  - Definitions converted back for linking take ProofLang's parameter
    count, since Lean does not record which λs were parameters.
- **Fix:** a project constant applied only to implicit arguments (`leaf` of
  `Tree(ℕ)`) is generated as `@Tree.leaf ℕ`. Before, Lean could not infer
  the argument and the theorem failed.
- **Docs:** `doc/independent_verification.md` (trust model, format, kernel,
  plan), the README and the roadmap.

## 0.5.0

Calculations, smarter search, a measured automation benchmark, the rest of
the core type system (universes, indexed and mutual inductives, coercions),
and an importer that handles universe-polymorphic Mathlib.

- **Proofs.**
  - **`calc:` chains.** Each line is a relation and a term, justified by an
    indented step (default `strategy automatic`). The terms are elaborated
    together, so numerals take the calculation's type. The chain must
    compose to the goal. It becomes a Lean `calc`, one plan per link
    (`language_spec.md` §6.2).
  - **Lemma discovery by shape.** `search` is offered the theorems whose
    conclusion matches the goal's (free variables as wildcards), for
    `apply`.
    - They are ranked by how many of their hypotheses the context supplies,
      then by specificity, at most 6.
    - A variables-only conclusion such as `p ≥ n` is offered only when the
      goal supplies all its hypotheses.
  - **Search script reuse.** `prooflang_search` echoes the obligation id in
    its found-message. The build stores each script in
    `generated/lean/.prooflang-search.json`, per toolchain, and the next
    build emits `first | (script; done) | (search)`. A found proof is
    replayed instead of searched again, and the search stays the fallback.
  - **Fix:** the search restores info trees along with each state, so
    linters no longer report on its abandoned trial steps.
  - **The automation benchmark** (`example/automation/`). One module per
    strategy, built from scratch in CI. The exact set each strategy closes
    is pinned: automatic 10/12, induction 8/9, simplify 8/9, search 7/8.
    The README table is checked by the test.
- **Language.**
  - **Notation:** `a ≡ b (mod n)` (`Nat.ModEq`, ASCII `===`) and postfix
    `n!` (`Nat.factorial`).
  - **`let x := v: body`**, with an optional type. It means the body with
    `v` substituted, with the same hash.
  - **Projections** `p.1`, `p.2` on pairs. `p.1.2` nests, because a number
    right after `.` is lexed as an index, not a decimal.
  - **The wildcard `_`** in `match` arms and binders: it matches and binds
    nothing, and is never in scope.
  - **Universes:** `Type(u)`, `Sort(max(u, v))`, `Type(u + 1)`. The
    generated Lean declares `universe u v`.
  - **Indexed families:** `inductive Vec(α: Type) → ℕ → Type:`, with
    constructor result types (`→ Vec(α, n + 1)`). In `match`, only the
    parameters are unified.
  - **`mutual inductive`** groups, generated as one `mutual … end` block.
  - **Termination:** `termination_by m` and `decreasing by: tactics` on a
    definition's trailing lines. Neither changes the hash.
  - **Implicit binders** accept `∈`: `{n ∈ ℕ}`.
  - **User coercions:** `coercion f` applies `f: A → B` wherever a `B` is
    expected and an `A` is given, chained into the number tower. It becomes
    a Lean `Coe` instance.
  - **`extern class`** names a Lean typeclass outside the prelude. Binders
    of its type are instance binders.
- **Standard library:** `choose`; `Injective`, `Surjective`, `Bijective`;
  `Associative`, `Commutative`; `Continuous`, `ContinuousAt`;
  `Matrix(m, n, R)`, `transpose` and `det`, with the `Fintype` and
  `DecidableEq` classes.
- **Importer.**
  - **Universe-polymorphic declarations** import, with levels printed as
    `Type(u)` / `Sort(…)`. A non-concrete `imax` is reported.
  - **Lean `let`** converts by substitution.
  - **Classes outside the prelude** import as `extern class`. The exporter
    closes over the constants' types, so `Max` is exported along with
    `Max.max`.
  - **`--all` keeps what checks.** Declarations whose printed form does not
    re-elaborate to their meaning are dropped and reported, with their
    dependents, instead of the import writing nothing.
  - **Fixes:**
    - Proofs cite `@_root_.Original`. A same-named generated theorem used
      to capture its own citation and fail as non-terminating.
    - Disambiguated names keep trailing primes last (`of_comp_iff_2'`).
    - Lean's `._unary`, `._mutual` and `._proof_` helpers are skipped.
    - Implicit and instance parameters after explicit ones are hidden in
      printed calls.
  - **Round trips:** `Nat.Dist` now imports all 21 theorems,
    `Nat.Factorial.Basic` 71 theorems and 2 definitions, and the
    universe-polymorphic `Logic.Function.Basic` 100 theorems. All are
    kernel-verified.
- **Examples.** `EuclidAutomated.prooflang` and `EulerAutomated.prooflang`
  state the same theorems as the hand-written versions (checked by hash)
  and prove them with claims, strategies and search.
  - Euclid is 32 lines against the Lean baseline's 50.
  - Euler is no shorter: its Finset steps stay cited.
  - Both COMPARISON.md tables gain an automated column and a proof-steps
    row, pinned by tests.
- **Docs:** the language spec (notation, `let`, projections, `_`,
  universes, indexed and mutual inductives, termination, coercions,
  `extern class`, `calc` §6.2), `proof_engine.md` (the shape index, script
  reuse), `type_system.md`, `lean_backend.md`, the roadmap and the README.

## 0.4.0

Proof automation (Phase 5), a richer language, more of the standard
library, and an importer for whole Mathlib modules.

- **Proofs.**
  - **Structured proofs.** `have name: P` claims are stated in ProofLang and
    type-checked, each justified by an indented step (default
    `strategy automatic`), with an optional closing step. Each claim is its
    own obligation; in Lean it becomes a `have … := by …`.
  - **`strategy induction(on = n)`**, on a parameter or a leading-`∀`
    variable. Each case unfolds the user definitions in the goal first.
  - **`strategy simplify(using = [l…])`** and **`rewrite(using = [l…])`**.
    Lemmas are ProofLang declarations or Lean names. List arguments `[…]`
    are new.
  - **The lemma index.** `simplify` without `using` uses earlier theorems
    whose left side is headed by a constant that occurs in the goal.
  - **`strategy search(depth, timeout)` is a real search.** It is a
    best-first tactic search inside Lean (`ProofLangSearch.lean`, shipped
    as a support module), over a tactic alphabet plus the indexed lemmas.
    It is ranked by remaining goals, and steps that close a goal cost no
    depth. The script it finds is reported (`PL4003`, with a `by:` hint)
    and stored in the verification record. Finding nothing is an error,
    never a `sorry`. `PL4002` (the old fallback) is retired.
- **Language.**
  - **Implicit parameters** `{α: Type}` are inferred at each use.
    **Auto-bound type variables:** an unbound Greek letter in a signature
    becomes `{α: Type}`.
  - **User typeclasses**, written `class Name(params): …`. Instances become
    Lean `instance`s, found by instance search. Fields are global functions
    (`op(unit, a)`, or `MyMonoid.op`), and a binder of class type is an
    instance binder.
  - **`inductive` declarations** with constructors (`leaf`,
    `node(l: Tree(α), v ∈ α, r: Tree(α))`). Constructors are functions with
    implicit parameters, and `match` takes constructor patterns.
  - **Relation chains**: `0 < x ≤ 1` means `0 < x ∧ x ≤ 1`, for chains that
    point one way.
  - **Set image** `{f(x) | x ∈ S}` maps to `Finset.image` / `Set.image`.
  - **Sequence indexing** `a[i]` means `a(i)`.
  - `class`, `inductive`, `have`, `prod` and `sum` are soft keywords.
- **Standard library.**
  - **NumberTheory:** `Prime`, `Coprime`, `ModEq`, `totient`/`φ`,
    `divisors`, `factorial`.
  - **Analysis:** `Filter`, `atTop`, `nhds`, `Tendsto`, plus the `Preorder`
    and `TopologicalSpace` classes.
  - An `extern` naming the same Lean constant, with the same type, as a std
    entry has that entry's identity.
- **Importer.**
  - **Definitions:** a convertible body becomes a ProofLang `definition`.
    Lean's compiled recursion or matching falls back to an `extern`, and a
    definition the prelude provides is not redeclared.
  - Externs keep **implicit parameters**, and instance parameters of prelude
    classes.
  - **`import-lean <Module> --all`** imports every theorem and definition
    the module declares, skipping generated declarations.
  - **The Lean → ProofLang → Lean round-trip suite** covers
    `Mathlib.Data.Nat.Dist` (20 theorems) and `Mathlib.Data.Nat.Factorial.
    Basic` (71). Every theorem kernel-verifies through ProofLang.
  - A mismatched self-check now prints the generated text, and unprintable
    names are reported instead of crashing.
- **Fixes.**
  - Finite filters and images over user-defined predicates compile
    (`open Classical`).
  - The importer classified hypotheses over std predicates
    (`h: Coprime(x, n)`) as data; the self-check caught it.
  - Constants applied only to implicit arguments print without
    parentheses in Lean.
- **Examples.**
  - The Euclid and Euler imports now use the standard library. The Euclid
    hash moved to `pl1:1f55b3e1…2231`, with the identity it pins unchanged.
  - Euler states its permutation step with set image, and uses the
    prelude's `Prime`.

## 0.3.0

Finite sets and big operators, demonstrated on Euler's theorem
(`example/lean_to_prooflang/euler/COMPARISON.md`).

- **Finite sets.**
  - `Finset(α)`, `range(n)` and `card(S)` are added to the prelude.
  - `{x ∈ S | P}` over a `Finset` is again a `Finset` (`Finset.filter`).
  - Membership, bounded binders and `⊆ ∪ ∩ \` work on `Finset` as on `Set`,
    and each keeps its operand's type.
- **Big operators** `∏ x ∈ S: f(x)` and `∑ x ∈ S: f(x)`, with ASCII
  spellings `prod` and `sum`, map to `Finset.prod` and `Finset.sum`.
  - The ASCII spellings are soft keywords, so a definition named `sum` still
    works.
  - A big operator over a `Set` is a type error (`PL3010`).
- **`gcd(a, b)`** is added to the prelude, mapped to `Nat.gcd`.
- **Euler example.**
  - Mathlib's `Nat.ModEq.pow_totient` is imported.
  - The theorem is proved again elementarily, both in plain Lean and in
    ProofLang with textbook definitions, and Fermat's little theorem is
    derived from it.
  - A bridge module proves the textbook statement with Mathlib's
    group-theoretic theorem, so the kernel checks that the definitions agree.
  - Everything is kernel-verified, 9 of 9 obligations, and the measurements
    are pinned by a test.
- The comparison metrics and the baseline compile-and-audit check are now
  shared test helpers (`test/example/comparison_metrics.dart`,
  `test/lean/baseline_support.dart`).

## 0.2.0

A first Lean → ProofLang importer, and the language features it needs,
demonstrated end to end on Euclid's theorem from Mathlib
(`example/lean_to_prooflang/euclid/COMPARISON.md`).

- **`prooflang import-lean <Module> --decl <name>`** imports Lean/Mathlib
  theorems as ProofLang.
  - A Lean-side exporter (`lib/src/importer/ProofLangExport.lean`) writes the
    elaborated `Expr`s. They are converted to ProofLang IR, with Lean's
    notation constants and instance arguments mapped back to operators, and
    printed as readable ProofLang, e.g. `∃ p ≥ n: NatPrime(p)`.
  - **Every import is self-checked:** the printed file is elaborated again and
    must reproduce the converted semantic hashes, or nothing is written.
  - Proofs cite the original, so `prooflang verify` has Lean confirm that the
    ProofLang statement is the Lean theorem.
  - This is a minimal importer. Only theorems are imported, and universe
    polymorphism, implicit-parameter constants, `let` and projections are
    reported as unsupported, never approximated.
- **`extern` declarations:**
  `extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime from Mathlib.Data.Nat.Prime.Defs`
  names an existing Lean constant with a ProofLang type, so statements can
  mention Mathlib.
  - The generated Lean makes Lean check the declared type, and a wrong
    signature fails the module.
  - References are written as the Lean name, and the `from` module is
    imported.
  - `extern` is a soft keyword, so existing identifiers named `extern` still
    work.
- **Relation binders:** `∀ ε > 0: P`, `∃ p ≥ n: P` (also `<`, `≤`, `≠`, `∉`
  and `⊆`). They mean exactly what Lean's binder predicates mean, and have the
  same semantic hash as the spelled-out form.
- **`import lean <Module>`** names a Lean module that the generated Lean
  imports, for lemmas used by `by:` proofs. ProofLang's module system ignores
  it.
- **Verification is stricter.** A Lean error in a definition, structure,
  instance or extern check now fails every obligation in its module. Before,
  only errors inside a theorem's own lines failed anything. For definitions,
  Lean's `sorryAx` error recovery already caught dependent theorems. For a
  mis-typed `extern`, though, a theorem using it could have verified under a
  wrong ProofLang reading.
- **The Euclid example**, all kernel-verified and pinned by tests:
  - the Mathlib import
  - a self-contained Lean 4 baseline
  - a ProofLang version with the textbook definition of prime
  - `prime_iff`, a verified proof that this definition equals Mathlib's
    `Nat.Prime`
  - `euclid_mathlib`, whose semantic hash is identical to the imported
    theorem's

  The measured comparison shows ProofLang is **not shorter** on this example
  (68 lines and 488 tokens, against Lean's 50 and 473). Its proofs need
  induction, which proof automation does not do yet (Phase 5).

## 0.1.1

- **CI no longer runs on the deprecated Node 20.** `actions/checkout` moved
  from `v4` to `v7`, which runs on Node 24. GitHub was warning on every run
  that Node 20 actions are being phased out. `dart-lang/setup-dart@v1`
  already runs on Node 24 and is unchanged. Nothing else changed: the
  compiler, the generated Lean (apart from the version in its header) and
  verification results are the same as in 0.1.0.

## 0.1.0

First release: Phases 0–3. ProofLang sources are parsed, resolved across
modules, type-checked into a typed IR, compiled to Lean 4 + Mathlib, and
**kernel-verified**. All 23 obligations of the 20-example benchmark, and the
multi-module example project, verify against Lean 4.36.0 with Mathlib
`v4.36.0`.

Phase 3:

- **`prooflang build` and `prooflang verify`.** These check the sources,
  generate Lean, compile each module with Lean and audit every proof with
  `#print axioms`.
  - Each obligation is reported as `✓ verified`, `✗ failed` (with Lean's
    reason) or `○ open` (no proof).
  - `verify` exits non-zero unless everything is verified.
  - Records are written to `.prooflang/verification.json` and are tied to the
    obligation's semantic hash and the toolchain identity.
- **Nothing false is ever marked verified.** A proof counts only if it
  compiled with no errors and its axioms are Lean's standard three
  (`propext`, `Classical.choice`, `Quot.sound`) plus ProofLang axioms
  explicitly declared with `axiom`. A declared axiom is reported as an
  assumption. `sorry` (including Lean's error recovery) is caught through
  `sorryAx`. A test suite pins all of this against real Lean: false theorems,
  `sorry`, missing proofs and broken imports.
- **Lean errors point into the ProofLang source.** Inside a `by:` block the
  error points at the exact token the author wrote, e.g. `hxy` in
  `exact hg (hf hxy)`. Elsewhere it points at the declaration. Each Lean file
  has a source-map sidecar.
- **Deterministic Lean generation.** One module per file, with sorted
  imports and `autoImplicit` off, so an unknown name is an error rather than
  a silent new variable. Instance laws are separate theorems, verified one by
  one. Golden tests compare the output byte for byte.
- **Proofs.** `by:` blocks are passed through verbatim. `strategy automatic`
  first tries direct resolution (an identical earlier theorem), then a
  tactic portfolio (`rfl … aesop`). `strategy search` uses the portfolio
  until Phase 5 and says so (`PL4002`).
- **Fast.** Each file imports only the Mathlib modules it uses: about 1.5 s
  per Lean run, against about 40 s for `import Mathlib`. Modules compile in
  parallel. A content-keyed cache makes a no-op rebuild run no Lean at all.
  The generated Lake project shares an existing Mathlib build (with
  `--lean-packages` or `PROOFLANG_LEAN_PACKAGES`) instead of cloning about
  8 GB, and plain `lake build` works on it.
- **Mathlib is found automatically.** When no Mathlib is set, `build` and
  `verify` look in `<cache>/prooflang/mathlib-v4.36.0`: `~/Library/Caches`
  (macOS), then `$XDG_CACHE_HOME`, then `~/.cache`, or `%LOCALAPPDATA%` on
  Windows.
  - They print which copy they used and how it was found.
  - A copy with another Mathlib version is skipped with a note.
  - If none is found, the error lists every folder checked.
  - `--lean-packages`, `PROOFLANG_LEAN_PACKAGES` and `[lean] packages` still
    take precedence.
- **More commands:** `compile <file> --target lean`, `export-lean` and
  `explain <name>`. `explain` shows a declaration's statement, hash,
  dependencies, generated Lean and verification status.
- **Library:** `package:prooflang/prooflang_io.dart` adds the parts that
  need `dart:io` (the project writer, the driver and the build). The main
  library stays web-safe.
- **Fixed during development:**
  - Errors inside multi-line tactic blocks mapped one line too early: the
    tactic span started at `by`, not at the text.
  - A std import (`Mathlib.Data.Real.Basic`) was deprecated, which only a
    warning revealed. A test now compiles every std entry and fails on any
    deprecation.
  - Two benchmark tactics were wrong, and Lean caught them.

Phase 2:

- **Elaboration to a typed IR.** Every declaration form becomes
  backend-independent IR terms. Bound variables are de Bruijn indices, so
  renaming one never changes a term. Specifically:
  - Theorems keep their context of variables, named or generated (`h₁`)
    hypotheses, and instance binders (`[inst: Group(G)]`).
  - Structures get their laws as `Prop` fields, and inherit the fields of
    `extends` parents.
  - Every theorem, and every law of every instance, produces a **proof
    obligation**. A theorem with no `proof` is reported as open
    (`PL2018`, info) and can never be marked verified.
- **Type checking that defers to Lean.** Inference is bidirectional, with
  metavariables:
  - Numerals take the type of their context and default to ℕ. Decimals
    default to ℝ.
  - Numeric coercions (ℕ → ℤ → ℚ → ℝ → ℂ) are inserted as `↑`.
  - Parameter types of a `λ` come from its expected type.
  - `→` means implication between propositions and the function type
    between types.
  - `x ∈ T` binds over a type and `x ∈ S` bounds over a set.

  What the checker cannot decide becomes `_`, left for Lean, with a
  `PL3900` info. It never guesses. Errors point at the source (`PL3xxx`),
  e.g. *expected a proposition, but 'x + 1' has type ℕ*.
- **Modules and projects.** `prooflang.toml` is read (a strict TOML subset
  that rejects what it cannot parse). Imports are followed and elaborated
  in dependency order. Reported as errors: unknown modules, import cycles
  (with the whole chain), ambiguous names (both candidates named), and
  header/path mismatches. Qualified names (`A.k`) resolve. A module with
  parse errors is not elaborated, and neither are its importers, so a
  syntax error never cascades into semantic noise.
- **Semantic hashes** (`pl1:<sha-256>`). They ignore the context/∀ split,
  binder names, hypothesis names, operator spelling, `>`/`<` orientation,
  `≠`/`¬ =`, bounded quantifiers and the declaration's own name. A
  referenced definition is hashed by identity, not name. A suite pins pairs
  that must and must not share a hash.
- **`IrValidator`.** An independent re-derivation of types that checks the IR
  invariants (closed terms, known constants, well-typed applications,
  propositions where required) on every benchmark module.
- **CLI.**
  - `check` now runs the parse, semantic and type phases, and `--info` shows
    open obligations and types deferred to Lean.
  - `inspect --format ir | dependencies | obligations` prints versioned JSON.
    The obligations format gives each sequent in readable form (implicit
    arguments hidden) and as IR, so an AI agent can work on a goal without
    reading Lean.
- **Fixed during development:**
  - IR terms holding lists (set literals, tuples, matches) compared their
    lists by identity, so two equal set literals were unequal. The JSON
    round-trip test caught it, and a regression test now pins it.
  - A metavariable solved after its binder closed could leak a local
    variable out of scope. Metavariables are now always instantiated before
    abstraction, at a single choke point.

Phases 0 and 1:

- **Specification (`doc/`).** These documents define the language and
  compiler before the code that implements them:
  - architecture
  - language spec and grammar (edition 1)
  - semantic model
  - type system
  - IR
  - Lean backend and importer strategy
  - proof engine
  - roadmap with a task breakdown
  - testing strategy
  - risks

  The Lean toolchain was probed: Lean 4.36.0 and Mathlib `v4.36.0` (commit
  `fc4f59e`). The probe confirmed that the axiom audit behind "verified" works
  as designed.
- **Lexer with layout.** Indentation produces INDENT and DEDENT tokens. Line
  breaks inside brackets, and after a binary operator, continue the line. Every
  Unicode operator has an ASCII spelling (`∀`/`forall`, `→`/`->`, `∈`/`in`, …)
  that lexes to the same token kind. `by:` blocks are captured verbatim as Lean
  tactic text, so ProofLang never reinterprets Lean.
- **Parser.** A Pratt parser handles expressions, with the precedence table from
  the spec. Chained relations such as `0 < x < 1` are rejected, with a hint to
  write a conjunction. Recursive descent handles the declarations:
  - `definition`
  - `theorem`, including the `given:` / `prove:` form
  - `proof`, as `strategy …` or `by:`
  - `structure` with `laws:`
  - `instance`
  - `law`
  - `axiom`

  The parser recovers at declarations and at lines within blocks, so one run
  reports every broken declaration rather than only the first.
- **Immutable AST.** Every node carries its source span. Equality is
  structural and ignores spans, and the same field data drives the golden
  dumps. A canonical printer reproduces any AST. The parse → print → parse
  round trip is tested over all examples.
- **Diagnostics.** Codes are stable (`PL1xxx` for parsing) and each one names
  the compiler phase that produced it. Diagnostics render as Rust-style text
  with a caret, or as versioned JSON for tools and AI agents. Columns count
  code points, so `ℝ` and `𝔽` each take one column.
- **CLI:**
  - `prooflang check <file|dir>`, with `--format text|json`
  - `prooflang inspect <file> --format tokens|ast`
- **Benchmark.** 20 examples in `example/benchmark/` covering arithmetic, logic,
  functions, sets and algebra. All of them parse and round-trip.
