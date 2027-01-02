// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';

/// What Mathlib's constants are by definition at what others build, one equation
/// each (since 0.160.0; before, a function of the unifier each): `(F ⋙ G).obj
/// X ⇒ G.obj (F.obj X)`. Each holds by `rfl`, and Lean checks every one
/// (`test/lean/definition_equations_test.dart`), at any arguments: a rule that
/// depends on more than the form of the term, as on no other instance being in
/// scope, is none of these.
///
/// An equation is written as Lean's terms with every argument explicit and in
/// Lean's order, `(Name a b …)` for `@Name a b …`:
/// - `?x` is any term, the same wherever it is written again on the right;
/// - `_` is any term on the left, and on the right one left for the others to
///   tell;
/// - a name alone is a constant, and a number that numeral, on the left only;
/// - `[Name a b …]` is an instance, which a term may leave to search: on the left
///   it is that one, or one left where no local instance is found before it; on
///   the right it is left.
///
/// The importer keeps these constants folded, as Mathlib's statements have them,
/// or cannot write what they unfold to.
final List<String> definitionEquations = [
  // The identity functor, and a composition.
  '($_functor.obj _ _ _ _ ($_functor.id _ _) ?X) ⇒ ?X',
  '($_functor.map _ _ _ _ ($_functor.id _ _) _ _ ?f) ⇒ ?f',
  '($_functor.obj _ _ _ _ ($_functor.comp ?C ?c ?D ?d ?E ?e ?F ?G) ?X)'
      ' ⇒ ($_functor.obj ?D ?d ?E ?e ?G ($_functor.obj ?C ?c ?D ?d ?F ?X))',
  '($_functor.map _ _ _ _ ($_functor.comp ?C ?c ?D ?d ?E ?e ?F ?G) ?X ?Y ?f)'
      ' ⇒ ($_functor.map ?D ?d ?E ?e ?G'
      ' ($_functor.obj ?C ?c ?D ?d ?F ?X) ($_functor.obj ?C ?c ?D ?d ?F ?Y)'
      ' ($_functor.map ?C ?c ?D ?d ?F ?X ?Y ?f))',
  // A constant functor: of any shape, and the one an object over or under
  // another maps to.
  '($_functor.obj _ _ _ _ ($_functor.obj _ _ _ _ ($_functor.const _ _ _ _) ?X)'
      ' _) ⇒ ?X',
  '($_functor.obj _ _ _ _ ($_functor.fromPUnit _ _ ?X) _) ⇒ ?X',
  // The diagrams of a pullback, `f : X ⟶ Z` and `g : Y ⟶ Z`, and of a pushout,
  // `f : X ⟶ Y` and `g : X ⟶ Z`, at each of their points, which Mathlib's
  // abbreviations name too.
  for (final (diagram, shape, middle, (left, right, center)) in [
    ('cospan', 'Cospan', 'one', ('?X', '?Y', '?Z')),
    ('span', 'Span', 'zero', ('?Y', '?Z', '?X')),
  ])
    for (final (at, point) in [
      ('$_limits.Walking$shape.left', left),
      ('(Option.some _ $_limits.WalkingPair.left)', left),
      ('$_limits.Walking$shape.right', right),
      ('(Option.some _ $_limits.WalkingPair.right)', right),
      ('$_limits.Walking$shape.$middle', center),
      ('(Option.none _)', center),
    ])
      '($_functor.obj _ _ _ _ ($_limits.$diagram _ _ ?X ?Y ?Z _ _) $at)'
          ' ⇒ $point',
  for (final (diagram, first, second) in [
    ('cospan', 'WalkingCospan.Hom.inl', 'WalkingCospan.Hom.inr'),
    ('span', 'WalkingSpan.Hom.fst', 'WalkingSpan.Hom.snd'),
  ]) ...[
    '($_functor.map _ _ _ _ ($_limits.$diagram _ _ _ _ _ ?f _) _ _ '
        '$_limits.$first) ⇒ ?f',
    '($_functor.map _ _ _ _ ($_limits.$diagram _ _ _ _ _ _ ?g) _ _ '
        '$_limits.$second) ⇒ ?g',
  ],
  // The point and the arrow of a fork of one arrow.
  for (final (fork, kernel, part, point) in [
    ('Fork.ofι', 'KernelFork.ofι', 'Fork.ι', 'Cone.pt'),
    ('Cofork.ofπ', 'CokernelCofork.ofπ', 'Cofork.π', 'Cocone.pt'),
  ])
    for (final made in [
      '($_limits.$fork _ _ _ _ _ _ ?P ?a _)',
      '($_limits.$kernel _ _ _ _ _ _ ?P ?a _)',
    ]) ...[
      '($_limits.$point _ _ _ _ _ $made) ⇒ ?P',
      '($_limits.$part _ _ _ _ _ _ $made) ⇒ ?a',
    ],
  for (final (fork, kernel, legs, at) in [
    ('Fork.ofι', 'KernelFork.ofι', 'Cone.π', 'zero'),
    ('Cofork.ofπ', 'CokernelCofork.ofπ', 'Cocone.ι', 'one'),
  ])
    for (final made in [fork, kernel])
      '(CategoryTheory.NatTrans.app _ _ _ _ _ _ '
          '($_limits.$legs _ _ _ _ _ ($_limits.$made _ _ _ _ _ _ _ ?a _)) '
          '$_limits.WalkingParallelPair.$at) ⇒ ?a',
  // A function on a sum, at each side.
  '(Sum.elim _ _ _ ?f _ (Sum.inl _ _ ?a)) ⇒ (?f ?a)',
  '(Sum.elim _ _ _ _ ?g (Sum.inr _ _ ?b)) ⇒ (?g ?b)',
  // A functor at a monoid or a group object is one on what it is at the object.
  for (final (objects, map) in [
    ('Mon', 'mapMon'),
    ('AddMon', 'mapAddMon'),
    ('Grp', 'mapGrp'),
    ('AddGrp', 'mapAddGrp'),
  ])
    '($_ct.$objects.X _ _ _ ($_functor.obj _ _ _ _'
        ' ($_functor.$map ?C ?c ?m ?D ?d _ ?F _) ?A))'
        ' ⇒ ($_functor.obj ?C ?c ?D ?d ?F ($_ct.$objects.X ?C ?c ?m ?A))',
  // `F ⊠ G`, at a pair: the product of what the two are at its components.
  '($_functor.obj _ _ _ _'
      ' ($_ct.MonoidalCategory.externalProduct ?J ?K ?C ?j ?k ?c ?m ?F ?G) ?X)'
      ' ⇒ ($_ct.MonoidalCategoryStruct.tensorObj ?C ?c'
      ' [$_ct.MonoidalCategory.toMonoidalCategoryStruct ?C ?c ?m]'
      ' ($_functor.obj ?J ?j ?C ?c ?F (Prod.fst ?J ?K ?X))'
      ' ($_functor.obj ?K ?k ?C ?c ?G (Prod.snd ?J ?K ?X)))',
  // An identity pseudofunctor and a composition of two, at objects, at arrows
  // and at arrows between these.
  for (final (identity, composition, first, second) in [
    (
      _prelaxOf('_ _ _ _ ($_pseudofunctor.id _ _)'),
      _prelaxOf('_ _ _ _ ($_pseudofunctor.comp ?B ?b ?C ?c ?D ?d ?F ?G)'),
      _prelaxOf('?B ?b ?C ?c ?F'),
      _prelaxOf('?C ?c ?D ?d ?G'),
    ),
    (
      '($_ct.PrelaxFunctor.id _ _)',
      '($_ct.PrelaxFunctor.comp _ _ _ _ _ _ ?F ?G)',
      '?F',
      '?G',
    ),
  ])
    for (final (does, unknown) in [
      (_prefunctorObj, '?X'),
      (_prefunctorMap, '?f'),
      (_transformation, '?η'),
    ]) ...[
      '${does(identity, unknown)} ⇒ $unknown',
      '${does(composition, unknown)}'
          ' ⇒ ${does(second, does(first, unknown))}',
    ],
  // What an oplax or a lax functor forgets of a pseudofunctor.
  for (final (kind, made) in [
    ('OplaxFunctor', 'toOplax'),
    ('LaxFunctor', 'toLax'),
  ])
    '($_ct.$kind.toPrelaxFunctor _ _ _ _'
        ' ($_pseudofunctor.$made ?B ?b ?C ?c ?F))'
        ' ⇒ ($_pseudofunctor.toPrelaxFunctor ?B ?b ?C ?c ?F)',
  // The functor of an arrow of `Cat`, at an identity and at a composition, in the
  // category or in the bicategory it is.
  for (final instance in [
    '$_ct.Category.toCategoryStruct $_ct.Cat $_ct.Cat.category',
    '$_ct.Bicategory.toCategoryStruct $_ct.Cat $_ct.Cat.bicategory',
  ]) ...[
    '($_ct.Cat.Hom.toFunctor ?A ?C'
        ' ($_ct.CategoryStruct.comp _ [$instance] _ ?B _ ?F ?G))'
        ' ⇒ ($_functor.comp _ _ _ _ _ _ ($_ct.Cat.Hom.toFunctor ?A ?B ?F)'
        ' ($_ct.Cat.Hom.toFunctor ?B ?C ?G))',
    '($_ct.Cat.Hom.toFunctor ?A _ ($_ct.CategoryStruct.id _ [$instance] _))'
        // Its category, `Cat.str ?A`, is left: where that is declared it is no
        // constant of another module (since 0.162.0).
        ' ⇒ ($_functor.id ($_ct.Bundled.α _ ?A) _)',
    // And what that functor does to an object and to an arrow (since 0.162.0),
    // for a module that mentions neither the identity nor a composition.
    for (final (made, object, arrow) in [
      ('($_ct.CategoryStruct.id _ [$instance] _)', '?X', '?f'),
      (
        '($_ct.CategoryStruct.comp _ [$instance] ?A ?B ?C ?F ?G)',
        '($_functor.obj _ _ _ _ ($_ct.Cat.Hom.toFunctor ?B ?C ?G)'
            ' ($_functor.obj _ _ _ _ ($_ct.Cat.Hom.toFunctor ?A ?B ?F) ?X))',
        '($_functor.map _ _ _ _ ($_ct.Cat.Hom.toFunctor ?B ?C ?G)'
            ' ($_functor.obj _ _ _ _ ($_ct.Cat.Hom.toFunctor ?A ?B ?F) ?X)'
            ' ($_functor.obj _ _ _ _ ($_ct.Cat.Hom.toFunctor ?A ?B ?F) ?Y)'
            ' ($_functor.map _ _ _ _ ($_ct.Cat.Hom.toFunctor ?A ?B ?F)'
            ' ?X ?Y ?f))',
      ),
    ]) ...[
      '($_functor.obj _ _ _ _ ($_ct.Cat.Hom.toFunctor _ _ $made) ?X)'
          ' ⇒ $object',
      '($_functor.map _ _ _ _ ($_ct.Cat.Hom.toFunctor _ _ $made) ?X ?Y ?f)'
          ' ⇒ $arrow',
    ],
  ],
  // A formal coproduct: its arrows, and what one object alone is of.
  '(Quiver.Hom ($_formal ?C) [$_ct.CategoryStruct.toQuiver ($_formal ?C)'
      ' ($_ct.Category.toCategoryStruct ($_formal ?C) ($_formal.category ?C ?c))]'
      ' ?X ?Y) ⇒ ($_formal.Hom ?C ?c ?X ?Y)',
  '($_formal.obj _ ($_functor.obj _ _ _ _ ($_formal.incl _ _) ?X) _) ⇒ ?X',
  // What its arrows do to indices, and the coproduct of a family of them, over
  // the pairs of an index of the family and one of that member.
  '($_formal.Hom.f _ _ _ _ ($_ct.CategoryStruct.id _'
      ' [$_ct.Category.toCategoryStruct ($_formal ?C) ($_formal.category ?C ?c)]'
      ' _) ?i) ⇒ ?i',
  '($_formal.Hom.f _ _ _ _ ($_ct.CategoryStruct.comp _'
      ' [$_ct.Category.toCategoryStruct ($_formal ?C) ($_formal.category ?C ?c)]'
      ' ?X ?Y ?Z ?f ?g) ?i)'
      ' ⇒ ($_formal.Hom.f ?C ?c ?Y ?Z ?g ($_formal.Hom.f ?C ?c ?X ?Y ?f ?i))',
  for (final (component, index) in [('fst', '?i'), ('snd', '?x')])
    '(Sigma.$component _ _ ($_formal.Hom.f _ _ _ _ ($_limits.Cofan.inj _ _ _ _'
        ' ($_formal.cofan _ _ _ _) ?i) ?x)) ⇒ $index',
  '($_formal.obj _ ($_limits.Cocone.pt _ _ _ _ _ ($_formal.cofan ?C _ ?A ?f))'
      ' ?p) ⇒ ($_formal.obj ?C (?f (Sigma.fst ?A _ ?p)) (Sigma.snd ?A _ ?p))',
  // The object over `Y` a chosen pullback along `f : Y ⟶ X` gives for one over
  // `X`, where the choice is one of Mathlib's.
  for (final (choice, object) in [
    ('iso _ _ _ _ _', '?Z'),
    ('isoInv _ _ _ _ _', '?Z'),
    ('cartesianMonoidalCategoryFst ?C ?c ?m ?X ?Y', '⊗ ?Z ?Y'),
    ('cartesianMonoidalCategorySnd ?C ?c ?m ?X ?Y', '⊗ ?X ?Z'),
    ('cartesianMonoidalCategoryToUnit ?C ?c ?m ?X _', '⊗ ?Z ?X'),
  ])
    '($_ct.Comma.left ${_any(8)} ($_functor.obj _ _ _ _'
        ' ($_chosen.pullback _ _ _ _ _ ($_chosen.$choice)) ?Z)) ⇒ '
        '${_cartesian(object)}',
  // And that object whole, with its arrow (since 0.162.0), where the module has
  // what it is written by: `Z.hom ≫ f⁻¹`, `Z.hom ▷ Y`, `X ◁ Z.hom` and the
  // second projection of `Z ⊗ X`.
  for (final (choice, base, over, source, arrow) in [
    for (final (name, from, to, back) in [
      ('iso', '?X', '?Y', 'inv'),
      ('isoInv', '?Y', '?X', 'hom'),
    ])
      (
        '$name ?C ?c ?Y ?X ?f',
        from,
        to,
        '?Z',
        '$_ct.CategoryStruct.comp ?C [$_ct.Category.toCategoryStruct ?C ?c]'
            ' ?Z $from $to ?h ($_ct.Iso.$back ?C ?c ?Y ?X ?f)',
      ),
    (
      'cartesianMonoidalCategoryFst ?C ?c ?m ?X ?Y',
      '?X',
      '⊗ ?X ?Y',
      '⊗ ?Z ?Y',
      '$_ct.MonoidalCategoryStruct.whiskerRight ?C ?c $_tensorOf ?Z ?X ?h ?Y',
    ),
    (
      'cartesianMonoidalCategorySnd ?C ?c ?m ?X ?Y',
      '?Y',
      '⊗ ?X ?Y',
      '⊗ ?X ?Z',
      '$_ct.MonoidalCategoryStruct.whiskerLeft ?C ?c $_tensorOf ?X ?Z ?Y ?h',
    ),
    (
      'cartesianMonoidalCategoryToUnit ?C ?c ?m ?X _',
      '',
      '?X',
      '⊗ ?Z ?X',
      '$_ct.SemiCartesianMonoidalCategory.snd ?C ?c [$_semiCartesian] ?Z ?X',
    ),
  ])
    '($_functor.obj _ _ _ _'
        ' ($_chosen.pullback _ _ _ _ _ ($_chosen.$choice)) ?Z)'
        ' ⇒ ($_ct.Over.mk ?C ?c ${_cartesian(over)} ${_cartesian(source)}'
        // `?h` is the arrow of `?Z` itself, whose point `?Z` stands for above.
        ' (${_cartesian(arrow).replaceAll('?h', '($_ct.Over.hom ?C ?c $base ?Z)')}))',
  '($_chosen.pullback _ _ _ _ _ ($_chosen.id ?C ?c ?X))'
      ' ⇒ ($_functor.id ($_ct.Over ?C ?c ?X) _)',
  '($_chosen.pullback _ _ _ _ _ ($_chosen.comp ?C ?c ?X ?Y ?Z ?f ?g ?p ?q))'
      ' ⇒ ($_functor.comp _ _ _ _ _ _ ($_chosen.pullback ?C ?c ?Y ?Z ?g ?q)'
      ' ($_chosen.pullback ?C ?c ?X ?Y ?f ?p))',
  // An object with an action of `G`: a functor from the category of one object
  // whose arrows are the elements of `G`.
  '(Quiver.Hom ($_ct.SingleObj ?G) [$_ct.CategoryStruct.toQuiver _'
      ' ($_ct.Category.toCategoryStruct _ ($_ct.SingleObj.category ?G ?m))]'
      ' _ _) ⇒ ?G',
  '(Action.V _ _ _ _ (Action.leftRegular ?G _)) ⇒ ?G',
  '(Action.V _ _ _ _ (Action.ofMulAction _ ?H _ _)) ⇒ ?H',
  '(Action.V _ _ _ _ (Action.trivial _ _ _ _ ?X)) ⇒ ?X',
  '(Action.V _ _ _ _ ($_functor.obj _ _ _ _'
      ' ($_functor.mapAction ?V ?v ?W ?w ?F ?G ?m) ?M))'
      ' ⇒ ($_functor.obj ?V ?v ?W ?w ?F (Action.V ?V ?v ?G ?m ?M))',
  for (final functor in [
    '(Action.FunctorCategoryEquivalence.functor _ _ _ _)',
    '($_ct.Equivalence.functor _ _ _ _'
        ' (Action.functorCategoryEquivalence _ _ _ _))',
  ])
    '($_functor.obj _ _ _ _ ($_functor.obj _ _ _ _ $functor ?M) _)'
        ' ⇒ (Action.V _ _ _ _ ?M)',
  for (final functor in [
    '(Action.FunctorCategoryEquivalence.inverse ?V ?v ?G ?m)',
    '($_ct.Equivalence.inverse _ _ _ _'
        ' (Action.functorCategoryEquivalence ?V ?v ?G ?m))',
  ])
    '(Action.V _ _ _ _ ($_functor.obj _ _ _ _ $functor ?F))'
        ' ⇒ ($_functor.obj ($_ct.SingleObj ?G) _ ?V ?v ?F PUnit.unit)',
  // A complex of one object, in degree 0.
  for (final complex in ['ChainComplex', 'CochainComplex'])
    '(HomologicalComplex.X _ _ _ _ _ ($_functor.obj _ _ _ _'
        ' ($complex.single₀ _ _ _ _) ?X) 0) ⇒ ?X',
  // Homology data carried along a functor: the functor at each of its parts.
  for (final (kind, objects, arrows) in [
    ('LeftHomologyData', ['K', 'H'], ['i', 'π']),
    ('RightHomologyData', ['Q', 'H'], ['p', 'ι']),
  ]) ...[
    for (final part in objects)
      '($_complex.$kind.$part _ _ _ _ ${_mappedData(kind)})'
          ' ⇒ ($_functor.obj ?C ?c ?D ?d ?F'
          ' ($_complex.$kind.$part ?C ?c ?z ?S ?h))',
    for (final part in arrows)
      '($_complex.$kind.$part _ _ _ _ ${_mappedData(kind)})'
          ' ⇒ ($_functor.map ?C ?c ?D ?d ?F _ _'
          ' ($_complex.$kind.$part ?C ?c ?z ?S ?h))',
  ],
  // A functor out of a sum or a join of two categories, on each side: at its
  // objects, and at its arrows, which are those of the side lifted.
  for (final (functor, left, right) in [
    (
      "($_functor.sum' ?A ?a ?B ?b ?E ?e ?F ?G)",
      '(Sum.inl _ _ ',
      '(Sum.inr _ _ ',
    ),
    (
      '($_ct.Join.mkFunctor ?A ?a ?B ?b ?E ?e ?F ?G _)',
      '($_ct.Join.left _ _ _ _ ',
      '($_ct.Join.right _ _ _ _ ',
    ),
  ])
    for (final (side, own) in [
      (left, '?A ?a ?E ?e ?F'),
      (right, '?B ?b ?E ?e ?G'),
    ]) ...[
      '($_functor.obj _ _ _ _ $functor $side?X)) ⇒ ($_functor.obj $own ?X)',
      '($_functor.map _ _ _ _ $functor $side?X) $side?Y) (ULift.up _ ?f))'
          ' ⇒ ($_functor.map $own ?X ?Y ?f)',
    ],
  // Two functors side by side, between joins.
  for (final (side, own) in [
    ('left', '?A ?a ?E ?e ?F'),
    ('right', '?B ?b ?D ?d ?G'),
  ])
    '($_functor.obj _ _ _ _'
        ' ($_ct.Join.mapPair ?A ?a ?B ?b ?E ?e ?D ?d ?F ?G)'
        ' ($_ct.Join.$side _ _ _ _ ?X))'
        ' ⇒ ($_ct.Join.$side ?E ?e ?D ?d ($_functor.obj $own ?X))',
  // The set of points of an open set, which is the set it is read as.
  '($_opens.carrier ?A ?a ?U)'
      ' ⇒ (SetLike.coe ($_opens ?A ?a) ?A [$_opens.instSetLike ?A ?a] ?U)',
  // A comma category with properties of its arrows, moved along a transformation,
  // or an isomorphism one way or the other: an object is the one moved without
  // the properties, with a proof that it has them.
  for (final (name, functor, along, oldSide, newSide) in [
    ('mapLeft', null, '?l', '?S₂', '?S₁'),
    ('mapLeft', 'functor', _sideOf('inv'), '?S₁', '?S₂'),
    ('mapLeft', 'inverse', _sideOf('hom'), '?S₂', '?S₁'),
    ('mapRight', null, '?l', '?S₁', '?S₂'),
    ('mapRight', 'functor', _sideOf('hom'), '?S₁', '?S₂'),
    ('mapRight', 'inverse', _sideOf('inv'), '?S₂', '?S₁'),
  ])
    '($_functor.obj _ _ _ _ ${_movedComma(name, functor)} ?X)'
        ' ⇒ ($_comma.mk $_bases ${_sidesOf(name, newSide)} ?P ?Q ?W'
        ' ($_functor.obj _ _ _ _ ($_functor.comp _ _ _ _ _ _'
        ' ($_comma.forget $_bases ${_sidesOf(name, oldSide)} ?P ?Q ?W ?q ?w)'
        ' ($_ct.Comma.$name'
        ' ${name == 'mapLeft' ? _bases : '?B ?b ?A ?a ?T ?t'}'
        ' ?R $newSide $oldSide $along)) ?X) _)',
  // The same without properties, whose objects stay.
  for (final name in ['mapLeft', 'mapRight'])
    for (final end in ['left', 'right'])
      '($_ct.Comma.$end ${_any(8)}'
          ' ($_functor.obj _ _ _ _ ($_ct.Comma.$name ${_any(10)}) ?X))'
          ' ⇒ ($_ct.Comma.$end ${_any(8)} ?X)',
  // Or to weaker properties: the two objects and the two arrows stay.
  for (final moved in _movedCommas) ...[
    for (final end in ['left', 'right']) ...[
      '($_ct.Comma.$end ${_any(8)} ($_comma.toComma ${_any(11)}'
          ' ($_functor.obj _ _ _ _ $moved ?X)))'
          ' ⇒ ($_ct.Comma.$end ${_any(8)} ($_comma.toComma ${_any(11)} ?X))',
      '($_ct.CommaMorphism.$end ${_any(10)} ($_comma.Hom.toCommaMorphism'
          ' ${_any(13)} ($_functor.map _ _ _ _ $moved _ _ ?f)))'
          ' ⇒ ($_ct.CommaMorphism.$end ${_any(10)}'
          ' ($_comma.Hom.toCommaMorphism ${_any(13)} ?f))',
    ],
  ],
  // A map of monoids restricted to a submonoid, at one of its elements (since
  // 0.162.0).
  for (final (map, classOf) in [
    ('MonoidHom', 'MulOneClass.toMulOne'),
    ('AddMonoidHom', 'AddZeroClass.toAddZero'),
  ])
    '(DFunLike.coe _ _ _ [$map.instFunLike _ ?N _ ($classOf ?N ?n)]'
        ' ($map.domRestrict ?M ?m ?N _ ?n _ _ ?f _) ?x)'
        ' ⇒ (DFunLike.coe _ ?M _ [$map.instFunLike ?M ?N ($classOf ?M ?m)'
        ' ($classOf ?N ?n)] ?f (Subtype.val ?M _ ?x))',
];

/// [count] terms of any kind, `_ _ …`.
String _any(int count) => List.filled(count, '_').join(' ');

const _ct = 'CategoryTheory';
const _chosen = 'CategoryTheory.ChosenPullbacksAlong';
const _complex = 'CategoryTheory.ShortComplex';
const _opens = 'TopologicalSpace.Opens';

/// The homology data `?h` of the short complex `?S` in `?C`, of [kind], carried to
/// `?D` along `?F`.
String _mappedData(String kind) =>
    '($_complex.$kind.map ?C ?D ?c ?d ?z _ ?S ?h ?F _ _)';

/// [object] of an object `?Z` over another: where its point is, or `⊗ a b`, the
/// product of the cartesian category `?C` of two, one of them that point.
String _cartesian(String object) {
  const point = '($_ct.Comma.left _ _ _ _ _ _ _ _ ?Z)';
  final read = object.replaceAll('?Z', point);
  return read.startsWith('⊗')
      ? '($_ct.MonoidalCategoryStruct.tensorObj ?C ?c'
            ' $_tensorOf${read.substring(1)})'
      : read;
}

/// The structure of the cartesian category `?C` that gives its projections, and
/// the one that gives its products.
const _semiCartesian =
    '$_ct.CartesianMonoidalCategory.toSemiCartesianMonoidalCategory ?C ?c ?m';
const _tensorOf =
    '[$_ct.MonoidalCategory.toMonoidalCategoryStruct ?C ?c'
    ' ($_ct.SemiCartesianMonoidalCategory.toMonoidalCategory ?C ?c'
    ' ($_semiCartesian))]';

const _formal = 'CategoryTheory.Limits.FormalCoproduct';
const _comma = 'CategoryTheory.MorphismProperty.Comma';

/// The three categories of a comma category, each with its structure.
const _bases = '?A ?a ?B ?b ?T ?t';

/// One side of the isomorphism `?e` from `?S₁` to `?S₂`.
String _sideOf(String name) => '($_ct.Iso.$name _ _ ?S₁ ?S₂ ?e)';

/// The two functors of a comma category that [name] (`mapLeft`, `mapRight`)
/// changes one of, [moved], and keeps the other, `?R`.
String _sidesOf(String name, String moved) =>
    name == 'mapLeft' ? '$moved ?R' : '?R $moved';

/// The functor [name] between comma categories with properties along `?l`, or the
/// one of its two that the equivalence along the isomorphism `?e` has as
/// [functor].
String _movedComma(String name, String? functor) {
  const given = '$_bases ?R ?P ?Q ?W ?q ?w ?S₁ ?S₂';
  return functor == null
      ? '($_comma.$name $given ?l _)'
      : '($_ct.Equivalence.$functor _ _ _ _'
            ' ($_comma.${name}Iso $given _ _ _ ?e))';
}

/// The functors between comma categories that change neither object, nor the two
/// arrows of an arrow.
final _movedCommas = [
  // {A} [_] {B} [_] {T} [_] (R) {P} {Q} {W} [_] [_] {L₁} {L₂} (l) (hl)
  for (final name in ['mapLeft', 'mapRight']) ...[
    '($_comma.$name ${_any(16)})',
    // … {L₁} {L₂} [_] [_] [_] (e)
    for (final side in ['functor', 'inverse'])
      '($_ct.Equivalence.$side _ _ _ _ ($_comma.${name}Iso ${_any(18)}))',
  ],
  // {A} [_] {B} [_] {T} [_] (L) (R) {P} {P'} {Q} {Q'} {W} {W'} and three proofs,
  // then four instances.
  '($_comma.changeProp ${_any(21)})',
];

const _pseudofunctor = 'CategoryTheory.Pseudofunctor';

/// The prelax functor of a pseudofunctor, given with its two bicategories.
String _prelaxOf(String arguments) =>
    '($_pseudofunctor.toPrelaxFunctor $arguments)';

/// What the prelax functor [functor] does to objects, arrows and arrows between
/// these, written as the projections are.
String _prelaxStruct(String functor) =>
    '($_ct.PrelaxFunctor.toPrelaxFunctorStruct _ _ _ _ $functor)';
String _prefunctorObj(String functor, String x) =>
    '(Prefunctor.obj _ _ _ _ ($_ct.PrelaxFunctorStruct.toPrefunctor'
    ' ${_any(6)} ${_prelaxStruct(functor)}) $x)';
String _prefunctorMap(String functor, String f) =>
    '(Prefunctor.map _ _ _ _ ($_ct.PrelaxFunctorStruct.toPrefunctor'
    ' ${_any(6)} ${_prelaxStruct(functor)}) _ _ $f)';
String _transformation(String functor, String arrow) =>
    '($_ct.PrelaxFunctorStruct.map₂ ${_any(6)} ${_prelaxStruct(functor)}'
    ' _ _ _ _ $arrow)';

const _functor = 'CategoryTheory.Functor';
const _limits = 'CategoryTheory.Limits';

/// Reads terms by [definitionEquations]. One for each `Unifier`, which gives it
/// what it knows of constants.
final class DefinitionEquations {
  /// A constant's Lean name, or null (`Unifier.leanNameOf`).
  final String? Function(ConstRef ref) leanNameOf;

  /// The module's extern of a Lean name, beside one it has, or null
  /// (`Unifier.siblingNamed`).
  final ConstRef? Function(ConstRef beside, String leanName)? siblingNamed;

  /// A term's weak-head normal form (`Unifier.whnf`).
  final IrTerm Function(IrTerm term) whnf;

  /// Whether an instance a term gives, at the type given, is the one of a Lean
  /// name, or is left to search where that finds it (`Unifier._isCategory`): what
  /// `[…]` asks. Null: none is.
  final bool Function(IrTerm instance, IrTerm type, String leanName)?
  isInstance;

  const DefinitionEquations({
    required this.leanNameOf,
    required this.siblingNamed,
    required this.whnf,
    this.isInstance,
  });

  /// The prelude's constants that right sides name, which no module declares.
  static const _preludeConstants = {
    'Prod.fst': IrConst(ConstRef.std('fst')),
    'Prod.snd': IrConst(ConstRef.std('snd')),
  };

  /// [definitionEquations] by the Lean name their left sides begin with, parsed
  /// once: a term is compared with the few of its own head only.
  static final Map<String, List<DefinitionEquation>> _byHeadResolved = () {
    final byHead = <String, List<DefinitionEquation>>{};
    for (final source in definitionEquations) {
      final equation = DefinitionEquation.parse(source);
      (byHead[equation.left.name] ??= []).add(equation);
    }
    return byHead;
  }();

  /// What [t] is by the first equation whose left side it has, its arguments
  /// past that side's applied to it; null when it has none's, or the module
  /// lacks a constant of the right side.
  IrTerm? reduct(IrTerm t) {
    if (t is! IrApp) return null;
    final (head, args) = appSpine(t);
    if (head is! IrConst) return null;
    final equations = _byHeadResolved[leanNameOf(head.ref)];
    if (equations == null) return null;
    // Each argument read once, whatever equations look into it.
    final read = List<IrTerm?>.filled(args.length, null);
    for (final equation in equations) {
      final count = equation.left.args.length;
      if (args.length < count) continue;
      final found = _Found()..constants[equation.left.name] = head;
      var matches = true;
      for (var i = 0; matches && i < count; i++) {
        matches = switch (equation.left.args[i]) {
          final EquationConstant inner => _matches(
            inner,
            read[i] ??= _read(args[i]),
            found,
          ),
          final EquationInstance inner => _isInstance(inner, args, i, found),
          final EquationNumeral inner => inner.isNumeral(
            read[i] ??= _read(args[i]),
          ),
          final other => _binds(other, args[i], found),
        };
      }
      if (!matches) continue;
      final result = _built(equation.right, found, head.ref);
      if (result == null) continue;
      return args.length == count
          ? result
          : mkApps(result, args.sublist(count));
    }
    return null;
  }

  /// [term] as a pattern looks into it: in weak-head normal form, and read by the
  /// equations as far as they go, as `(e.inverse ⋙ e.functor).obj X` is an object
  /// of `e.functor`. A pattern with what an equation reads inside it, as those of
  /// the moved comma categories, is only for a module that lacks a constant of
  /// that equation's right side: elsewhere the term is read past it.
  IrTerm _read(IrTerm term) {
    var read = whnf(term);
    while (true) {
      final next = reduct(read);
      if (next == null) return read;
      read = whnf(next);
    }
  }

  /// Whether the pattern [side] is [term], as [_read] gives it. For [reduct].
  bool _matches(EquationConstant side, IrTerm term, _Found found) {
    final (head, args) = appSpine(term);
    if (head is! IrConst ||
        args.length != side.args.length ||
        leanNameOf(head.ref) != side.name) {
      return false;
    }
    found.constants[side.name] ??= head;
    for (final (i, inner) in side.args.indexed) {
      final matches = switch (inner) {
        EquationConstant() => _matches(inner, _read(args[i]), found),
        EquationInstance() => _isInstance(inner, args, i, found),
        EquationNumeral() => inner.isNumeral(_read(args[i])),
        _ => _binds(inner, args[i], found),
      };
      if (!matches) return false;
    }
    return true;
  }

  /// Whether the argument [at] of [args] is the instance [side], whose class is
  /// of the type the first of them is, as a `Quiver` of its objects. What its own
  /// variables are is left to the rest of the term. For [reduct] and [_matches].
  bool _isInstance(
    EquationInstance side,
    List<IrTerm> args,
    int at,
    _Found found,
  ) {
    if (!(isInstance?.call(args[at], args[0], side.name) ?? false)) {
      return false;
    }
    for (final name in side.variables) {
      found.left.add(name);
    }
    return true;
  }

  /// A variable of the left side, or `_`, takes any [term]. The first a variable
  /// is given: where it is written twice on the left, the types say that the two
  /// are one.
  static bool _binds(EquationTerm side, IrTerm term, _Found found) {
    if (side is EquationVariable) found.values[side.name] ??= term;
    return true;
  }

  /// The right side [side] with what was [found], or null for want of a
  /// constant. [beside] is one of the module that may declare it.
  IrTerm? _built(EquationTerm side, _Found found, ConstRef beside) {
    switch (side) {
      case EquationHole() || EquationInstance():
        return const IrHole();
      // Refused on the right by [DefinitionEquation.parse].
      case EquationNumeral():
        return null;
      case EquationVariable(:final name):
        return found.values[name] ??
            (found.left.contains(name) ? const IrHole() : null);
      case EquationApplied(:final function, :final args):
        return _applied(found.values[function], args, found, beside);
      case EquationConstant(:final name, :final args):
        var constant = found.constants[name] ?? _preludeConstants[name];
        if (constant == null) {
          for (final ref in [
            beside,
            for (final c in found.constants.values) c.ref,
          ]) {
            final sibling = siblingNamed?.call(ref, name);
            if (sibling == null) continue;
            constant = IrConst(sibling);
            break;
          }
        }
        return _applied(constant, args, found, beside);
    }
  }

  /// [function] applied to [args], each built, or null when one is. For
  /// [_built].
  IrTerm? _applied(
    IrTerm? function,
    List<EquationTerm> args,
    _Found found,
    ConstRef beside,
  ) {
    if (function == null) return null;
    final built = <IrTerm>[];
    for (final a in args) {
      final value = _built(a, found, beside);
      if (value == null) return null;
      built.add(value);
    }
    return mkApps(function, built);
  }
}

/// What a left side was matched with: its variables' terms, and its constants by
/// Lean name, as the term has them (at the levels it states).
final class _Found {
  final Map<String, IrTerm> values = {};
  final Map<String, IrConst> constants = {};

  /// The variables only an instance tells, which may have been left to search.
  final Set<String> left = {};
}

/// One of [definitionEquations], parsed.
final class DefinitionEquation {
  final EquationConstant left;
  final EquationTerm right;

  const DefinitionEquation(this.left, this.right);

  /// Parses [source], `left ⇒ right`. Throws a [FormatException] where it is not
  /// one, or its right side has a variable its left side does not.
  factory DefinitionEquation.parse(String source) {
    final sides = source.split('⇒');
    if (sides.length != 2) throw FormatException('no single ⇒', source);
    final left = _EquationParser(sides[0]).parse();
    final right = _EquationParser(sides[1]).parse();
    if (left is! EquationConstant) {
      throw FormatException('no constant on the left', source);
    }
    if (RegExp(r'(^|[\s(])\d').hasMatch(sides[1])) {
      throw FormatException('a numeral on the right', source);
    }
    final unknown = right.variables.difference(left.variables);
    if (unknown.isNotEmpty) {
      throw FormatException('?${unknown.first} is not on the left', source);
    }
    return DefinitionEquation(left, right);
  }
}

/// A side of a [DefinitionEquation], or a part of one.
sealed class EquationTerm {
  const EquationTerm();

  /// The names of the variables in it, without their `?`.
  Set<String> get variables;
}

/// `?x`.
final class EquationVariable extends EquationTerm {
  final String name;

  const EquationVariable(this.name);

  @override
  Set<String> get variables => {name};
}

/// `_`.
final class EquationHole extends EquationTerm {
  const EquationHole();

  @override
  Set<String> get variables => const {};
}

/// `0`: a numeral, on the left only, whose type the term has.
final class EquationNumeral extends EquationTerm {
  final BigInt value;

  const EquationNumeral(this.value);

  /// Whether [term], in weak-head normal form, is this one.
  bool isNumeral(IrTerm term) => term is IrNatLit && term.value == value;

  @override
  Set<String> get variables => const {};
}

/// `(Name a b)`, or `Name`.
final class EquationConstant extends EquationTerm {
  final String name;
  final List<EquationTerm> args;

  const EquationConstant(this.name, this.args);

  @override
  Set<String> get variables => {for (final a in args) ...a.variables};
}

/// `[Name a b]`: an instance, told by the constant it comes from, [name]: the
/// last one of `Category.toCategoryStruct C Cat.category`.
final class EquationInstance extends EquationTerm {
  final String name;

  @override
  final Set<String> variables;

  const EquationInstance(this.name, this.variables);
}

/// `(?f a b)`: a variable applied, on the right only.
final class EquationApplied extends EquationTerm {
  final String function;
  final List<EquationTerm> args;

  const EquationApplied(this.function, this.args);

  @override
  Set<String> get variables => {function, for (final a in args) ...a.variables};
}

/// Parses a side of an equation. For [DefinitionEquation.parse].
final class _EquationParser {
  final String source;
  final List<String> _tokens;
  int _next = 0;

  _EquationParser(this.source)
    : _tokens = [
        for (final m in RegExp(r'[()\[\]]|[^\s()\[\]]+').allMatches(source))
          m[0]!,
      ];

  EquationTerm parse() {
    final term = _term();
    if (_next != _tokens.length) {
      throw FormatException('more than one term', source);
    }
    return term;
  }

  EquationTerm _term() {
    final token = _take();
    if (token == ')' || token == ']') {
      throw FormatException('unexpected $token', source);
    }
    if (token != '(' && token != '[') return _atom(token);
    final end = token == '(' ? ')' : ']';
    final head = _atom(_take());
    final args = <EquationTerm>[];
    while (_next < _tokens.length && _tokens[_next] != end) {
      args.add(_term());
    }
    _take();
    return switch (head) {
      EquationConstant(:final name) when token == '(' => EquationConstant(
        name,
        args,
      ),
      EquationVariable(:final name) when token == '(' => EquationApplied(
        name,
        args,
      ),
      EquationConstant(:final name) => EquationInstance(
        _source(EquationConstant(name, args)),
        {for (final a in args) ...a.variables},
      ),
      _ => throw FormatException('$head applied', source),
    };
  }

  /// The constant the instance [instance] comes from: of `f … (g … C)`, `C`, as
  /// each of the others only projects its last argument.
  static String _source(EquationConstant instance) =>
      switch (instance.args.lastOrNull) {
        final EquationConstant inner => _source(inner),
        _ => instance.name,
      };

  String _take() => _next < _tokens.length
      ? _tokens[_next++]
      : throw FormatException('unfinished', source);

  static EquationTerm _atom(String token) => token == '_'
      ? const EquationHole()
      : token.startsWith('?')
      ? EquationVariable(token.substring(1))
      : switch (BigInt.tryParse(token)) {
          final value? => EquationNumeral(value),
          null => EquationConstant(token, const []),
        };
}
