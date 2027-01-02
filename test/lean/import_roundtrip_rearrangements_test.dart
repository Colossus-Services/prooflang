// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the rearrangement
/// inequality, discriminants of cubics, Lie subalgebras and Killing forms,
/// Cauchy completions, Hahn embeddings, standard parts, Boolean rings,
/// centroids, orthogonal elements, free products, free abelian groups and
/// blocks of a group action, added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 1 refused. 67 before 0.162.0.
    'Mathlib.Algebra.AddConstMap.Basic': (theorems: 68, definitions: 0),
    'Mathlib.Algebra.CubicDiscriminant': (theorems: 97, definitions: 4),
    'Mathlib.Algebra.Divisibility.Units': (theorems: 50, definitions: 1),
    // 3 refused.
    'Mathlib.Algebra.Lie.Subalgebra': (theorems: 97, definitions: 3),
    // 3 refused.
    'Mathlib.Algebra.Lie.Weights.Killing': (theorems: 50, definitions: 0),
    // None refused. 59 before 0.159.0.
    'Mathlib.Algebra.Module.LinearMap.FiniteRange': (
      theorems: 72,
      definitions: 2,
    ),
    'Mathlib.Algebra.Module.LinearMap.Polynomial': (
      theorems: 49,
      definitions: 1,
    ),
    // None refused. 46 before 0.159.0.
    'Mathlib.Algebra.Order.CauSeq.Completion': (theorems: 47, definitions: 3),
    'Mathlib.Algebra.Order.Floor.Extended': (theorems: 74, definitions: 0),
    'Mathlib.Algebra.Order.Module.HahnEmbedding': (
      theorems: 63,
      definitions: 3,
    ),
    'Mathlib.Algebra.Order.Rearrangement': (theorems: 48, definitions: 0),
    // 4 refused, `ordConnected_preimage_mk'` among them, at an instance search
    // does not find.
    'Mathlib.Algebra.Order.Ring.StandardPart': (theorems: 63, definitions: 0),
    'Mathlib.Algebra.QuadraticAlgebra.Defs': (theorems: 71, definitions: 1),
    'Mathlib.Algebra.Ring.BooleanRing': (theorems: 73, definitions: 6),
    // 6 refused. 60 before 0.162.0.
    'Mathlib.Algebra.Ring.CentroidHom': (theorems: 61, definitions: 1),
    'Mathlib.Algebra.Star.Orthogonal': (theorems: 81, definitions: 0),
    // 6 refused.
    'Mathlib.GroupTheory.CoprodI': (theorems: 91, definitions: 4),
    'Mathlib.GroupTheory.FreeAbelianGroup': (theorems: 53, definitions: 3),
    'Mathlib.GroupTheory.GroupAction.Blocks': (theorems: 136, definitions: 8),
  });
}
