// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on seminorms of groups,
/// the spectral norm, orthonormal families, reproducing kernels, tensor
/// products of inner product spaces, Fredholm operators, the weak operator
/// topology, test functions and C⋆-matrices, added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Analysis.CStarAlgebra.CStarMatrix': (theorems: 60, definitions: 5),
    // 19 refused.
    'Mathlib.Analysis.Distribution.ContDiffMapSupportedIn': (
      theorems: 85,
      definitions: 2,
    ),
    'Mathlib.Analysis.Distribution.TestFunction': (
      theorems: 67,
      definitions: 4,
    ),
    // 5 refused.
    'Mathlib.Analysis.Fourier.FourierTransformDeriv': (
      theorems: 44,
      definitions: 0,
    ),
    'Mathlib.Analysis.InnerProductSpace.Orthonormal': (
      theorems: 50,
      definitions: 2,
    ),
    'Mathlib.Analysis.InnerProductSpace.Reproducing': (
      theorems: 56,
      definitions: 0,
    ),
    'Mathlib.Analysis.InnerProductSpace.TensorProduct': (
      theorems: 177,
      definitions: 8,
    ),
    'Mathlib.Analysis.InnerProductSpace.TwoDim': (theorems: 61, definitions: 0),
    'Mathlib.Analysis.LocallyConvex.Basic': (theorems: 49, definitions: 1),
    // 6 refused.
    'Mathlib.Analysis.LocallyConvex.WeakOperatorTopology': (
      theorems: 77,
      definitions: 2,
    ),
    // 9 refused.
    'Mathlib.Analysis.Normed.Field.WithAbs': (theorems: 46, definitions: 0),
    // 6 refused.
    'Mathlib.Analysis.Normed.Group.Seminorm': (theorems: 155, definitions: 0),
    'Mathlib.Analysis.Normed.Lp.WithLp': (theorems: 55, definitions: 4),
    'Mathlib.Analysis.Normed.Module.Multilinear.Curry': (
      theorems: 51,
      definitions: 0,
    ),
    'Mathlib.Analysis.Normed.Operator.Fredholm.Basic': (
      theorems: 68,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.Analysis.Normed.Ring.WithAbs': (theorems: 57, definitions: 2),
    'Mathlib.Analysis.Normed.Unbundled.SpectralNorm': (
      theorems: 48,
      definitions: 0,
    ),
  });
}
