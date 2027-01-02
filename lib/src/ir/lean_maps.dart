// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// The maps of algebra, of order and of topology that Mathlib builds of others,
/// whose coercions are, by `rfl`, what they are built of (since 0.159.0). The
/// checker reads them so, and the Lean generator states them where Lean would
/// have to.
library;

/// The compositions of two maps, by Lean name: the last two arguments of each
/// are the maps, that applied last first.
const mapCompositions = {
  'AddMonoidHom.comp',
  'AffineMap.comp',
  'AlgHom.comp',
  'ContinuousLinearMap.comp',
  'ContinuousMap.comp',
  'LinearMap.comp',
  'MonoidHom.comp',
  'MonoidWithZeroHom.comp',
  'NonUnitalRingHom.comp',
  'OrderHom.comp',
  'RingHom.comp',
};

/// The identity maps of the same, by Lean name.
const identityMaps = {
  'AddMonoidHom.id',
  'AffineMap.id',
  'AlgHom.id',
  'ContinuousLinearMap.id',
  'ContinuousMap.id',
  'LinearMap.id',
  'MonoidHom.id',
  'MonoidWithZeroHom.id',
  'NonUnitalRingHom.id',
  'OrderHom.id',
  'RingHom.id',
};
