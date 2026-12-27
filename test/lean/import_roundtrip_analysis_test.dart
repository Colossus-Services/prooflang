// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on norms and asymptotics,
/// added in 0.141.0. Those on derivatives and convexity are in
/// `import_roundtrip_calculus_test.dart`: test files run in parallel.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Normed.Group.Basic': (theorems: 510, definitions: 4),
    'Mathlib.Analysis.Asymptotics.Basic': (theorems: 117, definitions: 8),
    'Mathlib.Analysis.Asymptotics.Lemmas': (theorems: 129, definitions: 0),
  });
}
