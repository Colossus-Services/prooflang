// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/lean/prooflang_search_source.dart';
import 'package:test/test.dart';

/// The embedded search module must be exactly the editable original.
void main() {
  test('proofLangSearchSource is ProofLangSearch.lean', () {
    final original = File('lib/src/lean/ProofLangSearch.lean')
        .readAsStringSync();
    // (Dart drops the newline right after an opening `r'''`.)
    expect(proofLangSearchSource, original);
  });
}
