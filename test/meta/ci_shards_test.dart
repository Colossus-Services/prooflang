// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:test/test.dart';
import 'package:yaml/yaml.dart';

/// CI splits each test suite over several runners with `dart test
/// --total-shards --shard-index`, which run every test once between them only
/// if each index below the total has a runner. A missing one would leave its
/// tests out without anything failing, so it is checked here.
void main() {
  final ci =
      loadYaml(File('.github/workflows/ci.yml').readAsStringSync()) as YamlMap;
  final jobs = ci['jobs'] as YamlMap;

  /// The `run:` scripts of [job]'s steps.
  Iterable<String> scriptsOf(YamlMap job) => (job['steps'] as YamlList)
      .map((step) => (step as YamlMap)['run'])
      .whereType<String>();

  /// The jobs that run `dart test [selection]`.
  List<YamlMap> jobsTesting(String selection) => [
    for (final job in jobs.values.cast<YamlMap>())
      if (scriptsOf(job).any((run) => run.contains('dart test $selection')))
        job,
  ];

  for (final selection in ['-x lean', '-t lean']) {
    test('the shards of `dart test $selection` cover every test', () {
      final job = jobsTesting(selection).single;
      final matrix = (job['strategy'] as YamlMap)['matrix'] as YamlMap;
      final total = (matrix['total'] as YamlList).single as int;
      expect(matrix['shard'], [for (var i = 0; i < total; i++) i]);
      // Nothing takes a combination away from the matrix.
      expect(matrix.keys, unorderedEquals(['shard', 'total']));
      expect(
        scriptsOf(job).join('\n'),
        allOf(
          contains(r'--total-shards=${{ matrix.total }}'),
          contains(r'--shard-index=${{ matrix.shard }}'),
        ),
      );
    });
  }
}
