// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';
import 'package:yaml/yaml.dart';

void main() {
  test('prooflangVersion matches pubspec.yaml', () {
    final pubspec = loadYaml(File('pubspec.yaml').readAsStringSync()) as Map;
    expect(prooflangVersion, pubspec['version']);
  });

  test('CHANGELOG has a section for the current version', () {
    final changelog = File('CHANGELOG.md').readAsStringSync();
    expect(changelog, startsWith('## $prooflangVersion\n'));
  });
}
