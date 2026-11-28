// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/lean/certificate_export.dart';
import 'package:prooflang/src/lean/toolchain.dart';
import 'package:test/test.dart';

/// `verify --offline` without Lean anywhere: how it fails when there is
/// nothing (valid) to verify against. Accepting real certificates is
/// covered by `test/lean/offline_verify_test.dart` (which needs Lean to
/// make them) and, in CI, by a job that has no Lean installed.
void main() {
  late Directory tmp;
  late String certDir;
  setUp(() {
    tmp = Directory.systemTemp.createTempSync('prooflang_offline_unit_');
    File('${tmp.path}/A.prooflang').writeAsStringSync(
      'module A\ntheorem t(n ∈ ℕ): n + 0 = n\nproof t: by: rfl\n',
    );
    certDir = '${tmp.path}/generated/certificate';
  });
  tearDown(() => tmp.deleteSync(recursive: true));

  Future<(int, String)> offline() async {
    final out = StringBuffer();
    final code = await runCli(
      ['verify', tmp.path, '--offline'],
      out: out,
      err: out,
    );
    return (code, '$out');
  }

  test('without a certificate: fails, and says how to make one', () async {
    final (code, out) = await offline();
    expect(code, 1);
    expect(out, contains('run `prooflang build --certify`'));
    expect(out, contains('0 verified, 1 failed'));
  });

  test('an unreadable manifest verifies nothing', () async {
    Directory(certDir).createSync(recursive: true);
    File('$certDir/$certificateFile').writeAsStringSync('PLCERT 1\n');
    File('$certDir/$manifestFile').writeAsStringSync('{"version": 99}');
    final (code, out) = await offline();
    expect(code, 1);
    expect(out, contains('unreadable certificate manifest'));
  });

  test('a valid certificate for other declarations verifies nothing', () async {
    // The kernel fixture is a genuine certificate — of Init theorems, not
    // of this project. It is accepted by the kernel, yet proves nothing
    // here: the manifest is for no module of this project.
    Directory(certDir).createSync(recursive: true);
    File('test/kernel/fixtures/init.plcert')
        .copySync('$certDir/$certificateFile');
    File('$certDir/$manifestFile').writeAsStringSync(
      jsonEncode(
        CertificateManifest(
          toolchain: LeanToolchain.identity,
          modules: {'ProofLangGenerated.A': 'not-this-text'},
          obligations: {'A.t': 'pl1:other'},
        ).toJson(),
      ),
    );
    final (code, out) = await offline();
    expect(code, 1);
    expect(out, contains('declarations checked by the ProofLang kernel'));
    expect(out, contains('another version of A'));
  });

  test('`--offline` cannot be combined with `--certify`', () async {
    final out = StringBuffer();
    final code = await runCli(
      ['verify', tmp.path, '--offline', '--certify'],
      out: out,
      err: out,
    );
    expect(code, 64);
  });
}
