// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';
import 'dart:isolate';

import 'package:crypto/crypto.dart';
import 'package:path/path.dart' as p;

import 'lean_codegen.dart';
import 'toolchain.dart';
import 'verification.dart';

/// Where a build writes its certificate: `generated/certificate/` next to
/// `generated/lean/` (not inside it: the Lake project is rewritten freely).
String certificateDir(String leanOutputDir) =>
    p.join(p.dirname(leanOutputDir), 'certificate');

const certificateFile = 'certificate.plcert';
const manifestFile = 'manifest.json';

/// The SHA-256 of a generated module's text: what a certificate was made
/// from. Offline verification regenerates the text and compares, so a
/// certificate of an older version of a module is never used for it.
String moduleTextHash(String text) =>
    sha256.convert(utf8.encode(text)).toString();

/// The certificate's index (`manifest.json`, format version 1).
final class CertificateManifest {
  static const version = 1;

  final String toolchain;

  /// Lean module → [moduleTextHash] of the text the certificate covers.
  final Map<String, String> modules;

  /// Lean name of each certified obligation → its obligation id.
  final Map<String, String> obligations;

  CertificateManifest({
    required this.toolchain,
    required this.modules,
    required this.obligations,
  });

  Map<String, Object?> toJson() => {
    'version': version,
    'toolchain': toolchain,
    'modules': modules,
    'obligations': obligations,
  };

  static CertificateManifest fromJson(Map<String, Object?> j) {
    if (j['version'] != version) {
      throw FormatException('unsupported certificate manifest ${j['version']}');
    }
    return CertificateManifest(
      toolchain: j['toolchain'] as String,
      modules: Map<String, String>.from(j['modules'] as Map),
      obligations: Map<String, String>.from(j['obligations'] as Map),
    );
  }
}

/// A failure to produce a certificate (the build itself is unaffected).
final class CertificateExportError implements Exception {
  final String message;

  CertificateExportError(this.message);

  @override
  String toString() => message;
}

/// Exports a certificate for the [records] Lean verified — their theorems
/// and everything they depend on, down to `Init` — by running
/// `ProofLangCertify.lean` in the generated project ([projectDir], with the
/// build's [leanPath]), and writes it with its manifest into
/// [certificateDir]. Returns the number of certified obligations.
Future<int> exportCertificate({
  required String projectDir,
  required String leanPath,
  required List<LeanModuleOutput> outputs,
  required List<VerificationRecord> records,
}) async {
  final verified = [
    for (final r in records)
      if (r.status == VerificationStatus.verified) r,
  ];
  final dir = Directory(certificateDir(projectDir))
    ..createSync(recursive: true);
  final out = p.join(dir.path, certificateFile);
  final script = await Isolate.resolvePackageUri(
    Uri.parse('package:prooflang/src/kernel/ProofLangCertify.lean'),
  );
  if (script == null) {
    throw CertificateExportError('cannot locate ProofLangCertify.lean');
  }
  final modules = [
    for (final o in outputs)
      if (o.proofLangModule.isNotEmpty) o.leanModule,
  ];
  final r = await Process.run(
    'lean',
    [
      '--run',
      script.toFilePath(),
      p.absolute(out),
      ...modules,
      '--',
      for (final v in verified) v.leanName,
    ],
    workingDirectory: projectDir,
    environment: {'LEAN_PATH': leanPath},
  );
  if (r.exitCode != 0) {
    throw CertificateExportError(
      'the certificate exporter failed (exit ${r.exitCode}):\n'
      '${(r.stderr as String).trim()}${(r.stdout as String).trim()}',
    );
  }
  final manifest = CertificateManifest(
    toolchain: LeanToolchain.identity,
    modules: {
      for (final o in outputs)
        if (o.proofLangModule.isNotEmpty) o.leanModule: moduleTextHash(o.text),
    },
    obligations: {for (final v in verified) v.leanName: v.obligationId},
  );
  File(p.join(dir.path, manifestFile)).writeAsStringSync(
    '${const JsonEncoder.withIndent('  ').convert(manifest.toJson())}\n',
  );
  return verified.length;
}
