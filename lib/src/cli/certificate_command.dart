// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:args/command_runner.dart';

import '../kernel/kernel_certificate.dart';
import '../kernel/kernel_check.dart' show kernelDebug;

/// `prooflang check-certificate <file>`: checks a certificate with
/// ProofLang's own kernel — no Lean involved.
final class CheckCertificateCommand extends Command<bool> {
  final StringSink out;
  final StringSink err;

  CheckCertificateCommand(this.out, this.err);

  @override
  String get name => 'check-certificate';

  @override
  String get description =>
      'Check a proof certificate with ProofLang\'s kernel (no Lean needed).';

  @override
  String get invocation => 'prooflang check-certificate <file.plcert>';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    if (rest.length != 1) usageException('expected one certificate file');
    final file = File(rest.single);
    if (!file.existsSync()) {
      err.writeln('prooflang: no such file: ${file.path}');
      return false;
    }
    kernelDebug = Platform.environment['PROOFLANG_KERNEL_DEBUG'] == '1';
    final watch = Stopwatch()..start();
    try {
      final lines = file
          .openRead()
          .transform(utf8.decoder)
          .transform(const LineSplitter());
      final checked = checkCertificate(await lines.toList());
      out.writeln(
        '✓ ${checked.env.length} declarations checked by the ProofLang '
        'kernel in ${watch.elapsedMilliseconds} ms; roots: '
        '${checked.roots.join(', ')}',
      );
      return true;
    } on CertificateError catch (e) {
      err.writeln('✗ $e');
      return false;
    }
  }
}
