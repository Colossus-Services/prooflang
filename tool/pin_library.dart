// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Computes library pins: the content digest (`lib/src/kernel/
/// kernel_digest.dart`) of every declaration in a `--pins` certificate.
///
///     dart run tool/pin_library.dart <in.plcert> <out.pins.gz>
///
/// The certificate comes from the pinned Mathlib, through
/// `ProofLangCertify.lean --pins` over the standard library's modules (see
/// `doc/independent_verification.md`, "Library pins"). Anyone with that
/// Mathlib can regenerate the pins and compare: they are reproducible,
/// which is what makes them a trust root rather than an assumption.
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/kernel/kernel_pins.dart';

Future<void> main(List<String> args) async {
  if (args.length != 2) {
    stderr.writeln(
      'usage: dart run tool/pin_library.dart <in.plcert> <out.pins.gz>',
    );
    exitCode = 64;
    return;
  }
  final pins = digestCertificateLines(File(args[0]).readAsLinesSync());
  final sorted = pins.keys.toList()..sort();
  final text = StringBuffer();
  for (final n in sorted) {
    text.writeln('$n\t${pins[n]}');
  }
  File(args[1]).writeAsBytesSync(gzip.encode(utf8.encode(text.toString())));
  stdout.writeln('${pins.length} declarations pinned into ${args[1]}');
}
