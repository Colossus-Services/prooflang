// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:path/path.dart' as p;

import '../kernel/kernel_certificate.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_writer.dart';

/// The native proofs of an earlier `build --native`, and its verdicts on
/// what it did not prove (since 0.47.0): a build reuses them instead of
/// running the prover again.
///
/// Nothing here is trusted. A cached proof is a term, re-checked by the
/// kernel against the statement as elaborated now, exactly as a fresh
/// proof is; one the kernel rejects (a cited theorem changed, the file
/// edited) is dropped and the obligation proved again. A cached failure
/// only says "needs Lean", which never claims anything.
///
/// An entry is keyed by the ProofLang version and the snapshot's digest
/// ([salt]), the declaration's Lean name, its generated module's text
/// (which holds every proof plan: an edited module's entries all miss)
/// and its statement's term (a changed definition changes it).
final class NativeProofCache {
  /// The cache file in its directory.
  static const fileName = 'proofs.json';

  /// The file's format version: another is read as empty.
  static const formatVersion = 1;

  /// Where the cache is read from and [save]d to.
  final String path;

  /// What every key starts from: the ProofLang version and the snapshot.
  final String salt;

  /// Key → `{"proof": [lines]}` (a `PLTERM 1` term) or `{"unproved":
  /// reason}`. Loaded from [path]; the build's results replace it on
  /// [save], so entries of obligations no longer built are dropped.
  final Map<String, Object?> _entriesLoadedCache;

  /// The entries this build used or made, written by [save].
  final Map<String, Object?> _entriesKept = {};

  /// How many obligations the cache answered, and how many it did not.
  int hits = 0, misses = 0;

  NativeProofCache._(this.path, this.salt, this._entriesLoadedCache);

  /// The cache in [directory] (read when there, else empty), for builds of
  /// [version] against the snapshot of [snapshotDigest].
  factory NativeProofCache.open(
    String directory,
    String version,
    String snapshotDigest,
  ) {
    final path = p.join(directory, fileName);
    final salt = sha256.convert(utf8.encode('$version\n$snapshotDigest'));
    var entries = <String, Object?>{};
    try {
      final json = jsonDecode(File(path).readAsStringSync());
      if (json is Map &&
          json['version'] == formatVersion &&
          json['salt'] == '$salt' &&
          json['entries'] is Map) {
        entries = (json['entries'] as Map).cast<String, Object?>();
      }
    } on FileSystemException {
      // No cache yet.
    } on FormatException {
      // A damaged cache is an empty one.
    }
    return NativeProofCache._(path, '$salt', entries);
  }

  /// The key of [leanName]'s obligation, its statement [statement] in the
  /// module whose Lean text hashes to [moduleHash].
  String key(String leanName, String moduleHash, Expr statement) {
    final text = [salt, leanName, moduleHash, ...writeTerm(statement)];
    return '${sha256.convert(utf8.encode(text.join('\n')))}';
  }

  /// The cached proof under [key], or null (none, a failure, or a
  /// malformed one).
  Expr? proof(String key) {
    final entry = _entriesLoadedCache[key];
    if (entry is! Map || entry['proof'] is! List) return null;
    try {
      return readTerm((entry['proof'] as List).cast<String>());
    } on CertificateError {
      return null;
    }
  }

  /// The cached reason the obligation under [key] was not proved, or null.
  String? unproved(String key) {
    final entry = _entriesLoadedCache[key];
    return entry is Map && entry['unproved'] is String
        ? entry['unproved'] as String
        : null;
  }

  /// Records [proof] under [key], for the next build.
  void putProof(String key, Expr proof) {
    _entriesKept[key] = {'proof': writeTerm(proof)};
  }

  /// Records that the obligation under [key] was not proved, and why.
  void putUnproved(String key, String reason) {
    _entriesKept[key] = {'unproved': reason};
  }

  /// Writes this build's entries to [path] (best effort: a cache that
  /// cannot be written only costs the next build time).
  void save() {
    try {
      File(path)
        ..parent.createSync(recursive: true)
        ..writeAsStringSync(
          jsonEncode({
            'version': formatVersion,
            'salt': salt,
            'entries': _entriesKept,
          }),
        );
    } on FileSystemException {
      // Not fatal.
    }
  }
}
