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
  /// reason, "context": digest}`. Loaded from [path]; the build's results
  /// replace it on [save], so entries of obligations no longer built are
  /// dropped.
  final Map<String, Object?> _entriesLoadedCache;

  /// The entries this build used or made, written by [save] as the next
  /// build's cache.
  final Map<String, Object?> _entriesKeptCache = {};

  /// What a cached failure must have been decided under to be reused:
  /// every module's text and the native prover's own sources
  /// ([NativeProofCache.open]'s `context`). A proof needs none of it (the
  /// kernel checks it again), but a failure is never checked: a lemma in
  /// another module proved since, or a prover improved within a version,
  /// must try it again.
  final String _contextResolved;

  /// How many obligations the cache answered, and how many it did not.
  int hits = 0, misses = 0;

  NativeProofCache._(
    this.path,
    this.salt,
    this._entriesLoadedCache,
    this._contextResolved,
  );

  /// The cache in [directory] (read when there, else empty), for builds of
  /// [version] against the snapshot of [snapshotDigest]. [context] is the
  /// digest a cached failure must match to be reused (`_contextResolved`).
  factory NativeProofCache.open(
    String directory,
    String version,
    String snapshotDigest, {
    String context = '',
  }) {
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
    return NativeProofCache._(path, '$salt', entries, context);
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
    if (entry is! Map) return null;
    final lines = entry['proof'];
    // Only strings: a damaged entry is a missing one, never a crash.
    if (lines is! List || !lines.every((l) => l is String)) return null;
    try {
      return readTerm(lines.cast<String>());
    } on CertificateError {
      return null;
    }
  }

  /// The cached reason the obligation under [key] was not proved, or null:
  /// also when it was decided in another context (`_contextResolved`).
  String? unproved(String key) {
    final entry = _entriesLoadedCache[key];
    return entry is Map &&
            entry['unproved'] is String &&
            entry['context'] == _contextResolved
        ? entry['unproved'] as String
        : null;
  }

  /// Records [proof] under [key], for the next build.
  void putProof(String key, Expr proof) {
    _entriesKeptCache[key] = {'proof': writeTerm(proof)};
  }

  /// Records that the obligation under [key] was not proved, and why, in
  /// this build's context.
  void putUnproved(String key, String reason) {
    _entriesKeptCache[key] = {'unproved': reason, 'context': _contextResolved};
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
            'entries': _entriesKeptCache,
          }),
        );
    } on FileSystemException {
      // Not fatal.
    }
  }
}
