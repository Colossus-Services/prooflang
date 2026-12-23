// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Hierarchical names of the kernel (Lean's `Name`), interned: two equal
/// names are the same object, so equality and hashing are identity — the
/// kernel compares names constantly.
final class KName {
  final KName? parent;

  /// A string component, or null for a numeric one ([number]).
  final String? string;
  final int number;

  KName._(this.parent, this.string, this.number);

  /// The anonymous (root) name.
  static final KName anonymous = KName._(null, null, 0);

  /// Interned children of each name, by component: what makes equal names
  /// identical.
  final Map<Object, KName> _childrenCache = {};

  KName str(String s) => _childrenCache[s] ??= KName._(this, s, 0);

  KName num(int n) => _childrenCache[n] ??= KName._(this, null, n);

  /// `Nat.succ` → `Nat` / `succ`, for names written in Dart (whose
  /// components contain no dots). A component in Lean's quotes is the name
  /// inside them, as Lean reads it (since 0.134.0): a theorem named `at` is
  /// generated as `«at»` and certified as `at`.
  static KName parse(String dotted) {
    var n = anonymous;
    for (final c in dotted.split('.')) {
      final quoted = c.length > 2 && c.startsWith('«') && c.endsWith('»');
      n = n.str(quoted ? c.substring(1, c.length - 1) : c);
    }
    return n;
  }

  bool get isAnonymous => parent == null;

  @override
  String toString() {
    if (isAnonymous) return '[anonymous]';
    final p = parent!;
    final c = string ?? '$number';
    return p.isAnonymous ? c : '$p.$c';
  }
}
