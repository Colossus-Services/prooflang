// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'ir_term.dart';

/// Whether [pattern] matches [term] (since 0.58.0, for `prooflang find`):
/// an [IrHole] of the pattern matches any term (one with loose bound
/// variables too: `_ * _` matches `a * b` under `a`'s binder); any other
/// node matches a node of its kind whose parts match. As IR equality,
/// binder names and spans are ignored; binder info is too (`∀ {x}` and
/// `∀ x` state the same), and a numeral's type.
bool irMatches(IrTerm pattern, IrTerm term) {
  if (pattern is IrHole) return true;
  if (pattern.runtimeType != term.runtimeType) return false;
  // A numeral matches the same numeral at any type: the pattern's `0` in
  // `_ * _ > 0` defaults to ℕ, as nothing in it says ℝ.
  if (pattern is IrNatLit) return pattern.value == (term as IrNatLit).value;
  if (pattern is IrDecLit) return pattern.text == (term as IrDecLit).text;
  return _partsMatch(pattern.props, term.props);
}

/// Whether [pattern] matches [term] or one of its subterms (binder types
/// included). The pattern is closed, so a match under binders needs no
/// shifting.
bool irOccurs(IrTerm pattern, IrTerm term) {
  if (irMatches(pattern, term)) return true;
  return _children(term.props).any((c) => irOccurs(pattern, c));
}

/// Whether the [IrTerm.props] [pattern] and [term] match part by part:
/// terms by [irMatches], binders by their types, lists element-wise, the
/// rest (indices, operators, levels, names of constants) by equality.
bool _partsMatch(List<Object?> pattern, List<Object?> term) {
  if (pattern.length != term.length) return false;
  for (var i = 0; i < pattern.length; i++) {
    if (!_partMatches(pattern[i], term[i])) return false;
  }
  return true;
}

/// One part, for [_partsMatch].
bool _partMatches(Object? pattern, Object? term) => switch ((pattern, term)) {
  (IrTerm p, IrTerm t) => irMatches(p, t),
  (IrBinder p, IrBinder t) => irMatches(p.type, t.type),
  (IrMatchArm p, IrMatchArm t) => _partsMatch(_armParts(p), _armParts(t)),
  (List<Object?> p, List<Object?> t) => _partsMatch(p, t),
  _ => pattern == term,
};

/// A `match` arm's parts, as a term's props: its variables (by type), its
/// patterns and its body. For [_partMatches] and [_children].
List<Object?> _armParts(IrMatchArm arm) => [arm.vars, arm.patterns, arm.body];

/// The terms among [props] (a binder's type, a `match` arm's, a list's
/// terms), for [irOccurs].
Iterable<IrTerm> _children(List<Object?> props) sync* {
  for (final p in props) {
    switch (p) {
      case IrTerm():
        yield p;
      case IrBinder(:final type):
        yield type;
      case IrMatchArm():
        yield* _children(_armParts(p));
      case List<Object?>():
        yield* _children(p);
    }
  }
}
