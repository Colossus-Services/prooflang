// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'ir_decl.dart';
import 'ir_ops.dart';
import 'ir_term.dart';

/// Prints IR terms in ProofLang notation for humans: diagnostics ("expected
/// ℝ, found Set(ℕ)"), `inspect --format obligations` and `explain`.
///
/// This is a *display* printer. It is not guaranteed to reparse, and it
/// prints bound variables by their display names, so `∀ x: ∀ x: x = x`
/// shows its shadowing. The Lean generator (Phase 3) is the printer with a
/// correctness contract.
final class IrPrinter {
  /// Number of leading implicit/instance parameters of a constant, which
  /// are hidden when printing an application (`inv(a)`, not `inv(G, a)`),
  /// as Lean hides them. Null shows every argument.
  final int Function(ConstRef ref)? implicitArity;

  const IrPrinter({this.implicitArity});

  /// Prints [term] where [names] are the display names of the enclosing
  /// binders, innermost last (so BVar 0 is `names.last`).
  String term(IrTerm term, [List<String> names = const []]) =>
      _p(term, names, 0);

  /// Prints a telescope and returns the names it binds, for printing what
  /// comes after it.
  (String, List<String>) context(
    List<IrContextEntry> entries, [
    List<String> outer = const [],
  ]) {
    final names = [...outer];
    final parts = <String>[];
    for (final e in entries) {
      final type = _p(e.binder.type, names, 0);
      parts.add(switch (e.kind) {
        ContextKind.instance => '[${e.binder.name}: $type]',
        _ => '${e.binder.name}: $type',
      });
      names.add(e.binder.name);
    }
    return (parts.join(', '), names);
  }

  /// `a: ℝ, h₁: a > 0 ⊢ a * b > 0`.
  String sequent(List<IrContextEntry> context, IrTerm goal) {
    final (ctx, names) = this.context(context);
    final g = term(goal, names);
    return ctx.isEmpty ? '⊢ $g' : '$ctx ⊢ $g';
  }

  static int _power(IrTerm t) => switch (t) {
    IrBinary(:final op) => switch (op) {
      IrBinaryOp.iff => 10,
      IrBinaryOp.implies => 20,
      IrBinaryOp.or => 30,
      IrBinaryOp.and => 40,
      IrBinaryOp.prod => 65,
      IrBinaryOp.union => 70,
      IrBinaryOp.inter || IrBinaryOp.setMinus => 75,
      IrBinaryOp.add || IrBinaryOp.sub => 80,
      IrBinaryOp.mul || IrBinaryOp.div || IrBinaryOp.mod => 90,
      IrBinaryOp.pow => 100,
      IrBinaryOp.compose => 105,
      _ => 60,
    },
    IrUnary(op: IrUnaryOp.not) => 50,
    IrUnary(op: IrUnaryOp.neg) => 95,
    IrPi() => 20,
    IrSigma() => 65,
    IrQuant() || IrLam() || IrIte() || IrMatch() || IrSetOf() => 0,
    _ => 110,
  };

  String _p(IrTerm t, List<String> names, int minPower) {
    final s = _bare(t, names);
    return _power(t) < minPower ? '($s)' : s;
  }

  String _bvar(IrBVar v, List<String> names) {
    final i = names.length - 1 - v.index;
    return i >= 0 ? names[i] : v.name;
  }

  String _bare(IrTerm t, List<String> names) {
    switch (t) {
      case IrSort(:final level):
        return switch (level.concrete) {
          0 => 'Prop',
          1 => 'Type',
          final int n => 'Type ${n - 1}',
          null => 'Sort $level',
        };
      case IrBVar():
        return _bvar(t, names);
      case IrFVar(:final name):
        return name;
      case IrMVar(:final id):
        return '?m$id';
      case IrHole():
        return '_';
      case IrConst(:final ref, :final levels):
        return levels.isEmpty ? ref.name : '${ref.name}.{${levels.join(', ')}}';
      case IrApp():
        final (head, allArgs) = appSpine(t);
        final hidden = head is IrConst && implicitArity != null
            ? implicitArity!(head.ref).clamp(0, allArgs.length)
            : 0;
        final args = allArgs.sublist(hidden);
        if (args.isEmpty) return _p(head, names, 110);
        return '${_p(head, names, 110)}'
            '(${args.map((a) => _p(a, names, 0)).join(', ')})';
      case IrLam(:final binder, :final body):
        return 'λ ${binder.name}: ${_p(binder.type, names, 0)} ↦ '
            '${_p(body, [...names, binder.name], 0)}';
      case IrPi(:final binder, :final body):
        final inner = [...names, binder.name];
        if (!hasLooseBVar(body, 0)) {
          return '${_p(binder.type, names, 21)} → ${_p(body, inner, 20)}';
        }
        final (open, close) = switch (binder.info) {
          BinderInfo.instance => ('[', ']'),
          BinderInfo.implicit => ('{', '}'),
          BinderInfo.strictImplicit => ('⦃', '⦄'),
          BinderInfo.explicit => ('(', ')'),
        };
        return '$open${binder.name}: ${_p(binder.type, names, 0)}$close → '
            '${_p(body, inner, 20)}';
      case IrSigma(:final binder, :final body):
        return '(${binder.name}: ${_p(binder.type, names, 0)}) × '
            '${_p(body, [...names, binder.name], 65)}';
      case IrNatLit(:final value):
        return '$value';
      case IrDecLit(:final text):
        return text;
      case IrStrLit(:final value):
        return '"$value"';
      case IrProj(:final field, :final target):
        return '${_p(target, names, 110)}.$field';
      case IrIte(:final condition, :final thenBranch, :final elseBranch):
        return 'if ${_p(condition, names, 0)} then '
            '${_p(thenBranch, names, 0)} else ${_p(elseBranch, names, 0)}';
      case IrMatch(:final scrutinees, :final arms):
        final armText = arms.map((arm) {
          final inner = [...names, ...arm.vars.map((v) => v.name)];
          return '${arm.patterns.map((p) => _p(p, inner, 0)).join(', ')} ↦ '
              '${_p(arm.body, inner, 0)}';
        });
        return 'match ${scrutinees.map((s) => _p(s, names, 0)).join(', ')}: '
            '${armText.join(' | ')}';
      case IrQuant(:final kind, :final binder, :final bound, :final body):
        final domain = bound == null
            ? ': ${_p(binder.type, names, 0)}'
            : ' ∈ ${_p(bound, names, 61)}';
        // The binder kind (since 0.77.0 part of the meaning): `∀ {x: α}:`,
        // `∀ ⦃x: α⦄:`, so two statements differing only in it read apart.
        final bracketed = switch (binder.info) {
          BinderInfo.implicit => '{${binder.name}$domain}',
          BinderInfo.strictImplicit => '⦃${binder.name}$domain⦄',
          _ => '${binder.name}$domain',
        };
        return '${kind.symbol} $bracketed: '
            '${_p(body, [...names, binder.name], 0)}';
      case IrBinary(:final op, :final left, :final right):
        final p = _power(t);
        final rightAssoc =
            op == IrBinaryOp.implies ||
            op == IrBinaryOp.or ||
            op == IrBinaryOp.and ||
            op == IrBinaryOp.pow ||
            op == IrBinaryOp.compose ||
            op == IrBinaryOp.prod;
        final nonAssoc = p == 60 || op == IrBinaryOp.iff;
        final lp = rightAssoc || nonAssoc ? p + 1 : p;
        final rp = rightAssoc ? p : p + 1;
        return '${_p(left, names, lp)} ${op.symbol} ${_p(right, names, rp)}';
      case IrUnary(op: IrUnaryOp.abs, :final operand):
        return '|${_p(operand, names, 0)}|';
      case IrUnary(:final op, :final operand):
        return '${op.symbol}${_p(operand, names, _power(t))}';
      case IrSetOf(:final binder, :final bound, :final predicate):
        final domain = bound == null
            ? ': ${_p(binder.type, names, 0)}'
            : ' ∈ ${_p(bound, names, 61)}';
        return '{${binder.name}$domain | '
            '${_p(predicate, [...names, binder.name], 0)}}';
      case IrSetLit(:final elements):
        return '{${elements.map((e) => _p(e, names, 0)).join(', ')}}';
      case IrTuple(:final elements):
        return '(${elements.map((e) => _p(e, names, 0)).join(', ')})';
      case IrCoe(:final term):
        return '↑${_p(term, names, 110)}';
      case IrBoolProp(:final value):
        return value ? 'True' : 'False';
    }
  }
}
