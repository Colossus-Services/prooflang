// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart';
import '../ir/ir_term.dart';
import '../std/prelude.dart';

/// Whether an imported term and its re-elaboration, of one semantic hash,
/// have an order relation (`≤`, `<`, `≥`, `>`) at two different types (since
/// 0.125.0). For the import self-check (`importAndCheck`).
///
/// The semantic hash leaves out the type a relation compares at
/// ([IrBinary.at]): `WithTop.le_coe`'s `o ≤ ↑a`, `o : Option α`, is at
/// `WithTop α` in Lean, and written plainly reads at `Option(α)`, whose
/// order is another, though one type unfolds to the other.
///
/// Two types differ here only when that is plain: past reducible synonyms,
/// which Lean's instance search sees through, they are headed by different
/// constants or are of different forms, themselves or where their order is
/// built from a part's (`Unifier.dualParityDiffers`' rule). One type has
/// many spellings (a β-redex, `Nat.succ(n)` or `n + 1`, another universe
/// name, an instance argument left as a hole), so whatever is unclear
/// counts as no difference and is left to Lean's check, as everything was
/// before.
///
/// Conservative where a synonym's order is that of the type it unfolds to
/// (`Additive α`'s is `α`'s): the import does not tell it from one with an
/// order of its own, so the two differ, though Lean would accept either.
final class OrderTypeCheck {
  /// The hasher the two sides' equal hashes were found with, or one that
  /// finds them equal too: it pairs their relations
  /// ([SemanticHasher.orderTypesOfDecl]).
  final SemanticHasher hasher;

  /// The synonyms Lean's instance search sees through
  /// (`ImportedModule.reducible`).
  final Set<ConstRef> reducible;

  /// What a synonym unfolds to, as `λ params, value`; null when opaque.
  final IrTerm? Function(ConstRef ref) unfoldingOf;

  const OrderTypeCheck({
    required this.hasher,
    required this.reducible,
    required this.unfoldingOf,
  });

  /// Whether [imported] and [reread], its re-elaboration of the same hash,
  /// differ so.
  bool declsDiffer(IrDecl imported, IrDecl reread) => _anyDiffer(
    hasher.orderTypesOfDecl(imported),
    hasher.orderTypesOfDecl(reread),
  );

  /// [declsDiffer], for a term (an extern's unfolding).
  bool termsDiffer(IrTerm imported, IrTerm reread) => _anyDiffer(
    hasher.orderTypesOfTerm(imported),
    hasher.orderTypesOfTerm(reread),
  );

  /// Whether a pair of the relations' types differs. Not read: a type not
  /// recorded (null), nor a number type in [reread]. ProofLang compares at
  /// the largest number type among the operands, so `x ≤ n + 1`, `x` at
  /// `OrderDual(ℕ)`, is recorded at `ℕ`, where Lean reads `x`'s own type.
  bool _anyDiffer(List<IrTerm?> imported, List<IrTerm?> reread) {
    assert(imported.length == reread.length, 'relations of terms of one hash');
    for (var i = 0; i < imported.length && i < reread.length; i++) {
      final a = imported[i];
      final b = reread[i];
      if (a == null || b == null || _isNumberType(b)) continue;
      if (_typesDiffer(a, b)) return true;
    }
    return false;
  }

  /// Whether the types [a] and [b] plainly differ (the class comment).
  bool _typesDiffer(IrTerm a, IrTerm b) {
    final x = _reduced(a);
    final y = _reduced(b);
    if (x == null || y == null || x == y) return false;
    return switch ((x, y)) {
      // The pointwise order: its codomain's, whatever the domain's is.
      (IrPi(body: final p), IrPi(body: final q)) => _typesDiffer(p, q),
      // Componentwise.
      (
        IrBinary(op: IrBinaryOp.prod, left: final xl, right: final xr),
        IrBinary(op: IrBinaryOp.prod, left: final yl, right: final yr),
      ) =>
        _typesDiffer(xl, yl) || _typesDiffer(xr, yr),
      // Another constructor's arguments are not read (`Set(α)`'s order,
      // `⊆`, does not depend on `α`'s).
      _ => switch ((_form(x), _form(y))) {
        (final xForm?, final yForm?) => xForm != yForm,
        _ => false,
      },
    };
  }

  /// [type] with its head reduced: a reducible synonym unfolded, a β-redex
  /// and a projection at its constructor reduced; null when what it is
  /// cannot be told, such a synonym's unfolding not being stated. For
  /// [_typesDiffer].
  ///
  /// Only the head, so it ends for a recursive extern too (since 0.88.0,
  /// `unfolds to match n: …`): its unfolding is a `match`, which is no
  /// constant applied, and its arms are not looked into.
  IrTerm? _reduced(IrTerm type) {
    var t = betaReduce(type);
    while (true) {
      if (hasher.projectionOf case final lookup?) {
        if (projectionReduct(t, lookup) case final field?) {
          t = betaReduce(field);
          continue;
        }
      }
      final (head, args) = appSpine(t);
      if (head is! IrConst || !reducible.contains(head.ref)) return t;
      final unfolding = unfoldingOf(head.ref);
      if (unfolding == null) return null;
      // Canonical, as the relations' types come (an `outParam` erased).
      t = betaReduce(Canonical.term(mkApps(unfolding, args)));
    }
  }

  /// What the type [t] is, for telling two apart by [_typesDiffer]: the
  /// constant or bound variable heading it (`OrderDual(α)` is another type
  /// than `α`), or its form; null for a term whose type may be anything (a
  /// hole, a `match`, a projection of an unknown structure, a λ).
  String? _form(IrTerm t) => switch (appSpine(t).$1) {
    IrConst(:final ref) when hasher.projectionOf?.call(ref) != null => null,
    IrConst(:final ref) => 'constant ${hasher.identity(ref)}',
    IrBVar(:final index) => 'variable $index',
    IrPi() => 'function type',
    IrBinary(op: IrBinaryOp.prod) => 'product',
    IrSort() => 'sort',
    _ => null,
  };

  /// Whether [type] is ℕ, ℤ, ℚ, ℝ or ℂ. For [_anyDiffer].
  static bool _isNumberType(IrTerm type) =>
      type is IrConst && Prelude.byRef(type.ref)?.numericRank != null;
}
