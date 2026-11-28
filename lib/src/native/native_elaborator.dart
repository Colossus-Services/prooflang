// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart' as ir;
import '../ir/ir_term.dart';
import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../std/prelude.dart';

/// Not in the native fragment: the obligation needs Lean.
final class NativeUnsupported implements Exception {
  final String reason;

  const NativeUnsupported(this.reason);

  @override
  String toString() => reason;
}

/// ProofLang IR → kernel terms, without Lean, for the *native fragment*:
/// - natural numbers with `+ - * / % ^`, `= ≠ < ≤ > ≥`;
/// - propositions: `∧ ∨ ¬ → ↔`, `true`/`false`, `Prop` variables, `∀`/`∃`
///   over ℕ;
/// - the project's own definitions over ℕ ([definition]): plain ones, and
///   structural recursion on a natural number (`match n: 0 ↦ … k + 1 ↦ …`),
///   compiled to `Nat.rec`.
///
/// Instances are `Init`'s (`instAddNat`, `instLENat`, …), held by the
/// native snapshot. Anything else throws [NativeUnsupported]: the
/// obligation is left to Lean, never approximated.
///
/// The result need not be Lean's own elaboration: offline verification
/// links statements back to ProofLang by semantic hash, and definitions by
/// compiling them again ([definition] is deterministic) and comparing.
final class NativeElaborator {
  /// The project definitions compiled so far, by ProofLang reference: the
  /// constants statements may mention.
  final Map<ConstRef, KName> constants;

  /// Why each project definition that failed to compile natively failed:
  /// reported with every obligation that mentions it, which would otherwise
  /// only say it is not compiled.
  final Map<ConstRef, String> failures = {};

  NativeElaborator([Map<ConstRef, KName>? constants])
    : constants = constants ?? {};

  static final _one = [Level.zero.succ()];
  static Expr _c(String n, [List<Level> ls = const []]) =>
      Const(KName.parse(n), ls);
  static final nat = _c('Nat');

  /// `∀ context, goal` as a closed kernel term.
  Expr statement(List<IrContextEntry> context, IrTerm goal) {
    var body = term(goal);
    for (final e in context.reversed) {
      if (e.kind == ContextKind.instance) {
        throw const NativeUnsupported('instance parameters');
      }
      body = Pi(KName.parse(e.binder.name), _type(e.binder.type), body);
    }
    return body;
  }

  /// The kernel type and value of a project definition [d] (see the class
  /// comment for what is supported). [self] is its kernel name, for the
  /// recursive calls of a `match` on a natural number.
  (Expr, Expr) definition(IrDefinition d, KName self) {
    if (d.params.any((p) => p.kind == ContextKind.instance)) {
      throw const NativeUnsupported('instance parameters');
    }
    final paramTypes = [for (final p in d.params) _type(p.binder.type)];
    final result = _type(d.type);
    Expr overParams(Expr body, Expr Function(KName, Expr, Expr) binder) {
      for (var i = d.params.length - 1; i >= 0; i--) {
        body = binder(
          KName.parse(d.params[i].binder.name),
          paramTypes[i],
          body,
        );
      }
      return body;
    }

    final type = overParams(result, (n, t, b) => Pi(n, t, b));
    final Expr body;
    if (d.value case IrMatch(scrutinees: [IrBVar(index: final j)], :final arms)
        when d.recursive) {
      body = _natRec(d, self, j, arms, result);
    } else {
      if (_mentions(d.value, d.ref)) {
        throw const NativeUnsupported('this form of recursion');
      }
      body = term(d.value);
    }
    return (type, overParams(body, (n, t, b) => Lam(n, t, b)));
  }

  /// `Nat.rec (λ _, R) base (λ k ih, step) n`, for `match n: 0 ↦ base;
  /// k + 1 ↦ step` where `step`'s recursive calls are `self(…, k, …)`
  /// with every other argument the definition's own parameter: those
  /// become `ih`.
  Expr _natRec(
    IrDefinition d,
    KName self,
    int j,
    List<IrMatchArm> arms,
    Expr result,
  ) {
    final n = d.params.length;
    // The matched parameter: de Bruijn index j counts from the last.
    final matched = n - 1 - j;
    if (matched < 0 || !_isNat(d.params[matched].binder.type)) {
      throw const NativeUnsupported('recursion on something other than ℕ');
    }
    IrMatchArm? zero, succ;
    for (final a in arms) {
      final pat = a.patterns.single;
      if (a.vars.isEmpty && pat is IrNatLit && pat.value == BigInt.zero) {
        zero = a;
      } else if (a.vars.length == 1 &&
          pat is IrBinary &&
          pat.op == IrBinaryOp.add &&
          pat.left is IrBVar &&
          (pat.left as IrBVar).index == 0 &&
          pat.right is IrNatLit &&
          (pat.right as IrNatLit).value == BigInt.one) {
        succ = a;
      }
    }
    if (zero == null || succ == null || arms.length != 2) {
      throw const NativeUnsupported('a match other than `0 ↦ …, k + 1 ↦ …`');
    }
    if (_mentions(zero.body, d.ref)) {
      throw const NativeUnsupported('recursion in the base case');
    }
    final base = term(zero.body);
    // The step, under `k` (index 0) — recursive calls replaced by a marker,
    // then put under `k, ih`: everything shifts by one, the marker becomes
    // `ih` (index 0 at its depth).
    final marker = FVar(-1);
    final step = _t(succ.body, 0, (args, depth) {
      if (args.length != n) return null;
      for (var i = 0; i < n; i++) {
        final a = args[i];
        // Under the arm's `k` (+1) and [depth] binders, parameter i is
        // index depth + 1 + (n - 1 - i); `k` is index depth.
        final want = i == matched ? depth : depth + 1 + (n - 1 - i);
        if (a is! IrBVar || a.index != want) return null;
      }
      return marker;
    }, self: d.ref);
    final stepBody = abstractFVars(liftLooseBVars(step, 1), [marker]);
    final motiveType = liftLooseBVars(result, 1);
    return mkApp(Const(KName.parse('Nat.rec'), _one), [
      Lam(KName.parse('_'), nat, motiveType),
      base,
      Lam(
        KName.parse('k'),
        nat,
        Lam(KName.parse('ih'), liftLooseBVars(result, 1), stepBody),
      ),
      BVar(j),
    ]);
  }

  /// Whether [t] mentions the constant [ref] anywhere. [definition] and
  /// [_natRec] use it to reject recursion outside the one compiled form
  /// (the step of a `match` on ℕ) before translating.
  static bool _mentions(IrTerm t, ConstRef ref) {
    var found = false;
    ir.transformTerm(t, (x, _) {
      if (x is IrConst && x.ref == ref) found = true;
      return null;
    });
    return found;
  }

  /// A binder's type (a context entry or definition parameter): ℕ, `Prop`,
  /// or a proposition (a hypothesis). Anything else fails in [term].
  Expr _type(IrTerm t) {
    if (_isNat(t)) return nat;
    if (t is IrSort && t.isProp) return Sort(Level.zero);
    // A proposition used as a hypothesis type.
    return term(t);
  }

  /// Whether the IR type [t] is ℕ: the only carrier of the fragment.
  bool _isNat(IrTerm t) => t is IrConst && t.ref == Prelude.nat.ref;

  Expr term(IrTerm t) => _t(t, 0, null);

  /// [t] as a kernel term, under [depth] binders of its own; [selfCall]
  /// rewrites the recursive calls of a definition being compiled ([self]).
  Expr _t(
    IrTerm t,
    int depth,
    Expr? Function(List<IrTerm> args, int depth)? selfCall, {
    ConstRef? self,
  }) {
    Expr go(IrTerm x, [int inner = 0]) =>
        _t(x, depth + inner, selfCall, self: self);
    switch (t) {
      case IrBVar(:final index):
        return BVar(index);
      case IrNatLit(:final value, :final type):
        if (!_isNat(type) && type is! IrHole) {
          throw const NativeUnsupported('a numeral that is not natural');
        }
        // `@OfNat.ofNat ℕ n (instOfNatNat n)`, as Lean writes numerals.
        final lit = NatLit(value);
        return mkApp(_c('OfNat.ofNat', [Level.zero]), [
          nat,
          lit,
          App(_c('instOfNatNat'), lit),
        ]);
      case IrBoolProp(:final value):
        return _c(value ? 'True' : 'False');
      case IrUnary(op: IrUnaryOp.not, :final operand):
        return App(_c('Not'), go(operand));
      case IrBinary(:final op, :final left, :final right):
        return _binary(op, go(left), () => go(right));
      case IrQuant(
        kind: IrQuantKind.forall,
        :final binder,
        bound: null,
        :final body,
      ):
        return Pi(KName.parse(binder.name), _binderType(binder), go(body, 1));
      case IrQuant(
        kind: IrQuantKind.exists,
        :final binder,
        bound: null,
        :final body,
      ):
        final ty = _binderType(binder);
        return mkApp(_c('Exists', _one), [
          ty,
          Lam(KName.parse(binder.name), ty, go(body, 1)),
        ]);
      case IrConst() || IrApp() when _projectHead(t) != null:
        final (head, args) = ir.appSpine(t);
        final ref = (head as IrConst).ref;
        if (ref == self) {
          final r = selfCall?.call(args, depth);
          if (r == null) {
            throw const NativeUnsupported('this form of recursion');
          }
          return r;
        }
        final name = constants[ref];
        if (name == null) {
          final why = failures[ref];
          throw NativeUnsupported(
            'it uses ${ref.qualified}, which is not compiled natively'
            '${why == null ? '' : ': $why'}',
          );
        }
        return mkApp(Const(name, const []), [for (final a in args) go(a)]);
      default:
        throw NativeUnsupported('${t.runtimeType} terms');
    }
  }

  /// The project constant heading [t], if it is a known (compiled) one, or
  /// the definition being compiled.
  ConstRef? _projectHead(IrTerm t) {
    final (head, _) = ir.appSpine(t);
    if (head is! IrConst) return null;
    return constants.containsKey(head.ref) || !head.ref.isStd ? head.ref : null;
  }

  Expr _binderType(IrBinder b) {
    if (!_isNat(b.type)) {
      throw const NativeUnsupported('quantifiers over other types than ℕ');
    }
    return nat;
  }

  Expr _binary(IrBinaryOp op, Expr a, Expr Function() b) {
    Expr arith(String h, Expr instance) => mkApp(
      _c(h, [Level.zero, Level.zero, Level.zero]),
      [nat, nat, nat, instance, a, b()],
    );
    Expr homog(String h, String cls) => arith(
      h,
      mkApp(_c('inst$cls', [Level.zero]), [nat, _c(_natInstance(cls))]),
    );
    switch (op) {
      case IrBinaryOp.add:
        return homog('HAdd.hAdd', 'HAdd');
      case IrBinaryOp.sub:
        return homog('HSub.hSub', 'HSub');
      case IrBinaryOp.mul:
        return homog('HMul.hMul', 'HMul');
      case IrBinaryOp.div:
        return homog('HDiv.hDiv', 'HDiv');
      case IrBinaryOp.mod:
        return homog('HMod.hMod', 'HMod');
      case IrBinaryOp.pow:
        // `@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat))
        // a b`: `instPowNat` is generic (`[NatPow α] → Pow α ℕ`).
        return arith(
          'HPow.hPow',
          mkApp(_c('instHPow', [Level.zero, Level.zero]), [
            nat,
            nat,
            mkApp(_c('instPowNat', [Level.zero]), [nat, _c('instNatPowNat')]),
          ]),
        );
      case IrBinaryOp.eq:
        return mkApp(_c('Eq', _one), [nat, a, b()]);
      case IrBinaryOp.ne:
        return mkApp(_c('Ne', _one), [nat, a, b()]);
      case IrBinaryOp.le:
        return mkApp(_c('LE.le', [Level.zero]), [nat, _c('instLENat'), a, b()]);
      case IrBinaryOp.lt:
        return mkApp(_c('LT.lt', [Level.zero]), [nat, _c('instLTNat'), a, b()]);
      case IrBinaryOp.ge:
        return mkApp(_c('GE.ge', [Level.zero]), [nat, _c('instLENat'), a, b()]);
      case IrBinaryOp.gt:
        return mkApp(_c('GT.gt', [Level.zero]), [nat, _c('instLTNat'), a, b()]);
      case IrBinaryOp.and:
        return mkApp(_c('And'), [a, b()]);
      case IrBinaryOp.or:
        return mkApp(_c('Or'), [a, b()]);
      case IrBinaryOp.iff:
        return mkApp(_c('Iff'), [a, b()]);
      case IrBinaryOp.implies:
        // IR implications have no binder; the kernel Π does.
        return Pi(KName.anonymous, a, liftLooseBVars(b(), 1));
      default:
        throw NativeUnsupported('the operator ${op.symbol}');
    }
  }

  /// The `Init` instance of [cls]'s homogeneous class on ℕ.
  static String _natInstance(String cls) => switch (cls) {
    'HAdd' => 'instAddNat',
    'HSub' => 'instSubNat',
    'HMul' => 'instMulNat',
    'HDiv' => 'Nat.instDiv',
    'HMod' => 'Nat.instMod',
    _ => throw ArgumentError(cls),
  };
}

/// The regular hints of a native definition: one above the highest
/// definition its value unfolds to (Lean's definitional height), so lazy
/// δ-reduction unfolds it first.
Hints nativeHints(Expr value, KernelEnv env) {
  var h = 0;
  final seen = <Expr>{};
  void go(Expr e) {
    if (!seen.add(e)) return;
    switch (e) {
      case Const(:final name):
        final d = env[name];
        if (d is DefinitionDecl && d.hints is RegularHints) {
          final dh = (d.hints as RegularHints).height;
          if (dh + 1 > h) h = dh + 1;
        }
      case App(:final fn, :final arg):
        go(fn);
        go(arg);
      case Lam(:final type, :final body) || Pi(:final type, :final body):
        go(type);
        go(body);
      default:
    }
  }

  go(value);
  return RegularHints(h);
}
