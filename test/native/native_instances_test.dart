// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_env.dart';
import 'package:prooflang/src/kernel/kernel_expr.dart';
import 'package:prooflang/src/kernel/kernel_level.dart';
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/kernel/kernel_type_checker.dart';
import 'package:prooflang/src/native/native_build.dart';
import 'package:prooflang/src/native/native_instances.dart';
import 'package:test/test.dart';

/// The instance resolver (`NativeInstances`) over the Mathlib snapshot:
/// from a local instance through the classes' parent projections, and
/// from the global instances of a concrete type.
void main() {
  late KernelEnv env;
  late NativeInstances resolver;
  setUpAll(() {
    env = checkCertificate(loadMathlibSnapshot()).env;
    resolver = NativeInstances.of(env);
  });

  // A carrier and a local instance, as free variables (the resolver does
  // not type them: it follows the types it is given).
  final x = FVar(987654), inst = FVar(987655);
  Expr cls(String c, [Expr? carrier]) =>
      App(Const(KName.parse(c), [Level.zero]), carrier ?? x);

  test('a Group instance gives its parents\' operations', () {
    for (final goal in ['Mul', 'One', 'Inv', 'Monoid', 'DivInvMonoid']) {
      final found = resolver.resolve(cls(goal), [(inst, cls('Group'))]);
      expect(found, isNotNull, reason: goal);
    }
  });

  test('what a Group does not give is not found', () {
    // `Add` is not a parent of `Group` (a multiplicative structure).
    expect(resolver.resolve(cls('Add'), [(inst, cls('Group'))]), isNull);
  });

  test('a path found is a well-typed instance of its class', () {
    // Typed locals this time: `G : Type`, `inst : Group G`.
    final tc = TypeChecker(env);
    final g = tc.mkLocal(KName.parse('G'), Sort(Level.zero.succ()));
    final i = tc.mkLocal(KName.parse('inst'), cls('Group', g));
    for (final goal in ['Mul', 'Inv', 'One']) {
      final found = resolver.resolve(cls(goal, g), [(i, cls('Group', g))])!;
      expect(tc.isDefEq(tc.infer(found), cls(goal, g)), isTrue, reason: goal);
    }
  });
}
