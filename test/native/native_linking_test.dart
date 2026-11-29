// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_check.dart';
import 'package:prooflang/src/kernel/kernel_env.dart';
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/lean/lean_names.dart';
import 'package:prooflang/src/native/native_elaborator.dart';
import 'package:prooflang/src/native/native_linking.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// Linking a certified definition to ProofLang's by proof
/// (`linkDefinitionByProof`): a definition equal at every argument links,
/// and one that differs anywhere never does. "Theirs" is another ProofLang
/// definition compiled natively, standing in for Lean's compilation (the
/// Lean-backed offline tests link real `brecOn` compilations).
void main() {
  late List<String> snapshot;
  setUpAll(() {
    snapshot = File('lib/src/native/init_snapshot.plcert').readAsLinesSync();
  });

  /// Compiles the definitions `theirs` and `ours` of [source] natively into
  /// a fresh snapshot environment; whether `theirs` links to `ours`.
  bool links(String source) {
    final env = checkCertificate(snapshot).env;
    final c = compileOne(source);
    expectClean(c);
    final elaborator = NativeElaborator(null, env);
    final decls = <String, DefinitionDecl>{};
    for (final d in moduleNamed(c, 'M').decls) {
      final name = KName.parse(LeanNames.declaration(d.ref));
      if (d is IrInductive) {
        final (type, ctors) = elaborator.inductive(d, name);
        final kernel = Kernel(env)..addInductiveBlock([type], ctors);
        kernel.add(
          kernel.generatedRecursor(name.str('rec'), [KName.parse('u')])!,
        );
        continue;
      }
      if (d is! IrDefinition) continue;
      final (type, value) = elaborator.definition(d, name);
      final decl = DefinitionDecl(
        name,
        const [],
        type,
        value,
        nativeHints(value, env),
      );
      Kernel(env).add(decl);
      decls[d.ref.name] = decl;
    }
    return linkDefinitionByProof(env, decls['theirs']!, decls['ours']!);
  }

  group('equal at every argument: linked', () {
    test('a plain definition, definitionally equal', () {
      expect(
        links('''
definition theirs(n ∈ ℕ) → ℕ: n + 1 + 1
definition ours(n ∈ ℕ) → ℕ: n + 2
'''),
        isTrue,
      );
    });

    test('structural recursion with the same steps', () {
      // Two compilations of the same recursion: linked case by case, each
      // step by `congr` on the induction hypothesis.
      expect(
        links('''
definition theirs(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ 2 * theirs(k)

definition ours(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ 2 * ours(k)
'''),
        isTrue,
      );
    });

    test('structural recursion on a user type', () {
      expect(
        links('''
inductive Tree:
    leaf
    node(l: Tree, r: Tree)

definition theirs(t: Tree) → ℕ:
    match t:
        leaf ↦ 0
        node(l, r) ↦ theirs(l) + theirs(r) + 1

definition ours(t: Tree) → ℕ:
    match t:
        leaf ↦ 0
        node(l, r) ↦ ours(l) + ours(r) + 1
'''),
        isTrue,
      );
    });
  });

  group('different anywhere: never linked', () {
    test('a plain definition', () {
      expect(
        links('''
definition theirs(n ∈ ℕ) → ℕ: n + 2
definition ours(n ∈ ℕ) → ℕ: n + 1
'''),
        isFalse,
      );
    });

    test('a different base case', () {
      expect(
        links('''
definition theirs(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ (k + 1) * theirs(k)

definition ours(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ (k + 1) * ours(k)
'''),
        isFalse,
      );
    });

    test('a different step', () {
      expect(
        links('''
definition theirs(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ (k + 2) * theirs(k)

definition ours(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ (k + 1) * ours(k)
'''),
        isFalse,
      );
    });

    test('a different type', () {
      expect(
        links('''
definition theirs(n ∈ ℕ) → Prop: n = n
definition ours(n ∈ ℕ) → ℕ: n
'''),
        isFalse,
      );
    });
  });
}
