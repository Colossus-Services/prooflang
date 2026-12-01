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
import 'package:prooflang/src/lean/toolchain.dart';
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
  /// a fresh snapshot environment (of [certificate], default the snapshot);
  /// whether `theirs` links to `ours`.
  bool links(String source, {List<String>? certificate}) {
    final env = checkCertificate(certificate ?? snapshot).env;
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
    return linkDefinitionByProof(
      env,
      decls['theirs']!,
      decls['ours']!,
      allowedAxioms: LeanToolchain.allowedAxioms,
    );
  }

  /// The snapshot with its `congr` theorem turned into an *axiom* of the
  /// same statement: what a hostile certificate would do with a forged one
  /// (any statement is accepted for an axiom).
  List<String> congrAsAxiom() {
    final id = snapshot
        .firstWhere((l) => RegExp(r'^N \d+ 0 s "congr"$').hasMatch(l))
        .split(' ')[1];
    return [
      for (final l in snapshot)
        if (l.startsWith('D THM $id '))
          // `D THM name type value lps…` → `D AX name type lps…`
          () {
            final p = l.split(' ');
            return ['D', 'AX', p[2], p[3], ...p.skip(5)].join(' ');
          }()
        else
          l,
    ];
  }

  test('the verifier\'s names cannot be pre-empted by a certificate', () {
    // A certificate declaring the name the verifier would use: another is
    // taken, so the link does not fail on "already declared".
    final env = checkCertificate(snapshot).env;
    expect('${freshName(env, 'Eq.refl')}', 'Eq.refl_1');
    expect(
      '${freshName(env, '_prooflang.linked.M.f')}',
      '_prooflang.linked.M.f',
    );
  });

  group('a certificate axiom in the proof: never linked', () {
    const recursive = '''
definition theirs(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ 2 * theirs(k)

definition ours(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ 2 * ours(k)
''';

    test('the honest snapshot links it', () {
      expect(links(recursive), isTrue);
    });

    test('a congr that is an axiom refuses it', () {
      // The step's proof uses `congr`; were it a forged axiom, a wrong
      // step would pass: linking must refuse whatever its statement.
      expect(links(recursive, certificate: congrAsAxiom()), isFalse);
    });

    test('a plain definition needs no congr, and still links', () {
      expect(
        links('''
definition theirs(n ∈ ℕ) → ℕ: n + 1 + 1
definition ours(n ∈ ℕ) → ℕ: n + 2
''', certificate: congrAsAxiom()),
        isTrue,
      );
    });
  });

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

    test('course-of-values recursion, by a window (0.32.0)', () {
      // `fib`: the window at `k` is `(theirs(k), theirs(k + 1))`, by
      // `Nat.rec`, then the first component. (The offline Lean tests link
      // Lean's own `brecOn` compilation: the recursion example.)
      expect(
        links('''
definition theirs(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ 1
        k + 2 ↦ theirs(k) + theirs(k + 1)

definition ours(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ 1
        k + 2 ↦ ours(k) + ours(k + 1)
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

    test('a reflexive type, its function field by funext (0.49.0)', () {
      expect(
        links('''
inductive Ord:
    zero
    succ(o: Ord)
    lim(f: ℕ → Ord)

definition theirs(o: Ord) → Ord:
    match o:
        zero ↦ zero
        succ(p) ↦ succ(succ(theirs(p)))
        lim(f) ↦ lim(fun n ↦ theirs(f(n)))

definition ours(o: Ord) → Ord:
    match o:
        zero ↦ zero
        succ(p) ↦ succ(succ(ours(p)))
        lim(f) ↦ lim(fun n ↦ ours(f(n)))
'''),
        isTrue,
      );
    });

    test('a field that is a function of two arguments, not recursive', () {
      // `op` is no recursive field: no hypothesis, nothing for `funext`.
      expect(
        links('''
inductive Op:
    stop
    mk(op: ℕ → ℕ → ℕ, rest: Op)

definition theirs(o: Op) → ℕ:
    match o:
        stop ↦ 0
        mk(op, rest) ↦ op(1, 2) + theirs(rest)

definition ours(o: Op) → ℕ:
    match o:
        stop ↦ 0
        mk(op, rest) ↦ op(1, 2) + ours(rest)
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

    test('a window with a different base case or step (0.32.0)', () {
      for (final (one, step) in [
        ('2', 'ours(k) + ours(k + 1)'),
        ('1', 'ours(k) + 2 * ours(k + 1)'),
      ]) {
        expect(
          links('''
definition theirs(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ 1
        k + 2 ↦ theirs(k) + theirs(k + 1)

definition ours(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ $one
        k + 2 ↦ $step
'''),
          isFalse,
          reason: '1 ↦ $one, k + 2 ↦ $step',
        );
      }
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

    test('a reflexive type with a different limit step', () {
      expect(
        links('''
inductive Ord:
    zero
    succ(o: Ord)
    lim(f: ℕ → Ord)

definition theirs(o: Ord) → Ord:
    match o:
        zero ↦ zero
        succ(p) ↦ succ(theirs(p))
        lim(f) ↦ lim(fun n ↦ theirs(f(n + 1)))

definition ours(o: Ord) → Ord:
    match o:
        zero ↦ zero
        succ(p) ↦ succ(ours(p))
        lim(f) ↦ lim(fun n ↦ ours(f(n)))
'''),
        isFalse,
      );
    });
  });
}
