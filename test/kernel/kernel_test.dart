// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_check.dart';
import 'package:prooflang/src/kernel/kernel_digest.dart';
import 'package:prooflang/src/kernel/kernel_env.dart';
import 'package:prooflang/src/kernel/kernel_pins.dart';
import 'package:prooflang/src/kernel/kernel_pins_data.dart';
import 'package:prooflang/src/kernel/kernel_expr.dart';
import 'package:prooflang/src/kernel/kernel_level.dart';
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/kernel/kernel_type_checker.dart';
import 'package:test/test.dart';

/// ProofLang's kernel (`lib/src/kernel/`). The fixture is a real certificate
/// exported by `ProofLangCertify.lean` from Lean 4.36 (`Init` only):
/// `Nat.add_comm`, `funext`, `Nat.lt_irrefl`, `Lean.Syntax.rec` (a nested
/// inductive) and `Nat.two_pow_pos`, with their whole closure. Every
/// mutation of it must be rejected — the kernel's value is in what it
/// refuses.
void main() {
  final fixture = File('test/kernel/fixtures/init.plcert').readAsLinesSync();

  /// Name record ids by dotted name, read from the `N` records.
  Map<String, String> nameIds(List<String> lines) {
    final byId = <String, String>{'0': ''};
    final out = <String, String>{};
    for (final l in lines) {
      if (!l.startsWith('N ')) continue;
      final p = l.split(' ');
      final parent = byId[p[2]]!;
      final rest = l.substring(p.take(4).join(' ').length + 1);
      final c = p[3] == 's' ? jsonDecode(rest) as String : rest;
      final full = parent.isEmpty ? c : '$parent.$c';
      byId[p[1]] = full;
      out[full] = p[1];
    }
    return out;
  }

  /// The `D` record of [name] in [lines], as its index.
  int declLine(List<String> lines, String name) {
    final id = nameIds(lines)[name]!;
    return lines.indexWhere((l) => l.startsWith('D ') && l.split(' ')[2] == id);
  }

  Matcher rejected([Pattern? message]) => throwsA(
    isA<CertificateError>().having(
      (e) => e.message,
      'message',
      message == null ? anything : contains(message),
    ),
  );

  test('a quoted component is the name inside the quotes (0.134.0)', () {
    // As Lean reads `N.«at»`: names are interned, so equal is identical.
    expect(KName.parse('N.«at».x'), same(KName.parse('N.at.x')));
    expect('${KName.parse('«infix»')}', 'infix');
    expect('${KName.parse('N.«»')}', 'N.«»');
  });

  group('a real certificate', () {
    test('is accepted, down to Init', () {
      final c = checkCertificate(fixture);
      expect(c.env.length, greaterThan(300));
      expect(c.roots.map((r) => '$r'), [
        'Nat.add_comm',
        'funext',
        'Nat.lt_irrefl',
        'Lean.Syntax.rec',
        'Nat.two_pow_pos',
      ]);
      // The nested inductive's auxiliary recursors were generated and
      // matched too.
      expect(c.env[c.name('Lean.Syntax.rec_1')], isA<RecursorDecl>());
    });

    test('a theorem with another theorem\'s proof is rejected', () {
      final lines = List.of(fixture);
      final i = declLine(lines, 'Nat.lt_irrefl');
      final j = declLine(lines, 'Nat.add_comm');
      final p = lines[i].split(' ');
      p[4] = lines[j].split(' ')[4]; // the value
      lines[i] = p.join(' ');
      expect(() => checkCertificate(lines), rejected('declared type'));
    });

    test('a theorem stating something else is rejected', () {
      final lines = List.of(fixture);
      final i = declLine(lines, 'Nat.add_comm');
      final j = declLine(lines, 'Nat.lt_irrefl');
      final p = lines[i].split(' ');
      p[3] = lines[j].split(' ')[3]; // the type
      lines[i] = p.join(' ');
      expect(() => checkCertificate(lines), rejected());
    });

    test('a recursor with swapped computation rules is rejected', () {
      // An unpinned recursor (a pinned one, like `Nat.rec`, is rejected by
      // its pin even earlier): the generated rules must match.
      final lines = List.of(fixture);
      final i = declLine(lines, 'Lean.Syntax.rec');
      final p = lines[i].split(' ');
      // `D REC n t <nall> all… np ni nm nminors k nrules (ctor nf rhs)*`
      final nAll = int.parse(p[4]);
      final rulesAt = 5 + nAll + 6;
      final rhs0 = rulesAt + 2, rhs1 = rulesAt + 5;
      final swapped = p[rhs0];
      p[rhs0] = p[rhs1];
      p[rhs1] = swapped;
      lines[i] = p.join(' ');
      expect(() => checkCertificate(lines), rejected('generates'));
    });

    test('a missing declaration cannot be referred to', () {
      final lines = List.of(fixture)..removeAt(declLine(fixture, 'Nat.add'));
      expect(() => checkCertificate(lines), rejected('unknown constant'));
    });

    test('an unsafe declaration is never acceptable', () {
      final lines = [...fixture, 'D UNSAFE ${nameIds(fixture)['Nat.add']}'];
      expect(() => checkCertificate(lines), rejected('unsafe'));
    });

    test('a redefined built-in (Nat.add) is not Lean\'s: rejected', () {
      // `Nat.add := fun a _ => a` would make `2 + 3` both 5 (literal
      // arithmetic) and 2 (unfolding). The kernel pins forbid it.
      final lines = List.of(fixture);
      final i = declLine(lines, 'Nat.add');
      final p = lines[i].split(' ');
      // Any other value: the pin rejects it before typing even matters.
      p[4] = p[3];
      lines[i] = p.join(' ');
      expect(() => checkCertificate(lines), rejected("not Lean's Nat.add"));
    });

    test('a fake standard axiom is not Lean\'s: rejected', () {
      // `Quot.sound` (which `funext`'s proof uses) stating something else
      // (an earlier declaration's statement: any term before the line).
      final lines = List.of(fixture);
      final i = declLine(lines, 'Quot.sound');
      final earlier = lines
          .sublist(0, i)
          .lastWhere((l) => l.startsWith('D '))
          .split(' ')[3];
      final p = lines[i].split(' ');
      p[3] = earlier;
      lines[i] = p.join(' ');
      expect(() => checkCertificate(lines), rejected("not Lean's Quot.sound"));
    });

    test('a negative literal is not a number: rejected', () {
      final lastExpr = fixture.lastWhere((l) => l.startsWith('E '));
      final id = int.parse(lastExpr.split(' ')[1]) + 1;
      expect(
        () => checkCertificate([...fixture, 'E $id n -1']),
        rejected('unsigned'),
      );
    });

    test('wrong recursive/reflexive flags are rejected', () {
      final lines = List.of(fixture);
      final i = declLine(lines, 'Nat');
      final p = lines[i].split(' ');
      // `D IND n t np ni <nall> all… <nctors> ctors… isRec …`
      final nAll = int.parse(p[6]);
      final at = 7 + nAll;
      final isRecAt = at + 1 + int.parse(p[at]);
      p[isRecAt] = p[isRecAt] == '1' ? '0' : '1';
      lines[i] = p.join(' ');
      expect(() => checkCertificate(lines), rejected());
    });

    test('a truncated certificate is rejected', () {
      expect(() => checkCertificate(['PLCERT 2']), rejected('version-1'));
      expect(() => checkCertificate(const []), rejected('empty'));
    });
  });

  group('pins', () {
    test(
      'streaming digests equal the kernel\'s, declaration by declaration',
      () {
        // Library pins are computed while streaming (`tool/pin_library.dart`)
        // and checked against kernel declarations: the two must agree.
        final streamed = digestCertificateLines(fixture);
        final c = checkCertificate(fixture);
        final digester = ExprDigester();
        var compared = 0;
        for (final d in c.env.decls) {
          expect(streamed['${d.name}'], digester.decl(d), reason: '${d.name}');
          compared++;
        }
        expect(compared, c.env.length);
      },
    );

    test('every kernel pin agrees with the library pins', () {
      final library = parsePins(
        utf8.decode(
          gzip.decode(
            File('lib/src/kernel/pins/mathlib-v4.36.0.pins.gz')
                .readAsBytesSync(),
          ),
        ),
      );
      expect(library.length, greaterThan(100000));
      for (final MapEntry(:key, :value) in kernelPins.entries) {
        expect(library[key], value, reason: key);
      }
    });

    test('a theorem\'s digest ignores its proof; a definition\'s does not', () {
      final c = checkCertificate(fixture);
      final thm = c.env[c.name('Nat.add_comm')] as TheoremDecl;
      final other = c.env[c.name('Nat.lt_irrefl')] as TheoremDecl;
      expect(
        declDigest(
          TheoremDecl(thm.name, thm.levelParams, thm.type, other.value),
        ),
        declDigest(thm),
      );
      final def = c.env[c.name('Nat.add')] as DefinitionDecl;
      final mul = c.env[c.name('Nat.mul')] as DefinitionDecl;
      expect(
        declDigest(
          DefinitionDecl(
            def.name,
            def.levelParams,
            def.type,
            mul.value,
            def.hints,
          ),
        ),
        isNot(declDigest(def)),
      );
    });
  });

  group('inductive types', () {
    final type0 = Sort(Level.zero.succ());
    final bad = KName.parse('Bad');
    final mk = KName.parse('Bad.mk');

    InductiveDecl ind(
      KName n,
      Expr type,
      List<KName> ctors, {
      int params = 0,
      bool isRec = false,
    }) => InductiveDecl(
      n,
      const [],
      type,
      numParams: params,
      numIndices: 0,
      all: [n],
      ctors: ctors,
      isRec: isRec,
      isReflexive: false,
      numNested: 0,
    );

    ConstructorDecl ctor(KName n, KName induct, Expr type, int fields) =>
        ConstructorDecl(
          n,
          const [],
          type,
          induct: induct,
          index: 0,
          numParams: 0,
          numFields: fields,
        );

    test('a non-positive occurrence is rejected', () {
      // inductive Bad | mk : (Bad → Bad) → Bad  — would prove False.
      final badC = Const(bad, const []);
      final k = Kernel();
      expect(
        () => k.addInductiveBlock(
          [
            ind(bad, type0, [mk], isRec: true),
          ],
          [
            ctor(
              mk,
              bad,
              Pi(KName.parse('f'), Pi(KName.anonymous, badC, badC), badC),
              1,
            ),
          ],
        ),
        throwsA(
          isA<KernelError>().having(
            (e) => e.message,
            'message',
            contains('non-positive'),
          ),
        ),
      );
    });

    test('a field in a larger universe is rejected', () {
      // inductive Big : Type | mk : Type → Big  — Type : Type.
      final big = KName.parse('Big');
      final bigMk = KName.parse('Big.mk');
      final k = Kernel();
      expect(
        () => k.addInductiveBlock(
          [
            ind(big, type0, [bigMk]),
          ],
          [
            ctor(
              bigMk,
              big,
              Pi(KName.parse('α'), type0, Const(big, const [])),
              1,
            ),
          ],
        ),
        throwsA(
          isA<KernelError>().having(
            (e) => e.message,
            'message',
            contains('universe too large'),
          ),
        ),
      );
    });

    test('a well-formed type is accepted and its recursor generated', () {
      // inductive Two | a | b, with the recursor Lean would generate.
      final two = KName.parse('Two');
      final a = two.str('a'), b = two.str('b');
      final k = Kernel();
      k.addInductiveBlock(
        [
          ind(two, type0, [a, b]),
        ],
        [
          ctor(a, two, Const(two, const []), 0),
          ConstructorDecl(
            b,
            const [],
            Const(two, const []),
            induct: two,
            index: 1,
            numParams: 0,
            numFields: 0,
          ),
        ],
      );
      expect(k.env[two], isA<InductiveDecl>());
    });

    test('large elimination from a Prop with two constructors is refused', () {
      // inductive POr : Prop | l | r; a recursor into any `Sort u` would
      // let a proof decide data.
      final por = KName.parse('POr');
      final l = por.str('l'), r = por.str('r');
      final prop = Sort(Level.zero);
      final k = Kernel();
      k.addInductiveBlock(
        [
          ind(por, prop, [l, r]),
        ],
        [
          ctor(l, por, Const(por, const []), 0),
          ConstructorDecl(
            r,
            const [],
            Const(por, const []),
            induct: por,
            index: 1,
            numParams: 0,
            numFields: 0,
          ),
        ],
      );
      final u = KName.parse('u');
      // `POr.rec.{u} : (motive : POr → Sort u) → … `
      final fakeRec = RecursorDecl(
        por.str('rec'),
        [u],
        Pi(
          KName.parse('motive'),
          Pi(KName.anonymous, Const(por, const []), Sort(LParam(u))),
          Sort(LParam(u)),
        ),
        all: [por],
        numParams: 0,
        numIndices: 0,
        numMotives: 1,
        numMinors: 2,
        k: false,
        rules: const [],
      );
      expect(() => k.add(fakeRec), throwsA(isA<KernelError>()));
    });
  });

  group('reduction and definitional equality', () {
    late CheckedCertificate base;
    setUpAll(() => base = checkCertificate(fixture));

    Expr nat(int n) => NatLit(BigInt.from(n));
    Expr natAdd(Expr a, Expr b) =>
        mkApp(Const(base.name('Nat.add'), const []), [a, b]);
    final one = [Level.zero.succ()];

    /// `@Eq ℕ a b`.
    Expr eqNat(Expr a, Expr b) => mkApp(Const(base.name('Eq'), one), [
      Const(base.name('Nat'), const []),
      a,
      b,
    ]);

    /// `@Eq.refl ℕ a`.
    Expr refl(Expr a) => mkApp(Const(base.name('Eq.refl'), one), [
      Const(base.name('Nat'), const []),
      a,
    ]);

    test('literal arithmetic: 2 + 2 = 4 by rfl, and 2 + 2 = 5 is not', () {
      final k = Kernel(base.env);
      k.add(
        TheoremDecl(
          KName.parse('four'),
          const [],
          eqNat(natAdd(nat(2), nat(2)), nat(4)),
          refl(nat(4)),
        ),
      );
      expect(
        () => k.add(
          TheoremDecl(
            KName.parse('five'),
            const [],
            eqNat(natAdd(nat(2), nat(2)), nat(5)),
            refl(nat(5)),
          ),
        ),
        throwsA(isA<KernelError>()),
      );
    });

    test('big literals compute (GMP-style), not by unary recursion', () {
      final tc = TypeChecker(base.env);
      final big = BigInt.parse('123456789012345678901234567890');
      expect(
        tc.isDefEq(natAdd(NatLit(big), NatLit(big)), NatLit(big * BigInt.two)),
        isTrue,
      );
    });

    test('η: λ x, f x ≡ f', () {
      final tc = TypeChecker(base.env);
      final natC = Const(base.name('Nat'), const []);
      final f = tc.mkLocal(KName.parse('f'), Pi(KName.anonymous, natC, natC));
      expect(
        tc.isDefEq(Lam(KName.parse('x'), natC, App(f, BVar(0))), f),
        isTrue,
      );
    });

    test('proof irrelevance: any two proofs of a proposition are equal', () {
      final tc = TypeChecker(base.env);
      final p = tc.mkLocal(KName.parse('p'), Sort(Level.zero));
      final h1 = tc.mkLocal(KName.parse('h1'), p);
      final h2 = tc.mkLocal(KName.parse('h2'), p);
      expect(tc.isDefEq(h1, h2), isTrue);
      // …but two different naturals are not.
      final natC = Const(base.name('Nat'), const []);
      final x = tc.mkLocal(KName.parse('x'), natC);
      final y = tc.mkLocal(KName.parse('y'), natC);
      expect(tc.isDefEq(x, y), isFalse);
    });

    test('running out of fuel is a rejection', () {
      // Re-checking a real proof takes far more than 10 steps.
      final thm = base.env[base.name('Nat.two_pow_pos')] as TheoremDecl;
      final tc = TypeChecker(base.env, fuel: 10);
      expect(() => tc.infer(thm.value), throwsA(isA<KernelError>()));
    });

    test('a loose bound variable is never well-typed', () {
      final k = Kernel(base.env);
      expect(
        () => k.add(AxiomDecl(KName.parse('loose'), const [], BVar(0))),
        throwsA(isA<KernelError>()),
      );
    });
  });

  group('universe levels', () {
    final u = LParam(KName.parse('u')), v = LParam(KName.parse('v'));

    test('max is commutative and absorbs smaller terms', () {
      expect(Level.isEquiv(LMax(u, v), LMax(v, u)), isTrue);
      expect(Level.isEquiv(LMax(u, u.succ()), u.succ()), isTrue);
      expect(Level.isEquiv(LMax(u, Level.zero), u), isTrue);
    });

    test('imax is max unless its right side is 0', () {
      expect(Level.isEquiv(LIMax(u, Level.zero), Level.zero), isTrue);
      expect(Level.isEquiv(LIMax(u, v.succ()), LMax(u, v.succ())), isTrue);
      // At v = 0 they differ: imax u 0 = 0, max u 0 = u.
      expect(Level.isEquiv(LIMax(u, v), LMax(u, v)), isFalse);
    });

    test('geq', () {
      expect(Level.geq(u.succ(), u), isTrue);
      expect(Level.geq(u, u.succ()), isFalse);
      expect(Level.geq(LMax(u, v), v), isTrue);
      expect(Level.geq(u, v), isFalse);
    });
  });
}
