// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// A module elaborated again from what its declarations elaborated to before
/// (since 0.156.0): as from nothing, and only what may come out otherwise.
void main() {
  // `Pair` is mentioned by `Twin`'s unfolding, and `Twin` by `twin`; `loose` by
  // none, and it mentions none.
  const texts = {
    'Pair': 'extern Pair(A: Type(u)) → Type(u) = Pair\n',
    'Twin': 'extern Twin(A: Type(u)) → Type(u) = Twin unfolds to Pair(A)\n',
    'make': 'extern make(A: Type(u), a: A) → Pair(A) = make\n',
    'eat': 'extern eat(A: Type(u), t: Twin(A)) → ℕ = eat\n',
    'loose': 'definition loose(n: ℕ) → ℕ: n + 1\n',
    'twin': 'theorem twin(A: Type(u), a: A): eat(A, make(A, a)) = 0\n',
  };

  /// [texts] elaborated whole, filling [memory].
  Compilation whole(Map<String, String> texts, [ElaborationMemory? memory]) =>
      Compilation.run(
        MemorySourceProvider({
          'proj/M.prooflang': 'module M\n\n${texts.values.join('\n')}',
        }),
        root: 'proj',
        entryPaths: const ['proj/M.prooflang'],
        memory: memory,
        declarationTexts: memory == null ? const {} : texts,
      );

  IrDecl? declOf(Compilation c, String name) => c.elaboration.modules
      .expand((m) => m.decls)
      .where((d) => d.ref.name == name)
      .firstOrNull;

  /// What [again] made of [texts] is what elaborating them whole does.
  void expectAsWhole(Compilation again, Map<String, String> texts) {
    final expected = whole(texts);
    expect(moduleNamed(again, 'M').hashes, moduleNamed(expected, 'M').hashes);
  }

  test('nothing is elaborated again when nothing changed', () {
    final memory = ElaborationMemory();
    final first = whole(texts, memory);
    expectClean(first);
    final again = Compilation.again('M', texts, memory);
    expectAsWhole(again, texts);
    for (final name in texts.keys) {
      expect(declOf(again, name), same(declOf(first, name)), reason: name);
    }
  });

  test('without an unfolding, only what asked for it is elaborated', () {
    final memory = ElaborationMemory();
    final first = whole(texts, memory);
    final opaque = {
      ...texts,
      'Twin': 'extern Twin(A: Type(u)) → Type(u) = Twin\n',
    };
    final again = Compilation.again('M', opaque, memory);
    expectAsWhole(again, opaque);
    // `twin` gives a `Pair` where a `Twin` is asked.
    expect(declOf(first, 'twin'), isNotNull);
    expect(declOf(again, 'twin'), isNull);
    expect(declOf(again, 'eat'), same(declOf(first, 'eat')));
    expect(declOf(again, 'loose'), same(declOf(first, 'loose')));
    // And as before once it is back: the first result is still there.
    final back = Compilation.again('M', texts, memory);
    expectAsWhole(back, texts);
    expect(declOf(back, 'twin'), same(declOf(first, 'twin')));
  });

  test('a name declared since is found by what missed it', () {
    final memory = ElaborationMemory();
    final without = {...texts}..remove('eat');
    final first = whole(without, memory);
    expect(declOf(first, 'twin'), isNull);
    final again = Compilation.again('M', texts, memory);
    expectAsWhole(again, texts);
    expect(declOf(again, 'twin'), isNotNull);
  });

  test("another meaning changes the hash of what mentions it", () {
    final memory = ElaborationMemory();
    final first = whole(texts, memory);
    final other = {...texts, 'loose': 'definition loose(n: ℕ) → ℕ: n + 2\n'};
    final user = {'user': 'theorem user(n: ℕ): loose(n) = loose(n)\n'};
    final again = Compilation.again('M', {...texts, ...user}, memory);
    final changed = Compilation.again('M', {...other, ...user}, memory);
    expectAsWhole(changed, {...other, ...user});
    expect(declOf(changed, 'twin'), same(declOf(first, 'twin')));
    String? hash(Compilation c) =>
        moduleNamed(c, 'M').hashes[const ConstRef('M', 'user')];
    expect(hash(changed), isNot(hash(again)));
  });

  test('a renamed parameter is another signature', () {
    final memory = ElaborationMemory();
    whole(texts, memory);
    // The name an implicit argument is given by.
    final user = {
      'size': 'extern size({A: Type(u)}, t: Pair(A)) → ℕ = size\n',
      'user': 'theorem user(B: Type(u), t: Pair(B)): size{A := B}(t) = 0\n',
    };
    final before = Compilation.again('M', {...texts, ...user}, memory);
    expect(declOf(before, 'user'), isNotNull);
    final renamed = {
      ...texts,
      ...user,
      'size': 'extern size({C: Type(u)}, t: Pair(C)) → ℕ = size\n',
    };
    final again = Compilation.again('M', renamed, memory);
    expect(declOf(again, 'user'), isNull);
    expectAsWhole(again, renamed);
    expectAsWhole(before, {...texts, ...user});
  });

  test('one text that does not parse leaves no module, as the whole', () {
    final memory = ElaborationMemory();
    whole(texts, memory);
    final broken = {...texts, 'loose': 'definition loose(n: ℕ → ℕ: n\n'};
    expect(whole(broken).elaboration.modules, isEmpty);
    final again = Compilation.again('M', broken, memory);
    expect(again.elaboration.modules, isEmpty);
    expect(again.elaboration.skipped, ['M']);
    expectAsWhole(Compilation.again('M', texts, memory), texts);
  });

  test('a module no import has is not remembered', () {
    final memory = ElaborationMemory();
    const cls = {'Magma': 'class Magma(A: Type):\n  op: A → A → A\n'};
    final c = whole(cls, memory);
    expectClean(c);
    expect(c.environment.recorder, isNull);
  });
}
