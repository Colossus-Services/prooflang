// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/ir/ir_same.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/ir/recorded_answers.dart';
import 'package:test/test.dart';

enum _Question { colour, size }

/// What an import's later checks rest on (since 0.156.0): the questions written
/// down while a declaration is worked on, and what counts as the same answer.
void main() {
  bool equal(Object? a, Object? b) => a == b;

  group('AnswerRecorder', () {
    test('writes down each question once, those with no answer too', () {
      final recorder = AnswerRecorder()
        ..note(_Question.size, 'before', 1)
        ..begin()
        ..note(_Question.colour, 'x', 'red')
        ..note(_Question.colour, 'x', 'red')
        ..note(_Question.size, 'x', null);
      final asked = recorder.end();
      expect(
        [for (final a in asked) (a.question, a.subject)],
        [(_Question.colour, 'x'), (_Question.size, 'x')],
      );
      expect(asked.last.holds(null, equal), isTrue);
      expect(asked.last.holds(3, equal), isFalse);
      expect(recorder.isRecording, isFalse);
    });

    test('shares an answer between the declarations that got it', () {
      final recorder = AnswerRecorder()
        ..begin()
        ..note(_Question.size, 'x', (1, 2));
      final first = recorder.end().single;
      recorder
        ..begin()
        ..note(_Question.size, 'x', (1, 2));
      expect(recorder.end().single, same(first));
    });

    test('keeps both answers to a question answered otherwise later', () {
      final recorder = AnswerRecorder()
        ..begin()
        ..note(_Question.size, 'x', null)
        ..note(_Question.size, 'x', 2);
      final asked = recorder.end();
      expect(asked, hasLength(2));
      expect(asked.every((a) => a.holds(2, equal)), isFalse);
    });
  });

  test('an answer holds again after one that did not', () {
    final answer = RecordedAnswer(_Question.size, 'x', 'one');
    expect(answer.holds('two', equal), isFalse);
    expect(answer.holds('two', equal), isFalse);
    expect(answer.holds('one', equal), isTrue);
  });

  group('sameTerm', () {
    const nat = IrConst(ConstRef.std('Nat'));
    IrTerm lambda(String name) => IrLam(IrBinder(name, nat), IrBVar(0, name));

    test('tells names apart, which == does not', () {
      expect(lambda('x'), lambda('y'));
      expect(sameTerm(lambda('x'), lambda('y')), isFalse);
      expect(sameTerm(lambda('x'), lambda('x')), isTrue);
    });

    test('tells the type of a comparison apart, which == does not', () {
      const x = IrBVar(0, 'x');
      const plain = IrBinary(IrBinaryOp.le, x, x);
      const at = IrBinary(IrBinaryOp.le, x, x, at: nat);
      expect(plain, at);
      expect(sameTerm(plain, at), isFalse);
      expect(
        sameTerm(at, const IrBinary(IrBinaryOp.le, x, x, at: nat)),
        isTrue,
      );
    });

    test('compares applications to the head and by their length', () {
      const f = IrBVar(0, 'f');
      expect(
        sameTerm(const IrApp(IrApp(f, nat), nat), const IrApp(f, nat)),
        isFalse,
      );
      expect(
        sameTerm(
          const IrApp(IrApp(f, nat), nat),
          const IrApp(IrApp(f, nat), nat),
        ),
        isTrue,
      );
    });
  });

  test('an extern without its unfolding has the same signature only', () {
    final transparent = IrExtern(
      const ConstRef('M', 'f'),
      params: const [],
      type: IrSort.type,
      leanName: 'f',
      value: const IrConst(ConstRef.std('Nat')),
    );
    expect(sameExternSignature(transparent, transparent.opaque), isTrue);
    expect(sameDecl(transparent, transparent.opaque), isFalse);
    expect(
      sameDecl(transparent, transparent.withValue(transparent.value)),
      isTrue,
    );
  });
}
