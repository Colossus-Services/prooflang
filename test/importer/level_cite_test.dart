// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// A theorem whose universe level no sort in its statement determines
/// (since 0.97.0): only a constant's level argument mentions it
/// (`Equiv.ulift_symm_down.{u, v}`'s `u`, in `ULift.{u}`), so the generated
/// Lean's cite first tries it stated, at `0`, leaving the others to Lean
/// (`_`), then the bare cite (`first | … | …`). The bare cite alone left
/// Lean a universe metavariable where the statement reduces the level
/// away; `0` alone failed where the statement keeps it
/// (`Equiv.ulift_apply`).
void main() {
  /// A Lean constant node, [name] at universe [levels].
  Map<String, Object?> leanConst(
    String name, [
    List<Object> levels = const [],
  ]) => {'k': 'const', 'n': name, 'ls': levels};

  /// [fn] applied to [args], one `app` node per argument.
  Map<String, Object?> app(Object fn, List<Object> args) {
    var e = fn;
    for (final a in args) {
      e = {'k': 'app', 'f': e, 'a': a};
    }
    return e as Map<String, Object?>;
  }

  /// `(name : domain) → body`, explicit.
  Map<String, Object?> pi(String name, Object domain, Object body) => {
    'k': 'pi',
    'n': name,
    'bi': 'default',
    't': domain,
    'b': body,
  };

  const r = {'k': 'param', 'n': 'r'};
  const s = {'k': 'param', 'n': 's'};
  // `T.{r} : Type r` and `K.{r} : T.{r}`, as `PUnit` and `PUnit.unit`.
  final typeConstant = {
    'name': 'T',
    'kind': 'definition',
    'module': 'Foo',
    'levelParams': const ['r'],
    'type': const {
      'k': 'sort',
      'l': {'k': 'succ', 'l': r},
    },
  };
  final k = {
    'name': 'K',
    'kind': 'definition',
    'module': 'Foo',
    'levelParams': const ['r'],
    'type': leanConst('T', [r]),
  };

  /// The proof text of the one theorem `Foo.t` of type [type], at the
  /// level parameters [levels], imported with `T` and `K` as the only
  /// constants the export describes besides the prelude's.
  String citeOf(Object type, List<String> levels) {
    final m = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': [
          {
            'name': 'Foo.t',
            'kind': 'theorem',
            'module': 'Foo',
            'levelParams': levels,
            'type': type,
          },
        ],
        'constants': [typeConstant, k],
      }),
      module: 'Imported',
    ).convert();
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    return (m.theorems.single.proof as IrTacticProof).text;
  }

  test('a level only a constant mentions is stated in the cite', () {
    // `Foo.t.{s, r} : ∀ (α : Sort s), K.{r} = K.{r}`: `s` is the sort's;
    // `r` is only `K`'s.
    final cite = citeOf(
      pi(
        'α',
        const {'k': 'sort', 'l': s},
        app(
          leanConst('Eq', const [
            {'k': 'succ', 'l': r},
          ]),
          [
            leanConst('T', [r]),
            leanConst('K', [r]),
            leanConst('K', [r]),
          ],
        ),
      ),
      const ['s', 'r'],
    );
    // Since 0.142.0 `K` states its level, so the statement names both: tried
    // at those first. Then `0`, and bare: where the generated statement
    // keeps the level, `0` fails and the bare cite unifies it.
    expect(
      cite,
      'first | exact @_root_.Foo.t.{s, r} α '
      '| exact @_root_.Foo.t.{_, 0} α | exact @_root_.Foo.t α',
    );
  });

  test('a theorem whose sorts determine its levels cites bare', () {
    // `Foo.t.{s} : ∀ (α : Sort s) (a : α), a = a`.
    final cite = citeOf(
      pi(
        'α',
        const {'k': 'sort', 'l': s},
        pi(
          'a',
          const {'k': 'bvar', 'i': 0},
          app(leanConst('Eq', [s]), [
            const {'k': 'bvar', 'i': 1},
            const {'k': 'bvar', 'i': 0},
            const {'k': 'bvar', 'i': 0},
          ]),
        ),
      ),
      const ['s'],
    );
    expect(cite, 'exact @_root_.Foo.t α a');
  });

  test('a level an implicit parameter fixes is the named argument\'s', () {
    // `Foo.t.{r} : ∀ {a : T.{r}}, a = a`: the cite passes `a` by name, so
    // `r` is `a`'s; `.{0}` would contradict it. Since 0.142.0 `T` states its
    // level, so the cite first names that one.
    final m = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': [
          {
            'name': 'Foo.t',
            'kind': 'theorem',
            'module': 'Foo',
            'levelParams': const ['r'],
            'type': {
              'k': 'pi',
              'n': 'a',
              'bi': 'implicit',
              't': leanConst('T', [r]),
              'b': app(
                leanConst('Eq', const [
                  {'k': 'succ', 'l': r},
                ]),
                [
                  leanConst('T', [r]),
                  const {'k': 'bvar', 'i': 0},
                  const {'k': 'bvar', 'i': 0},
                ],
              ),
            },
          },
        ],
        'constants': [typeConstant],
      }),
      module: 'Imported',
    ).convert();
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    expect(
      (m.theorems.single.proof as IrTacticProof).text,
      'first | exact @_root_.Foo.t.{r} a | exact @_root_.Foo.t a',
    );
  });
}
