// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_type_checker.dart';
import 'native_elaborator.dart';
import 'native_prover.dart';

/// Runs a `by:` block's Lean tactic text natively, for a small subset of
/// Lean's tactics, building a kernel proof term (`build --native`).
///
/// Nothing here is trusted: the proof goes to the kernel like any native
/// proof, checked against the statement. A tactic outside the subset, or
/// one that fails, is not an error either: the goal it was meant for is
/// handed to the [NativeProver] (so `simp`, `omega`, `ring`, `norm_num`,
/// … close what the native closers close), and when that fails too the
/// obligation is left to Lean, as before.
///
/// The subset:
/// - `intro x y …` (through `¬` and definitions that unfold to `∀`/`→`);
/// - `exact t`, `apply t`: terms are applications of hypotheses and
///   library constants, `_`, numerals, `⟨a, b⟩`, `h.symm` (dot notation),
///   `h.1`, and nested `by tac`. Implicit arguments and universe levels
///   are metavariables, solved by first-order unification (with
///   higher-order patterns `?p x`); instance arguments must be solved by
///   unification too (no instance search);
/// - `rfl`, `unfold f …`, `by_contra h`, `constructor`, `exfalso`,
///   `assumption`;
/// - `induction n with | zero => … | succ k ih => …` on a natural number.
///
/// Names resolve to the goal's hypotheses, then to constants in the
/// theorem's namespaces (innermost first), then at the root, then to the
/// ℝ facts of `NativeReal.lean` (`mul_self_nonneg` at ℝ).
final class NativeTactics {
  final KernelEnv env;

  /// Closes the goals a tactic does not: the "finishing" tactics, and the
  /// fallback for anything outside the subset.
  final NativeProver prover;

  /// Whether a goal the tactics leave (or fail on) goes to [prover]. Off
  /// in tests of the tactics themselves, so a closer cannot stand in for
  /// a tactic.
  final bool fallback;

  NativeTactics(this.env, this.prover, {this.fallback = true});

  /// Why the last [prove] failed: the first tactic that did not run (or
  /// the parse error), for the build's message. Null after a success.
  String? lastFailure;

  /// A proof of [statement] by [text], the tactic block of the theorem
  /// [leanName] whose first [contextCount] Πs are its parameters (already
  /// introduced, as in the generated Lean theorem); null when it is not
  /// found natively.
  Expr? prove(Expr statement, int contextCount, String text, String leanName) {
    lastFailure = null;
    final List<_Tactic> tactics;
    try {
      tactics = _TacticParser(text).parse();
    } on _Unsupported catch (e) {
      lastFailure = e.reason;
      return null;
    }
    final run = _Run(
      this,
      TypeChecker(env, fuel: 20000000),
      _namespaces(leanName),
    );
    try {
      final proof = run.top(statement, contextCount, tactics);
      if (proof != null) lastFailure = null;
      return proof;
    } on _Unsupported catch (e) {
      lastFailure ??= e.reason;
      return null;
    } on KernelError catch (e) {
      lastFailure ??= '$e';
      return null;
    } on StackOverflowError {
      lastFailure ??= 'too deep';
      return null;
    }
  }

  /// The namespaces of [leanName], innermost first (`A.B.t` → `A.B`, `A`):
  /// where names in its tactic text are looked up.
  static List<String> _namespaces(String leanName) {
    final parts = leanName.split('.');
    return [
      for (var i = parts.length - 1; i > 0; i--) parts.sublist(0, i).join('.'),
    ];
  }
}

/// Something the tactic engine does not do (or did not manage): the goal
/// goes to the prover, or the obligation to Lean.
final class _Unsupported implements Exception {
  final String reason;

  const _Unsupported(this.reason);

  @override
  String toString() => reason;
}

// =====================================================================
// Syntax

sealed class _Tactic {
  const _Tactic();
}

final class _Intro extends _Tactic {
  /// Empty: one binder (every binder with [all]), inaccessible.
  final List<String> names;

  /// Bare `intros`: as many binders as the goal has.
  final bool all;

  const _Intro(this.names, {this.all = false});
}

final class _Exact extends _Tactic {
  final _Term term;

  const _Exact(this.term);
}

final class _Apply extends _Tactic {
  final _Term term;

  const _Apply(this.term);
}

final class _Rfl extends _Tactic {
  const _Rfl();
}

final class _Unfold extends _Tactic {
  final List<String> names;

  const _Unfold(this.names);
}

final class _ByContra extends _Tactic {
  final String name;

  const _ByContra(this.name);
}

final class _Constructor extends _Tactic {
  const _Constructor();
}

final class _Exfalso extends _Tactic {
  const _Exfalso();
}

final class _Assumption extends _Tactic {
  const _Assumption();
}

/// `induction x with | c names => tactics …`.
final class _Induction extends _Tactic {
  final String variable;

  /// Constructor name → its binder names and tactics.
  final Map<String, (List<String>, List<_Tactic>)> cases;

  const _Induction(this.variable, this.cases);
}

/// `rintro p…` (intro, then destructure each binder by its pattern),
/// `obtain p := t` and `rcases t with p` (destructure [term]).
final class _RCases extends _Tactic {
  /// `rintro`'s patterns, one per binder; or the one pattern of [term].
  final List<_Pattern> patterns;

  /// The term destructured (`obtain`, `rcases`); null for `rintro`.
  final _Term? term;

  const _RCases(this.patterns, {this.term});
}

/// An `rcases` pattern: a name, `_`, `rfl`, or `⟨p, …⟩`.
sealed class _Pattern {
  const _Pattern();
}

final class _PName extends _Pattern {
  final String name;

  const _PName(this.name);
}

final class _PHole extends _Pattern {
  const _PHole();
}

/// `rfl`: the hypothesis is an equation whose one side is a variable,
/// substituted everywhere.
final class _PRfl extends _Pattern {
  const _PRfl();
}

/// `⟨p₁, …, pₙ⟩`: a one-constructor type's fields (`⟨a, b, c⟩` is `⟨a,
/// ⟨b, c⟩⟩`, as Lean nests them).
final class _PTuple extends _Pattern {
  final List<_Pattern> items;

  const _PTuple(this.items);
}

/// Parses `rcases` patterns (see [_Pattern]); `|` alternatives are not in
/// the subset.
final class _PatternParser {
  final String s;
  var _i = 0;

  _PatternParser(this.s);

  /// [s] as exactly one pattern (`obtain`'s, `rcases`'s): anything left
  /// after it (`| alternatives`, a `: T` ascription) is outside the subset,
  /// so the tactic goes to the prover rather than losing it.
  _Pattern single() {
    final p = _pattern();
    _skip();
    if (_i < s.length) throw const _Unsupported('a pattern outside the subset');
    return p;
  }

  /// The whitespace-separated patterns of [s] (`rintro`'s).
  List<_Pattern> all() {
    final out = <_Pattern>[];
    _skip();
    while (_i < s.length) {
      out.add(_pattern());
      _skip();
    }
    return out;
  }

  void _skip() {
    while (_i < s.length && s[_i].trim().isEmpty) {
      _i++;
    }
  }

  /// One pattern: `⟨p, …⟩` a tuple (flattened to the right, see
  /// [_PTuple]), `(p)` grouping, `_` and `rfl` the keywords, anything else
  /// a name. For [single] and [all].
  _Pattern _pattern() {
    _skip();
    if (_i >= s.length) throw const _Unsupported('a missing pattern');
    final c = s[_i];
    if (c == '⟨' || c == '(') {
      final close = c == '⟨' ? '⟩' : ')';
      _i++;
      final items = <_Pattern>[_pattern()];
      _skip();
      while (_i < s.length && s[_i] == ',') {
        _i++;
        items.add(_pattern());
        _skip();
      }
      if (_i >= s.length || s[_i] != close) {
        throw const _Unsupported('a pattern outside the subset');
      }
      _i++;
      return items.length == 1 && close == ')' ? items.single : _PTuple(items);
    }
    final m = RegExp(r"[\w'.!?₀-₉Ͱ-Ͽ]+").matchAsPrefix(s, _i);
    if (m == null) throw _Unsupported('unexpected `$c` in a pattern');
    _i = m.end;
    return switch (m[0]!) {
      '_' => const _PHole(),
      'rfl' => const _PRfl(),
      final n => _PName(n),
    };
  }
}

/// Any other tactic (`simp …`, `omega`, `ring`, …): the goal goes to the
/// native prover. [text] is kept for messages.
final class _Finish extends _Tactic {
  final String text;

  const _Finish(this.text);
}

sealed class _Term {
  const _Term();
}

final class _Name extends _Term {
  final String name;

  const _Name(this.name);
}

final class _Num extends _Term {
  final BigInt value;

  const _Num(this.value);
}

final class _Hole extends _Term {
  const _Hole();
}

final class _AppTerm extends _Term {
  final _Term fn;
  final List<_Term> args;

  const _AppTerm(this.fn, this.args);
}

final class _Anonymous extends _Term {
  final List<_Term> items;

  const _Anonymous(this.items);
}

/// `a + b`, `a - b`, `a * b` (on ℕ, ℤ or ℝ, by the left operand's type).
final class _BinTerm extends _Term {
  final String op;
  final _Term left, right;

  const _BinTerm(this.op, this.left, this.right);
}

final class _ByTerm extends _Term {
  final String text;

  const _ByTerm(this.text);
}

/// Parses a tactic block: tactics separated by newlines (at the block's
/// indentation) or `;`, and `induction … with` followed by its `| case
/// => …` lines.
final class _TacticParser {
  final String text;

  _TacticParser(this.text);

  List<_Tactic> parse() {
    final lines = [
      for (final l in text.split('\n'))
        if (_withoutComment(l).trim().isNotEmpty) _withoutComment(l),
    ];
    return _block(lines);
  }

  /// [line] without its `-- comment` (the tactic subset has no strings,
  /// so any `--` starts one).
  static String _withoutComment(String line) {
    final at = line.indexOf('--');
    return at < 0 ? line : line.substring(0, at).trimRight();
  }

  static int _indent(String l) => l.length - l.trimLeft().length;

  List<_Tactic> _block(List<String> lines) {
    final out = <_Tactic>[];
    var i = 0;
    while (i < lines.length) {
      final line = lines[i].trim();
      final indent = _indent(lines[i]);
      i++;
      if (line.startsWith('induction ') && line.endsWith(' with')) {
        final variable = line
            .substring('induction '.length, line.length - ' with'.length)
            .trim();
        final cases = <String, (List<String>, List<_Tactic>)>{};
        // `| case names => tactics`, its body continuing on the lines
        // indented deeper than the `|`.
        while (i < lines.length && lines[i].trim().startsWith('|')) {
          final caseIndent = _indent(lines[i]);
          final head = lines[i].trim().substring(1);
          i++;
          final arrow = head.indexOf('=>');
          if (arrow < 0) throw const _Unsupported('a case without =>');
          final binders = head.substring(0, arrow).trim().split(RegExp(r'\s+'));
          final body = <String>[
            if (head.substring(arrow + 2).trim().isNotEmpty)
              ' ' * (caseIndent + 2) + head.substring(arrow + 2).trim(),
          ];
          while (i < lines.length && _indent(lines[i]) > caseIndent) {
            body.add(lines[i]);
            i++;
          }
          cases[binders.first] = (binders.sublist(1), _block(body));
        }
        if (cases.isEmpty) throw const _Unsupported('induction without cases');
        out.add(_Induction(variable, cases));
        continue;
      }
      // A tactic continued on deeper-indented lines (`exact foo\n  bar`).
      var full = line;
      while (i < lines.length && _indent(lines[i]) > indent) {
        full = '$full ${lines[i].trim()}';
        i++;
      }
      // `t <;> u` (u on every goal t makes) is not a sequence: one tactic,
      // which the prover stands in for.
      if (full.contains('<;>')) {
        out.add(_Finish(full));
        continue;
      }
      for (final part in _splitTopLevel(full, ';')) {
        out.add(_tactic(part.trim()));
      }
    }
    return out;
  }

  /// [s] split at [sep] outside brackets.
  static List<String> _splitTopLevel(String s, String sep) {
    final out = <String>[];
    var depth = 0, start = 0;
    for (var i = 0; i < s.length; i++) {
      final c = s[i];
      if ('([{⟨'.contains(c)) depth++;
      if (')]}⟩'.contains(c)) depth--;
      if (c == sep && depth == 0) {
        out.add(s.substring(start, i));
        start = i + 1;
      }
    }
    out.add(s.substring(start));
    return [
      for (final p in out)
        if (p.trim().isNotEmpty) p,
    ];
  }

  _Tactic _tactic(String t) {
    final (word, rest) = switch (t.indexOf(RegExp(r'\s'))) {
      -1 => (t, ''),
      final k => (t.substring(0, k), t.substring(k + 1).trim()),
    };
    List<String> names() =>
        rest.isEmpty ? const [] : rest.split(RegExp(r'\s+'));
    switch (word) {
      case 'intro':
        return _Intro(names());
      case 'rintro':
        // At least one pattern: a bare `rintro` is not Lean syntax.
        final patterns = _patternsOrNull(() => _PatternParser(rest).all());
        if (patterns != null && patterns.isNotEmpty) return _RCases(patterns);
      case 'obtain' when rest.contains(':='):
        final at = rest.indexOf(':=');
        final pattern = _patternsOrNull(
          () => [_PatternParser(rest.substring(0, at).trim()).single()],
        );
        final term = _termOrNull(rest.substring(at + 2).trim());
        if (pattern != null && term != null) {
          return _RCases(pattern, term: term);
        }
      case 'rcases' when rest.contains(' with '):
        final at = rest.indexOf(' with ');
        final pattern = _patternsOrNull(
          () => [_PatternParser(rest.substring(at + 6).trim()).single()],
        );
        final term = _termOrNull(rest.substring(0, at).trim());
        if (pattern != null && term != null) {
          return _RCases(pattern, term: term);
        }
      case 'intros':
        return _Intro(names(), all: rest.isEmpty);
      // A term outside the subset (`fun x => …`, `h ▸ rfl`) does not fail
      // the block: the tactic goes to the prover, as any unknown one.
      case 'exact':
        final term = _termOrNull(rest);
        if (term != null) return _Exact(term);
      case 'apply':
        final term = _termOrNull(rest);
        if (term != null) return _Apply(term);
      case 'rfl':
        if (rest.isEmpty) return const _Rfl();
      case 'unfold':
        if (!rest.contains(' at ')) return _Unfold(names());
      case 'by_contra':
        // Unnamed: an inaccessible hypothesis, as Lean makes it.
        return _ByContra(rest);
      // Argument-less: with anything after them, they are not themselves.
      case 'constructor' when rest.isEmpty:
        return const _Constructor();
      case 'exfalso' when rest.isEmpty:
        return const _Exfalso();
      case 'assumption' when rest.isEmpty:
        return const _Assumption();
    }
    return _Finish(t);
  }

  /// [parse]'s patterns, or null when they are outside the subset (the
  /// tactic then goes to the prover). For `rintro`, `obtain`, `rcases`.
  static List<_Pattern>? _patternsOrNull(List<_Pattern> Function() parse) {
    try {
      return parse();
    } on _Unsupported {
      return null;
    }
  }

  /// [text] parsed as a term of the subset, or null when it is not one.
  /// For `exact` and `apply`, which fall back to the prover then.
  static _Term? _termOrNull(String text) {
    try {
      return _TermParser(text).parse();
    } on _Unsupported {
      return null;
    }
  }
}

/// Parses a Lean term of the subset (see [NativeTactics]).
final class _TermParser {
  final String s;
  var _i = 0;

  _TermParser(this.s);

  _Term parse() {
    final t = _sum();
    _skip();
    if (_i < s.length) throw _Unsupported('unparsed term text at $_i');
    return t;
  }

  void _skip() {
    while (_i < s.length && s[_i].trim().isEmpty) {
      _i++;
    }
  }

  bool _atStop() {
    _skip();
    return _i >= s.length || ',)⟩+-*'.contains(s[_i]);
  }

  /// `a + b - c`: left-associative, looser than `*`.
  _Term _sum() {
    var t = _product();
    _skip();
    while (_i < s.length && (s[_i] == '+' || s[_i] == '-')) {
      final op = s[_i++];
      t = _BinTerm(op, t, _product());
      _skip();
    }
    return t;
  }

  /// `a * b`: left-associative, looser than application.
  _Term _product() {
    var t = _application();
    _skip();
    while (_i < s.length && s[_i] == '*') {
      _i++;
      t = _BinTerm('*', t, _application());
      _skip();
    }
    return t;
  }

  _Term _application() {
    final head = _atom();
    final args = <_Term>[];
    while (!_atStop()) {
      args.add(_atom());
    }
    return args.isEmpty ? head : _AppTerm(head, args);
  }

  static final _ident = RegExp(r"[A-Za-z_À-ɏͰ-Ͽ][\w'.!?₀-₉Ͱ-Ͽ]*");

  _Term _atom() {
    _skip();
    if (_i >= s.length) throw const _Unsupported('a missing term');
    final c = s[_i];
    if (c == '(') {
      _i++;
      final t = _sum();
      _expect(')');
      return t;
    }
    if (c == '⟨') {
      _i++;
      final items = <_Term>[_sum()];
      _skip();
      while (_i < s.length && s[_i] == ',') {
        _i++;
        items.add(_sum());
        _skip();
      }
      _expect('⟩');
      return _Anonymous(items);
    }
    final digits = RegExp(r'\d+').matchAsPrefix(s, _i);
    if (digits != null) {
      _i = digits.end;
      return _Num(BigInt.parse(digits[0]!));
    }
    final m = _ident.matchAsPrefix(s, _i);
    if (m == null) throw _Unsupported('unexpected `$c` in a term');
    var word = m[0]!;
    if (word.endsWith('.')) word = word.substring(0, word.length - 1);
    _i = m.start + word.length;
    if (word == '_') return const _Hole();
    if (word == 'by') {
      // The rest, up to the closing bracket or comma at this depth.
      final start = _i;
      var depth = 0;
      while (_i < s.length) {
        final d = s[_i];
        if ('([⟨'.contains(d)) depth++;
        if (')]⟩'.contains(d) || d == ',') {
          if (depth == 0) break;
          if (d != ',') depth--;
        }
        _i++;
      }
      return _ByTerm(s.substring(start, _i).trim());
    }
    if (const {
      'fun',
      'λ',
      'show',
      'have',
      'let',
      'match',
      'if',
    }.contains(word)) {
      throw _Unsupported('`$word` terms');
    }
    return _Name(word);
  }

  void _expect(String c) {
    _skip();
    if (_i >= s.length || s[_i] != c) throw _Unsupported('expected `$c`');
    _i++;
  }
}

// =====================================================================
// Execution

/// A goal: its hypotheses (in order) and its type. A goal `apply` or
/// `constructor` made for one of their arguments has that argument's
/// metavariable as [meta]: when another goal's tactics assign it (a
/// witness fixed by `rfl`), the goal is already solved.
final class _Goal {
  final List<FVar> context;
  final Expr type;
  final FVar? meta;

  const _Goal(this.context, this.type, {this.meta});
}

/// One run of a tactic block: the type checker, the metavariables of the
/// terms being elaborated, and the namespaces names resolve in.
final class _Run {
  final NativeTactics tactics;
  final TypeChecker tc;
  final List<String> namespaces;

  _Run(this.tactics, this.tc, this.namespaces);

  KernelEnv get env => tactics.env;

  /// The metavariables (as locals of [tc]) of the current elaboration, and
  /// what each is assigned. A metavariable stands for an implicit argument
  /// or a `_` until unification fixes it.
  final Map<int, Expr?> _metasResolved = {};

  /// The universe metavariables (`?u.N` parameters) and their values.
  final Map<KName, Level?> _levelMetasResolved = {};

  var _metaCount = 0;

  Expr? top(Expr statement, int contextCount, List<_Tactic> ts) {
    // The parameters' names, read off the statement as built: terms equal
    // up to binder names are shared once instantiated (`Π hp : p, q` and
    // `hpq`'s `p → q` are one node then), so a name read later may be
    // another binder's.
    final names = <KName>[];
    for (Expr s = statement; s is Pi && names.length < contextCount;) {
      names.add(s.name);
      s = s.body;
    }
    if (names.length != contextCount) return null;
    final context = <FVar>[];
    var type = statement;
    for (var i = 0; i < contextCount; i++) {
      final pi = _asPi(type);
      if (pi == null) return null;
      final x = tc.mkLocal(names[i], pi.type);
      context.add(x);
      type = instantiate1(pi.body, x);
    }
    final proofs = _runAll([_Goal(context, type)], ts);
    if (proofs == null) return null;
    return tc.lamOver(context, proofs.single);
  }

  /// Proofs of [goals], in order, by the tactics [ts] (each acting on the
  /// first goal left, as Lean's tactic blocks do), or null.
  List<Expr>? _runAll(List<_Goal> goals, List<_Tactic> ts) {
    if (goals.isEmpty) return ts.isEmpty ? const [] : null;
    final first = goals.first;
    // Solved by another goal's tactics (its metavariable assigned): its
    // proof is the assignment, and no tactic is spent on it.
    if (first.meta != null && _metasResolved[first.meta!.id] != null) {
      final rest = _runAll(goals.sublist(1), ts);
      return rest == null ? null : [_subst(first.meta!), ...rest];
    }
    // The goal as it stands now: tactics on its siblings may have
    // assigned metavariables in it (`?y` of `apply lt_trans`).
    final g = _Goal(first.context, _subst(first.type), meta: first.meta);
    goals = [g, ...goals.skip(1)];
    if (ts.isEmpty) return null;
    final (List<_Goal>, Expr Function(List<Expr>))? step;
    try {
      step = _step(ts.first, g);
    } on _Unsupported catch (e) {
      tactics.lastFailure ??= e.reason;
      return _fallback(goals);
    } on KernelError catch (e) {
      tactics.lastFailure ??= '$e';
      return _fallback(goals);
    }
    final (subgoals, build) = step;
    final rest = _runAll([...subgoals, ...goals.skip(1)], ts.sublist(1));
    if (rest == null) {
      // The tactics after this one did not close the goals: the prover
      // may still close the goal itself.
      return _fallback(goals);
    }
    return [
      build(rest.sublist(0, subgoals.length)),
      ...rest.sublist(subgoals.length),
    ];
  }

  /// The native prover on [goals]' only goal (the tactics left for it are
  /// dropped), or null. A tactic block's last resort.
  List<Expr>? _fallback(List<_Goal> goals) {
    if (!tactics.fallback || goals.length != 1) return null;
    final p = _finish(goals.single);
    return p == null ? null : [p];
  }

  /// A proof of [g] by the native prover (its hypotheses as the
  /// statement's context), or null.
  Expr? _finish(_Goal g) {
    final statement = tc.piOver(g.context, _betaHead(g.type));
    final proof = tactics.prover.prove(statement, induction: true);
    return proof == null ? null : mkApp(proof, g.context);
  }

  /// [t] on [g]: its subgoals, and how their proofs make [g]'s.
  (List<_Goal>, Expr Function(List<Expr>)) _step(_Tactic t, _Goal g) {
    switch (t) {
      case _Intro(:final names, :final all):
        var type = g.type;
        final context = [...g.context];
        final fresh = <FVar>[];
        // Bare `intros`: until the goal is no Π.
        final wanted = all
            ? null
            : names.isEmpty
            ? const ['']
            : names;
        for (var i = 0; wanted == null || i < wanted.length; i++) {
          final pi = _asPi(type);
          if (pi == null) {
            if (wanted == null) break;
            throw const _Unsupported('nothing to intro');
          }
          final n = wanted == null ? '' : wanted[i];
          final name = n.isEmpty || n == '_'
              ? _inaccessible(pi.name)
              : KName.parse(n);
          final x = tc.mkLocal(name, pi.type);
          fresh.add(x);
          context.add(x);
          type = instantiate1(pi.body, x);
        }
        return ([_Goal(context, type)], (ps) => tc.lamOver(fresh, ps.single));
      case _Exact(:final term):
        final p = _elaborateClosed(term, g, g.type);
        return (const [], (_) => p);
      case _Apply(:final term):
        return _apply(term, g);
      case _Rfl():
        final p = _rfl(g);
        // Substituted when built: rfl may have fixed metavariables in it.
        return (const [], (_) => _subst(p));
      case _Unfold(:final names):
        var type = g.type;
        for (final n in names) {
          final name = _constant(n);
          if (name == null) throw _Unsupported('unknown constant $n');
          type = _unfold(type, name);
        }
        return ([_Goal(g.context, type)], (ps) => ps.single);
      case _ByContra(:final name):
        final hName = name.isEmpty
            ? _inaccessible(KName.parse('h'))
            : KName.parse(name);
        // On `¬q`, Batteries' `by_contra h` introduces `h : q` (the goal is
        // `q → False`): intro.
        final (nh, nxs) = appSpine(tc.whnfCore(g.type));
        if (nh is Const && '${nh.name}' == 'Not' && nxs.length == 1) {
          final h = tc.mkLocal(hName, nxs.single);
          return (
            [
              _Goal([...g.context, h], _c('False')),
            ],
            (ps) => tc.lamOver([h], ps.single),
          );
        }
        // Else `Classical.byContradiction : (¬p → False) → p`.
        final not = App(_c('Not'), g.type);
        final h = tc.mkLocal(hName, not);
        return (
          [
            _Goal([...g.context, h], _c('False')),
          ],
          (ps) => mkApp(_c('Classical.byContradiction'), [
            g.type,
            tc.lamOver([h], ps.single),
          ]),
        );
      case _Exfalso():
        return (
          [_Goal(g.context, _c('False'))],
          (ps) => mkApp(_c('False.elim', [Level.zero]), [g.type, ps.single]),
        );
      case _Constructor():
        return _constructor(g);
      case _Assumption():
        for (final h in g.context.reversed) {
          if (_defEq(_subst(tc.localOf(h).type), g.type)) {
            return (const [], (_) => h);
          }
        }
        throw const _Unsupported('no hypothesis matches');
      case _Induction():
        return _induction(t, g);
      case _RCases(:final patterns, :final term):
        if (term != null) {
          final h = _elaborateClosed(term, g, null);
          final (goal, build) = _destruct(g, h, patterns.single);
          return ([goal], (ps) => build(ps.single));
        }
        return _rintro(g, patterns);
      case _Finish():
        // The prover is the finishing tactics' engine: off with the
        // fallback.
        if (!tactics.fallback) throw _Unsupported('`${t.text}`');
        final p = _finish(g);
        if (p == null) throw _Unsupported('`${t.text}` not closed natively');
        return (const [], (_) => p);
    }
  }

  // -------------------------------------------------------------------
  // Tactics

  /// `apply t`: [t]'s conclusion unified with the goal after as few
  /// explicit premises as needed; the premises left unassigned become the
  /// new goals.
  (List<_Goal>, Expr Function(List<Expr>)) _apply(_Term term, _Goal g) {
    final saved = _saveMetas();
    var f = _elaborate(term, g, null);
    var type = tc.infer(_subst(f));
    final premises = <FVar>[];
    for (var k = 0; k < 16; k++) {
      final snapshot = _saveMetas();
      if (_unify(type, g.type)) {
        final p = _subst(f);
        final open = [
          for (final m in premises)
            if (_metasResolved[m.id] == null) m,
        ];
        if (_hasLevelMeta(p)) break;
        final ordered = _premiseOrder(open);
        return (
          [for (final m in ordered) _premiseGoal(g, m)],
          (ps) {
            for (var i = 0; i < ordered.length; i++) {
              _metasResolved[ordered[i].id] = ps[i];
            }
            return _subst(p);
          },
        );
      }
      _restoreMetas(snapshot);
      final pi = _asPi(type);
      if (pi == null) break;
      final m = _newMeta(pi.type);
      premises.add(m);
      f = App(f, m);
      type = instantiate1(pi.body, m);
    }
    _restoreMetas(saved);
    throw const _Unsupported('apply: the conclusion does not match');
  }

  /// `rfl` for `=`, `↔` and `≤` on ℕ: its sides unified (which may solve
  /// a metavariable, `?w = 2` fixing a witness), else definitionally
  /// equal.
  Expr _rfl(_Goal g) {
    final (h, xs) = appSpine(_betaHead(tc.whnfCore(g.type)));
    if (h is Const) {
      switch ('${h.name}') {
        case 'Eq' when xs.length == 3:
          if (!_unify(xs[1], xs[2])) throw const _Unsupported('not rfl');
          return mkApp(Const(KName.parse('Eq.refl'), h.levels), [xs[0], xs[1]]);
        case 'Iff' when xs.length == 2:
          if (!_unify(xs[0], xs[1])) throw const _Unsupported('not rfl');
          return App(_c('Iff.refl'), xs[0]);
        case 'LE.le' when xs.length == 4 && _isNat(_subst(xs[0])):
          if (!_unify(xs[2], xs[3])) throw const _Unsupported('not rfl');
          return App(_c('Nat.le_refl'), xs[2]);
      }
    }
    throw const _Unsupported('rfl on this goal');
  }

  /// `constructor` on a goal whose type has one constructor (`∧`, `↔`, a
  /// structure): its parameters from the goal, its fields the new goals.
  (List<_Goal>, Expr Function(List<Expr>)) _constructor(_Goal g) {
    final (h, xs) = appSpine(tc.whnf(g.type));
    final ind = h is Const ? env[h.name] : null;
    if (h is! Const || ind is! InductiveDecl || ind.ctors.length != 1) {
      throw const _Unsupported('constructor on this goal');
    }
    final ctor = env[ind.ctors.single] as ConstructorDecl;
    var type = instantiateLevels(ctor.type, ctor.levelParams, h.levels);
    var head = Const(ctor.name, h.levels) as Expr;
    for (var i = 0; i < ind.numParams; i++) {
      final pi = _asPi(type)!;
      head = App(head, xs[i]);
      type = instantiate1(pi.body, xs[i]);
    }
    final fields = <FVar>[];
    while (true) {
      final pi = _asPi(type);
      if (pi == null) break;
      final m = _newMeta(pi.type);
      fields.add(m);
      head = App(head, m);
      type = instantiate1(pi.body, m);
    }
    if (!_unify(type, g.type)) throw const _Unsupported('constructor');
    final ordered = _premiseOrder([
      for (final m in fields)
        if (_metasResolved[m.id] == null) m,
    ]);
    return (
      [for (final m in ordered) _premiseGoal(g, m)],
      (ps) {
        for (var i = 0; i < ordered.length; i++) {
          _metasResolved[ordered[i].id] = ps[i];
        }
        return _subst(head);
      },
    );
  }

  /// `rintro p₁ … pₙ`: one binder per pattern, introduced (under the
  /// pattern's name, or inaccessibly) and destructured by it.
  (List<_Goal>, Expr Function(List<Expr>)) _rintro(
    _Goal g,
    List<_Pattern> patterns,
  ) {
    var goal = g;
    final builders = <Expr Function(Expr)>[];
    for (final p in patterns) {
      final pi = _asPi(goal.type);
      if (pi == null) throw const _Unsupported('rintro: nothing to intro');
      final name = p is _PName ? KName.parse(p.name) : _inaccessible(pi.name);
      final x = tc.mkLocal(name, pi.type);
      goal = _Goal([...goal.context, x], instantiate1(pi.body, x));
      builders.add((q) => tc.lamOver([x], q));
      if (p is! _PName && p is! _PHole) {
        final (next, build) = _destruct(goal, x, p);
        goal = next;
        builders.add(build);
      }
    }
    return (
      [goal],
      (ps) {
        var q = ps.single;
        for (final b in builders.reversed) {
          q = b(q);
        }
        return q;
      },
    );
  }

  /// [g] with the hypothesis proof [h] destructured by [p]: the goal left
  /// (the same statement, other hypotheses), and how a proof of it makes
  /// one of [g]. The one-goal patterns of the subset:
  /// - a name: [h] as a hypothesis of that name;
  /// - `⟨a, h'⟩` on `∃`: by `Exists.elim`; on `∧`, by its projections;
  ///   the destructured hypothesis leaves the context, as Lean clears it;
  /// - `rfl` on `x = e` (or `e = x`) with `x` a variable: `x` replaced by
  ///   `e` in the goal (by `Eq.mpr` along `congrArg`), and both gone.
  (_Goal, Expr Function(Expr)) _destruct(_Goal g, Expr h, _Pattern p) {
    final hType = _subst(tc.infer(h));
    final without = [
      for (final x in g.context)
        if (x != h) x,
    ];
    switch (p) {
      case _PHole():
        return (g, (q) => q);
      case _PName(:final name):
        final x = tc.mkLocal(KName.parse(name), hType);
        return (
          _Goal([...without, x], g.type),
          (q) => App(tc.lamOver([x], q), h),
        );
      case _PRfl():
        return _substitute(g, h, hType);
      case _PTuple(:final items):
        final (head, args) = appSpine(tc.whnf(hType));
        if (head is! Const) throw const _Unsupported('⟨…⟩ on this type');
        final rest = items.length == 2 ? items[1] : _PTuple(items.sublist(1));
        switch ('${head.name}') {
          case 'Exists' when args.length == 2 && items.length >= 2:
            final first = items.first;
            if (first is! _PName && first is! _PHole) {
              throw const _Unsupported('a pattern on an ∃ witness');
            }
            final a = tc.mkLocal(
              first is _PName
                  ? KName.parse(first.name)
                  : _inaccessible(KName.parse('w')),
              args[0],
            );
            final ha = tc.mkLocal(
              _inaccessible(KName.parse('h')),
              _betaHead(App(args[1], a)),
            );
            final (inner, build) = _destruct(
              _Goal([...without, a, ha], g.type),
              ha,
              rest,
            );
            return (
              inner,
              (q) => mkApp(Const(KName.parse('Exists.elim'), head.levels), [
                args[0],
                args[1],
                g.type,
                h,
                tc.lamOver([a, ha], build(q)),
              ]),
            );
          case 'And' when args.length == 2 && items.length >= 2:
            final l = tc.mkLocal(_inaccessible(KName.parse('left')), args[0]);
            final r = tc.mkLocal(_inaccessible(KName.parse('right')), args[1]);
            final (g1, b1) = _destruct(
              _Goal([...without, l, r], g.type),
              l,
              items.first,
            );
            final (g2, b2) = _destruct(g1, r, rest);
            return (
              g2,
              (q) => mkApp(tc.lamOver([l, r], b1(b2(q))), [
                mkApp(_c('And.left'), [args[0], args[1], h]),
                mkApp(_c('And.right'), [args[0], args[1], h]),
              ]),
            );
        }
        throw const _Unsupported('⟨…⟩ on this type');
    }
  }

  /// `rfl` on the equation [h] : [hType] (`x = e` or `e = x`, `x` a
  /// variable of [g] that no other hypothesis mentions): the goal with `x`
  /// replaced by `e`, without `x` and [h]; its proof turned back into one
  /// of the goal at `x` by `Eq.mpr (congrArg (λ y, G y) (h : x = e))`.
  (_Goal, Expr Function(Expr)) _substitute(_Goal g, Expr h, Expr hType) {
    final (eq, xs) = appSpine(tc.whnfCore(hType));
    if (eq is! Const || '${eq.name}' != 'Eq' || xs.length != 3) {
      throw const _Unsupported('rfl on a non-equation');
    }
    final alpha = xs[0];
    final FVar x;
    final Expr e, xEqE;
    // The right side first, as Lean's `subst` goes: on `x = y` it is `y`
    // that goes, and `x` stays.
    if (xs[2] is FVar &&
        g.context.contains(xs[2]) &&
        !_mentionsFVar(xs[1], xs[2] as FVar)) {
      x = xs[2] as FVar;
      e = xs[1];
      xEqE = mkApp(Const(KName.parse('Eq.symm'), eq.levels), [
        alpha,
        xs[1],
        xs[2],
        h,
      ]);
    } else if (xs[1] is FVar &&
        g.context.contains(xs[1]) &&
        !_mentionsFVar(xs[2], xs[1] as FVar)) {
      x = xs[1] as FVar;
      e = xs[2];
      xEqE = h;
    } else {
      throw const _Unsupported('rfl: no side is a variable');
    }
    final context = [
      for (final y in g.context)
        if (y != x && y != h) y,
    ];
    if (context.any((y) => _mentionsFVar(_subst(tc.localOf(y).type), x))) {
      throw const _Unsupported('rfl: other hypotheses mention the variable');
    }
    final body = abstractFVars(g.type, [x]);
    final motive = Lam(KName.parse('y'), alpha, body);
    final substituted = instantiate1(body, e);
    // `congrArg.{u, 1} {α : Sort u} {β := Prop} {x} {e} motive (x = e)`.
    final u = eq.levels.single;
    final congr = mkApp(
      Const(KName.parse('congrArg'), [u, Level.zero.succ()]),
      [alpha, Sort(Level.zero), x, e, motive, xEqE],
    );
    return (
      _Goal(context, substituted),
      (q) => mkApp(_c('Eq.mpr', [Level.zero]), [g.type, substituted, congr, q]),
    );
  }

  /// [name] made inaccessible (`h✝`), as Lean names a hypothesis the
  /// tactic text did not name: no name in the text can refer to it (`✝`
  /// is not an identifier character), so it shadows nothing. For `intro`,
  /// `intros` and `by_contra` without names.
  static KName _inaccessible(KName name) => KName.parse('$name✝');

  /// The open premises [open] in Lean's goal order (`nonDependentFirst`):
  /// a premise another one's type mentions (an `∃`'s witness, `apply
  /// lt_trans`'s middle term) goes after the ones that do not, so solving
  /// those may fix it. For [_apply] and [_constructor].
  List<FVar> _premiseOrder(List<FVar> open) {
    bool dependedOn(FVar m) =>
        open.any((o) => o != m && _mentionsFVar(_subst(tc.localOf(o).type), m));
    return [
      for (final m in open)
        if (!dependedOn(m)) m,
      for (final m in open)
        if (dependedOn(m)) m,
    ];
  }

  /// The goal of the open premise [m] in [g]'s context, carrying [m] (so a
  /// sibling goal's tactics may solve it). For [_apply] and [_constructor].
  _Goal _premiseGoal(_Goal g, FVar m) =>
      _Goal(g.context, _subst(tc.localOf(m).type), meta: m);

  /// `induction n with | zero => … | succ k ih => …`, for a natural
  /// number `n` no other hypothesis depends on: `Nat.rec` with the goal as
  /// its motive, each case's tactics run on its own goal.
  (List<_Goal>, Expr Function(List<Expr>)) _induction(_Induction t, _Goal g) {
    final x = _local(t.variable, g);
    if (x == null || !_isNat(tc.whnf(tc.localOf(x).type))) {
      throw const _Unsupported('induction on this variable');
    }
    final at = g.context.indexOf(x);
    for (final h in g.context.skip(at + 1)) {
      if (_mentionsFVar(tc.localOf(h).type, x)) {
        throw const _Unsupported('induction on a variable others mention');
      }
    }
    final zero = t.cases['zero'], succ = t.cases['succ'];
    if (zero == null || succ == null || t.cases.length != 2) {
      throw const _Unsupported('induction cases other than zero and succ');
    }
    final others = [
      for (final h in g.context)
        if (h != x) h,
    ];
    final body = abstractFVars(g.type, [x]);
    final motive = Lam(KName.parse('n'), _c('Nat'), body);
    // zero: the goal at 0.
    final zeroProof = _runAll([
      _Goal(others, instantiate1(body, _natNumeral(BigInt.zero))),
    ], zero.$2);
    if (zeroProof == null) throw const _Unsupported('the zero case');
    // succ k ih: the goal at k + 1, with ih at k.
    final names = succ.$1;
    final k = tc.mkLocal(
      KName.parse(names.isNotEmpty ? names[0] : 'n'),
      _c('Nat'),
    );
    final ih = tc.mkLocal(
      KName.parse(names.length > 1 ? names[1] : 'ih'),
      instantiate1(body, k),
    );
    final succProof = _runAll([
      _Goal([...others, k, ih], instantiate1(body, _natSucc(k))),
    ], succ.$2);
    if (succProof == null) throw const _Unsupported('the succ case');
    final proof = mkApp(_c('Nat.rec', [Level.zero]), [
      motive,
      zeroProof.single,
      tc.lamOver([k, ih], succProof.single),
      x,
    ]);
    return (const [], (_) => proof);
  }

  // -------------------------------------------------------------------
  // Elaboration

  /// [term] elaborated against [expected], with every metavariable solved.
  Expr _elaborateClosed(_Term term, _Goal g, Expr? expected) {
    final saved = _saveMetas();
    final e = _subst(_elaborate(term, g, expected));
    if (_hasMeta(e) || _hasLevelMeta(e)) {
      _restoreMetas(saved);
      throw const _Unsupported('a term with unsolved arguments');
    }
    return e;
  }

  Expr _elaborate(_Term term, _Goal g, Expr? expected) {
    switch (term) {
      case _Hole():
        return _newMeta(expected ?? _newMeta(Sort(_newLevelMeta())));
      case _Num(:final value):
        final e = expected == null ? null : tc.whnf(_subst(expected));
        if (e is Const && '${e.name}' == 'Int') return _intNumeral(value);
        if (e is Const && '${e.name}' == 'Real') {
          return NativeElaborator.realNumeral(value);
        }
        return _natNumeral(value);
      case _ByTerm(:final text):
        if (expected == null) throw const _Unsupported('`by` without a type');
        final goal = _subst(expected);
        if (_hasMeta(goal)) throw const _Unsupported('`by` at an open type');
        final proofs = _runAll([
          _Goal(g.context, _betaHead(goal)),
        ], _TacticParser(text).parse());
        if (proofs == null) throw const _Unsupported('a nested `by`');
        return proofs.single;
      case _Anonymous(:final items):
        if (expected == null) {
          throw const _Unsupported('⟨…⟩ without a type');
        }
        return _anonymous(items, g, expected);
      case _Name():
        return _application(term, const [], g, expected);
      case _AppTerm(:final fn, :final args):
        return _application(fn, args, g, expected);
      case _BinTerm(:final op, :final left, :final right):
        return _arithmetic(op, left, right, g, expected);
    }
  }

  /// `a op b` (`+`, `-`, `*`) at the type of `a` (or [expected], when `a`
  /// is a numeral), with the instances the native elaborator writes for
  /// ℕ, ℤ and ℝ: `@HAdd.hAdd T T T (@instHAdd T inst) a b`. Other types
  /// would need instance search: not in the subset.
  Expr _arithmetic(
    String op,
    _Term left,
    _Term right,
    _Goal g,
    Expr? expected,
  ) {
    final hint = expected == null ? null : tc.whnf(_subst(expected));
    final a = _elaborate(left, g, left is _Num ? hint : null);
    final type = tc.whnf(_subst(tc.infer(_subst(a))));
    if (type is! Const) throw const _Unsupported('arithmetic at this type');
    final carrier = '${type.name}';
    final b = _elaborate(right, g, type);
    // Both operands, and the result, at the one carrier: no coercions
    // (`n + z` with `n : ℕ`, `z : ℤ` is Lean's job, not the subset's).
    if (!_unify(tc.infer(_subst(b)), type)) {
      throw const _Unsupported('arithmetic on operands of different types');
    }
    if (expected != null && !_unify(type, expected)) {
      throw const _Unsupported('arithmetic at another type');
    }
    final (cls, inst) = switch ((op, carrier)) {
      ('+', 'Nat') => ('HAdd', 'instAddNat'),
      ('-', 'Nat') => ('HSub', 'instSubNat'),
      ('*', 'Nat') => ('HMul', 'instMulNat'),
      ('+', 'Int') => ('HAdd', 'Int.instAdd'),
      ('-', 'Int') => ('HSub', 'Int.instSub'),
      ('*', 'Int') => ('HMul', 'Int.instMul'),
      ('+', 'Real') => ('HAdd', 'Real.instAdd'),
      ('-', 'Real') => ('HSub', 'Real.instSub'),
      ('*', 'Real') => ('HMul', 'Real.instMul'),
      _ => throw _Unsupported('`$op` at $carrier'),
    };
    final method = '$cls.h${cls.substring(1)}';
    return mkApp(_c(method, [Level.zero, Level.zero, Level.zero]), [
      type,
      type,
      type,
      mkApp(_c('inst$cls', [Level.zero]), [type, _c(inst)]),
      a,
      b,
    ]);
  }

  /// `⟨a, b, …⟩` at [expected]: its one constructor, the parameters from
  /// [expected], the fields from the items (the last field taking the rest
  /// as a nested `⟨…⟩`, as Lean flattens them).
  Expr _anonymous(List<_Term> items, _Goal g, Expr expected) {
    final target = _betaHead(tc.whnf(_subst(expected)));
    final (h, xs) = appSpine(target);
    final ind = h is Const ? env[h.name] : null;
    if (h is! Const || ind is! InductiveDecl || ind.ctors.length != 1) {
      throw const _Unsupported('⟨…⟩ at this type');
    }
    final ctor = env[ind.ctors.single] as ConstructorDecl;
    var type = instantiateLevels(ctor.type, ctor.levelParams, h.levels);
    Expr e = Const(ctor.name, h.levels);
    for (var i = 0; i < ind.numParams; i++) {
      final pi = _asPi(type)!;
      e = App(e, xs[i]);
      type = instantiate1(pi.body, xs[i]);
    }
    var rest = items;
    for (var f = 0; f < ctor.numFields; f++) {
      final pi = _asPi(type)!;
      if (rest.isEmpty) throw const _Unsupported('⟨…⟩ with too few items');
      final last = f == ctor.numFields - 1;
      final item = last && rest.length > 1 ? _Anonymous(rest) : rest.first;
      rest = last ? const [] : rest.sublist(1);
      final fieldType = _betaHead(_subst(pi.type));
      final a = _elaborate(item, g, fieldType);
      if (!_unify(tc.infer(_subst(a)), fieldType)) {
        throw const _Unsupported('⟨…⟩: an item of another type');
      }
      e = App(e, a);
      type = instantiate1(pi.body, a);
    }
    if (rest.isNotEmpty) throw const _Unsupported('⟨…⟩ with too many items');
    return e;
  }

  /// `f a₁ … aₙ` at [expected]: implicit and instance binders become
  /// metavariables, each explicit one takes the next argument (elaborated
  /// at the binder's type, and unified with it), and the result type is
  /// unified with [expected].
  Expr _application(_Term fn, List<_Term> args, _Goal g, Expr? expected) {
    if (fn is! _Name) throw const _Unsupported('a non-name function');
    // Each thing the name may denote, in order, until one elaborates: a
    // Mathlib lemma with instance arguments (`mul_self_nonneg`, no
    // instance search here) gives way to its ℝ fact.
    final candidates = _resolve(fn.name, g);
    _Unsupported? last;
    for (final c in candidates) {
      final saved = _saveMetas();
      try {
        return _applyTo(c, args, g, expected);
      } on _Unsupported catch (e) {
        _restoreMetas(saved);
        last = e;
      }
    }
    throw last ?? _Unsupported('unknown name ${fn.name}');
  }

  /// [_application] with the head [resolved] (one of [_resolve]'s).
  Expr _applyTo(
    (Expr, Expr, Expr?) resolved,
    List<_Term> args,
    _Goal g,
    Expr? expected,
  ) {
    var (f, type, explicitFirst) = resolved;
    final queue = [...args];
    // Dot notation: the object goes in as the first explicit argument.
    var pending = explicitFirst;
    while (true) {
      // With arguments left, binders are found through definitions (a
      // hypothesis `hf : Injective f` applied to `x`). Without, only the
      // trailing implicit binders the type shows are filled, as Lean does:
      // `LE.le A C` on sets must not unfold to `Set.Subset`'s `∀ ⦃x⦄, …`,
      // and a strict implicit `⦃x⦄` waits for an explicit argument.
      final more = queue.isNotEmpty || pending != null;
      final Pi? pi;
      if (more) {
        pi = _asPi(type);
      } else {
        final t = _subst(type);
        pi =
            t is Pi &&
                (t.info == BinderInfo.implicit ||
                    t.info == BinderInfo.instImplicit)
            ? t
            : null;
      }
      if (pi == null) break;
      final explicit = pi.info == BinderInfo.defaultInfo;
      if (!explicit) {
        final m = _newMeta(pi.type);
        f = App(f, m);
        type = instantiate1(pi.body, m);
        continue;
      }
      final Expr a;
      if (pending != null) {
        a = pending;
        pending = null;
      } else if (queue.isNotEmpty) {
        a = _elaborate(queue.removeAt(0), g, _subst(pi.type));
      } else {
        break;
      }
      if (!_unify(tc.infer(_subst(a)), _subst(pi.type))) {
        throw const _Unsupported('an argument of another type');
      }
      f = App(f, a);
      type = instantiate1(pi.body, a);
    }
    if (queue.isNotEmpty || pending != null) {
      throw const _Unsupported('too many arguments');
    }
    if (expected != null && !_unify(type, expected)) {
      throw const _Unsupported('a term of another type');
    }
    return f;
  }

  /// The terms [name] may stand for in [g], in order, each with its type
  /// and the object of dot notation (`h.symm` is `Eq.symm` with `h`), if
  /// any: a hypothesis (only), else the constants of [_constants], else
  /// dot notation. Throws when there is none.
  List<(Expr, Expr, Expr?)> _resolve(String name, _Goal g) {
    final local = _local(name, g);
    if (local != null) return [(local, tc.localOf(local).type, null)];
    final constants = [
      for (final c in _constants(name))
        () {
          final d = env[c]!;
          final levels = [for (final _ in d.levelParams) _newLevelMeta()];
          return (
            Const(c, levels) as Expr,
            instantiateLevels(d.type, d.levelParams, levels),
            null as Expr?,
          );
        }(),
    ];
    if (constants.isNotEmpty) return constants;
    // `h.f`: a hypothesis `h`, `f` its type's namespace's (`Eq.symm`), or
    // `h.1`, the structure's first field.
    final dot = name.indexOf('.');
    if (dot > 0) {
      final object = _local(name.substring(0, dot), g);
      final field = name.substring(dot + 1);
      if (object != null && !field.contains('.')) {
        final index = int.tryParse(field);
        if (index != null && index > 0) {
          // `h.1`: a field of the structure the type reduces to.
          final (h, _) = appSpine(tc.whnf(_subst(tc.localOf(object).type)));
          if (h is Const) {
            final p = Proj(h.name, index - 1, object);
            return [(p, tc.infer(p), null)];
          }
        }
        // `h.f`: the type's head as written first (`h : a ≠ b` finds
        // `Ne.symm`, before `Ne` unfolds to a Π), then one unfolding at a
        // time, as Lean's lookup goes.
        Expr? t = _subst(tc.localOf(object).type);
        for (var i = 0; t != null && i < 8; i++) {
          final (h, _) = appSpine(tc.whnfCore(t));
          if (h is Const) {
            final c = h.name.str(field);
            final d = env[c];
            if (d != null) {
              final levels = [for (final _ in d.levelParams) _newLevelMeta()];
              return [
                (
                  Const(c, levels),
                  instantiateLevels(d.type, d.levelParams, levels),
                  object,
                ),
              ];
            }
          }
          t = _unfoldHead(t);
        }
      }
    }
    throw _Unsupported('unknown name $name');
  }

  /// The hypothesis of [g] named [name] (the latest), or null.
  FVar? _local(String name, _Goal g) {
    for (final h in g.context.reversed) {
      if ('${tc.localOf(h).name}' == name) return h;
    }
    return null;
  }

  /// The first of [_constants] (for `unfold`), or null.
  KName? _constant(String name) {
    final all = _constants(name);
    return all.isEmpty ? null : all.first;
  }

  /// The constants [name] may denote, in the order they are tried: in the
  /// theorem's namespaces (innermost first), at the root, and as an ℝ fact
  /// of `NativeReal.lean` (Mathlib's `mul_self_nonneg` is in the ℝ
  /// snapshot too, but its instance arguments need instance search). For
  /// [_resolve] and [_constant].
  List<KName> _constants(String name) => [
    for (final candidate in [
      for (final ns in namespaces) '$ns.$name',
      name,
      'ProofLang.Native.Real.$name',
    ])
      if (env[KName.parse(candidate)] != null) KName.parse(candidate),
  ];

  // -------------------------------------------------------------------
  // Metavariables and unification

  /// A fresh metavariable of [type]: a local of [tc] (so terms mentioning
  /// it can be typed) registered unassigned in [_metasResolved]. For
  /// implicit arguments, `_`, and the premises `apply`/`constructor` open.
  FVar _newMeta(Expr type) {
    final m = tc.mkLocal(KName.parse('?m${_metaCount++}'), type);
    _metasResolved[m.id] = null;
    return m;
  }

  /// A fresh universe metavariable (an `LParam` named `?u…`, registered
  /// in [_levelMetasResolved]): one per level parameter of a constant a
  /// term mentions ([_resolve]).
  Level _newLevelMeta() {
    final n = KName.parse('?u${_metaCount++}');
    _levelMetasResolved[n] = null;
    return LParam(n);
  }

  /// A copy of every assignment, to undo a failed attempt with
  /// [_restoreMetas] (unification, an `apply` arity, a name's candidates).
  (Map<int, Expr?>, Map<KName, Level?>) _saveMetas() =>
      (Map.of(_metasResolved), Map.of(_levelMetasResolved));

  /// The assignments back to [s] (from [_saveMetas]).
  void _restoreMetas((Map<int, Expr?>, Map<KName, Level?>) s) {
    _metasResolved
      ..clear()
      ..addAll(s.$1);
    _levelMetasResolved
      ..clear()
      ..addAll(s.$2);
  }

  /// Whether [e] is a metavariable (assigned or not; [_subst] first to
  /// see an assigned one's value). For [_unifyCore] and [_pattern].
  bool _isMeta(Expr e) => e is FVar && _metasResolved.containsKey(e.id);

  /// [e] with the assigned metavariables (and level metavariables)
  /// replaced by their values.
  Expr _subst(Expr e) {
    final cache = <Expr, Expr>{};
    Expr go(Expr x) {
      if (!x.hasFVar && !_mayHaveLevelMeta(x)) return x;
      final hit = cache[x];
      if (hit != null) return hit;
      final Expr r = switch (x) {
        FVar(:final id) when _metasResolved[id] != null => go(
          _metasResolved[id]!,
        ),
        App(:final fn, :final arg) => App(go(fn), go(arg)),
        Lam(:final name, :final type, :final body, :final info) => Lam(
          name,
          go(type),
          go(body),
          info,
        ),
        Pi(:final name, :final type, :final body, :final info) => Pi(
          name,
          go(type),
          go(body),
          info,
        ),
        Let(:final name, :final type, :final value, :final body) => Let(
          name,
          go(type),
          go(value),
          go(body),
        ),
        Proj(:final struct, :final index, :final of) => Proj(
          struct,
          index,
          go(of),
        ),
        Const(:final name, :final levels) => Const(name, [
          for (final l in levels) _substLevel(l),
        ]),
        Sort(:final level) => Sort(_substLevel(level)),
        _ => x,
      };
      cache[x] = r;
      return r;
    }

    return go(e);
  }

  /// Whether [e] may mention a level metavariable (any constant or sort
  /// with levels, while some exist): [_subst]'s shortcut.
  bool _mayHaveLevelMeta(Expr e) => _levelMetasResolved.isNotEmpty;

  Level _substLevel(Level l) => switch (l) {
    LParam(:final name) when _levelMetasResolved[name] != null => _substLevel(
      _levelMetasResolved[name]!,
    ),
    LSucc(:final of) => LSucc(_substLevel(of)),
    LMax(:final a, :final b) => LMax(_substLevel(a), _substLevel(b)),
    LIMax(:final a, :final b) => LIMax(_substLevel(a), _substLevel(b)),
    _ => l,
  };

  /// Whether [e] mentions a metavariable: a finished term must not
  /// ([_elaborateClosed]), and two terms without any are compared by
  /// definitional equality instead of unified ([_unifyCore]).
  bool _hasMeta(Expr e) {
    var found = false;
    final seen = <Expr>{};
    void go(Expr x) {
      if (found || !x.hasFVar || !seen.add(x)) return;
      switch (x) {
        case FVar(:final id) when _metasResolved.containsKey(id):
          found = true;
        case App(:final fn, :final arg):
          go(fn);
          go(arg);
        case Lam(:final type, :final body) || Pi(:final type, :final body):
          go(type);
          go(body);
        case Let(:final type, :final value, :final body):
          go(type);
          go(value);
          go(body);
        case Proj(:final of):
          go(of);
        default:
      }
    }

    go(e);
    return found;
  }

  /// Whether [e] mentions a universe metavariable (in a constant's levels
  /// or a sort): [_hasMeta] for levels, with the same uses, and `apply`'s.
  bool _hasLevelMeta(Expr e) {
    if (_levelMetasResolved.isEmpty) return false;
    var found = false;
    bool level(Level l) => switch (l) {
      LParam(:final name) => _levelMetasResolved.containsKey(name),
      LSucc(:final of) => level(of),
      LMax(:final a, :final b) ||
      LIMax(:final a, :final b) => level(a) || level(b),
      _ => false,
    };
    final seen = <Expr>{};
    void go(Expr x) {
      if (found || !seen.add(x)) return;
      switch (x) {
        case Const(:final levels):
          if (levels.any(level)) found = true;
        case Sort(level: final l):
          if (level(l)) found = true;
        case App(:final fn, :final arg):
          go(fn);
          go(arg);
        case Lam(:final type, :final body) || Pi(:final type, :final body):
          go(type);
          go(body);
        case Let(:final type, :final value, :final body):
          go(type);
          go(value);
          go(body);
        case Proj(:final of):
          go(of);
        default:
      }
    }

    go(e);
    return found;
  }

  /// Unifies [a] and [b], assigning metavariables; false (with partial
  /// assignments undone) when they do not unify. First-order, with
  /// higher-order patterns (`?p x y` with distinct hypotheses), and
  /// unfolding a head definition one step when the heads differ.
  bool _unify(Expr a, Expr b, [int depth = 0]) {
    final saved = _saveMetas();
    if (_unifyCore(a, b, depth)) return true;
    _restoreMetas(saved);
    return false;
  }

  /// [_unify] without undoing on failure (its callers do): metavariables
  /// assigned (with types unified, [_assign]), patterns, then Π/λ, same
  /// heads argument by argument, and last one δ-step of the higher head,
  /// up to [depth] 8.
  bool _unifyCore(Expr a, Expr b, int depth) {
    a = _subst(a);
    b = _subst(b);
    if (identical(a, b) || a == b) return true;
    if (_isMeta(a)) return _assign(a as FVar, b);
    if (_isMeta(b)) return _assign(b as FVar, a);
    final pattern = _pattern(a, b) || _pattern(b, a);
    if (pattern) return true;
    if (!_hasMeta(a) &&
        !_hasMeta(b) &&
        !_hasLevelMeta(a) &&
        !_hasLevelMeta(b)) {
      return _defEq(a, b);
    }
    switch ((a, b)) {
      case (Sort(level: final l), Sort(level: final m)):
        return _unifyLevel(l, m);
      case (Pi(), Pi()) || (Lam(), Lam()):
        final (ta, ba) = a is Pi ? (a.type, a.body) : ((a as Lam).type, a.body);
        final (tb, bb) = b is Pi ? (b.type, b.body) : ((b as Lam).type, b.body);
        if (!_unifyCore(ta, tb, depth)) return false;
        final x = tc.mkLocal(KName.parse('x'), _subst(ta));
        return _unifyCore(instantiate1(ba, x), instantiate1(bb, x), depth);
      default:
    }
    final (ha, xa) = appSpine(a);
    final (hb, xb) = appSpine(b);
    if (ha is Const &&
        hb is Const &&
        identical(ha.name, hb.name) &&
        xa.length == xb.length) {
      final saved = _saveMetas();
      var ok = ha.levels.length == hb.levels.length;
      for (var i = 0; ok && i < ha.levels.length; i++) {
        ok = _unifyLevel(ha.levels[i], hb.levels[i]);
      }
      for (var i = 0; ok && i < xa.length; i++) {
        ok = _unifyCore(xa[i], xb[i], depth);
      }
      if (ok) return true;
      _restoreMetas(saved);
    } else if (ha is FVar && hb is FVar && ha == hb && xa.length == xb.length) {
      var ok = true;
      for (var i = 0; ok && i < xa.length; i++) {
        ok = _unifyCore(xa[i], xb[i], depth);
      }
      if (ok) return true;
    }
    if (depth >= 8) return false;
    // Different heads: unfold one (the one that unfolds), and retry.
    final ua = _unfoldHead(a), ub = _unfoldHead(b);
    if (ua != null && (ub == null || _height(ha) >= _height(hb))) {
      return _unifyCore(ua, b, depth + 1);
    }
    if (ub != null) return _unifyCore(a, ub, depth + 1);
    return false;
  }

  /// The definitional height of the constant [h] (0 for anything else):
  /// [_unifyCore] unfolds the higher side first, as the kernel does.
  int _height(Expr h) {
    if (h is! Const) return 0;
    final d = env[h.name];
    return d is DefinitionDecl && d.hints is RegularHints
        ? (d.hints as RegularHints).height
        : 0;
  }

  /// [e] with its head definition unfolded one step and β-reduced (or its
  /// weak head normal form without δ, when that differs); null when
  /// neither changes it.
  Expr? _unfoldHead(Expr e) {
    final core = tc.whnfCore(e);
    if (!identical(core, e) && core != e) return core;
    final (h, xs) = appSpine(e);
    if (h is! Const) return null;
    final d = env[h.name];
    if (d is! DefinitionDecl) return null;
    return tc.whnfCore(
      mkApp(instantiateLevels(d.value, d.levelParams, h.levels), xs),
    );
  }

  /// `?m x₁ … xₙ` (distinct hypotheses, not metavariables) := [b]: then
  /// `?m := λ x₁ … xₙ, b`. Whether [a] was such a pattern and assigned.
  bool _pattern(Expr a, Expr b) {
    final (h, xs) = appSpine(a);
    if (xs.isEmpty || !_isMeta(h)) return false;
    final vars = <FVar>[];
    for (final x in xs) {
      if (x is! FVar || _isMeta(x) || vars.contains(x)) return false;
      vars.add(x);
    }
    return _assign(h as FVar, tc.lamOver(vars, b));
  }

  /// Assigns the metavariable [m] := [v] (false when [v] mentions [m]: the
  /// occurs check). The metavariable's type is unified with [v]'s too:
  /// that is how a universe level occurring only in a binder's type is
  /// solved (`absurd.{v} {b : Sort v}`: `?b := q` fixes `?v := 0`). For
  /// [_unifyCore] and [_pattern].
  bool _assign(FVar m, Expr v) {
    if (_mentionsFVar(v, m)) return false;
    _metasResolved[m.id] = v;
    final Expr vType;
    try {
      vType = tc.infer(_subst(v));
    } on KernelError {
      // Not typable yet (other metavariables pending): the kernel checks
      // the finished term anyway.
      return true;
    }
    if (_unifyCore(_subst(tc.localOf(m).type), vType, 0)) return true;
    _metasResolved[m.id] = null;
    return false;
  }

  /// Unifies universe levels: equal ones (normalised), a level
  /// metavariable assigned, or successors of unifiable levels. For
  /// [_unifyCore]'s sorts and constants.
  bool _unifyLevel(Level a, Level b) {
    a = _substLevel(a);
    b = _substLevel(b);
    if (a == b || Level.isEquiv(a, b)) return true;
    if (a is LParam && _levelMetasResolved.containsKey(a.name)) {
      _levelMetasResolved[a.name] = b;
      return true;
    }
    if (b is LParam && _levelMetasResolved.containsKey(b.name)) {
      _levelMetasResolved[b.name] = a;
      return true;
    }
    if (a is LSucc && b is LSucc) return _unifyLevel(a.of, b.of);
    return false;
  }

  /// Bounded definitional equality (no metavariables): a failed check is
  /// a normal outcome here, not a reason to spend the whole budget.
  bool _defEq(Expr a, Expr b) {
    final saved = tc.fuel;
    final limit = saved < 2000000 ? saved : 2000000;
    tc.fuel = limit;
    try {
      return tc.isDefEq(a, b);
    } on KernelError {
      return false;
    } finally {
      tc.fuel = saved - (limit - tc.fuel);
    }
  }

  // -------------------------------------------------------------------
  // Terms

  /// [type] as a Π (through definitions that unfold to one: `¬p`,
  /// `Injective f`), or null.
  Pi? _asPi(Expr type) {
    var t = _subst(type);
    for (var i = 0; i < 8; i++) {
      if (t is Pi) return t;
      final next = _unfoldHead(t);
      if (next == null) return null;
      t = next;
    }
    return null;
  }

  /// [e] with every application of the constant [name] unfolded one step
  /// (and β-reduced): `unfold`.
  Expr _unfold(Expr e, KName name) {
    final d = env[name];
    if (d is! DefinitionDecl) throw _Unsupported('$name is not a definition');
    final seen = <Expr, Expr>{};
    Expr go(Expr x) {
      final hit = seen[x];
      if (hit != null) return hit;
      final (h, xs) = appSpine(x);
      Expr r;
      if (h is Const && identical(h.name, name)) {
        r = _betaHead(
          mkApp(instantiateLevels(d.value, d.levelParams, h.levels), [
            for (final a in xs) go(a),
          ]),
        );
      } else {
        r = switch (x) {
          App(:final fn, :final arg) => App(go(fn), go(arg)),
          Lam(:final name, :final type, :final body, :final info) => Lam(
            name,
            go(type),
            go(body),
            info,
          ),
          Pi(:final name, :final type, :final body, :final info) => Pi(
            name,
            go(type),
            go(body),
            info,
          ),
          _ => x,
        };
      }
      seen[x] = r;
      return r;
    }

    return go(e);
  }

  /// [e] with its head β-redexes reduced (`(λ x, b) a` → `b[a]`).
  static Expr _betaHead(Expr e) {
    var (h, xs) = appSpine(e);
    var changed = false;
    while (h is Lam && xs.isNotEmpty) {
      h = instantiate1(h.body, xs.first);
      xs = xs.sublist(1);
      changed = true;
    }
    if (!changed) return e;
    return _betaHead(mkApp(h, xs));
  }

  /// Whether [e] mentions the free variable [v]. For [_assign]'s occurs
  /// check, the goal order of [_premiseOrder], and `induction`'s check that
  /// no other hypothesis depends on its variable.
  static bool _mentionsFVar(Expr e, FVar v) {
    final seen = <Expr>{};
    bool go(Expr x) {
      if (!x.hasFVar || !seen.add(x)) return false;
      return switch (x) {
        FVar(:final id) => id == v.id,
        App(:final fn, :final arg) => go(fn) || go(arg),
        Lam(:final type, :final body) ||
        Pi(:final type, :final body) => go(type) || go(body),
        Let(:final type, :final value, :final body) =>
          go(type) || go(value) || go(body),
        Proj(:final of) => go(of),
        _ => false,
      };
    }

    return go(e);
  }

  static Expr _c(String name, [List<Level> levels = const []]) =>
      Const(KName.parse(name), levels);

  static bool _isNat(Expr e) => e is Const && '${e.name}' == 'Nat';

  static Expr _natNumeral(BigInt n) => mkApp(_c('OfNat.ofNat', [Level.zero]), [
    _c('Nat'),
    NatLit(n),
    App(_c('instOfNatNat'), NatLit(n)),
  ]);

  static Expr _intNumeral(BigInt n) => mkApp(_c('OfNat.ofNat', [Level.zero]), [
    _c('Int'),
    NatLit(n),
    App(_c('instOfNat'), NatLit(n)),
  ]);

  /// `k + 1` over ℕ, as Lean states an induction's successor case.
  static Expr _natSucc(Expr k) =>
      mkApp(_c('HAdd.hAdd', [Level.zero, Level.zero, Level.zero]), [
        _c('Nat'),
        _c('Nat'),
        _c('Nat'),
        mkApp(_c('instHAdd', [Level.zero]), [_c('Nat'), _c('instAddNat')]),
        k,
        _natNumeral(BigInt.one),
      ]);
}
