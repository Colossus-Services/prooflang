// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_type_checker.dart';
import 'native_elaborator.dart';
import 'native_instances.dart';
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

  /// The project's inductive types (since 0.34.0), by kernel name: the
  /// only ones `induction … with` runs on by their recursor. Lean's
  /// `induction` takes a type's `@[induction_eliminator]` when it has one
  /// (ℤ's, in Mathlib, with cases `hz`, `hp`, `hn`), so another type's
  /// cases need not be its recursor's. Empty: none.
  final Set<KName> projectInductives;

  NativeTactics(
    this.env,
    this.prover, {
    this.fallback = true,
    this.projectInductives = const {},
  });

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
      // A free variable left in the proof (a metavariable no tactic
      // solved, a local out of its scope) is a bug of the tactics: no
      // proof, named, rather than one the kernel rejects.
      if (proof != null && proof.hasFVar) {
        final names = run.freeNames(proof);
        lastFailure = 'a proof left open at ${names.join(', ')}';
        return null;
      }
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

  /// `at h₁ h₂` (the hypotheses unfolded, the goal too with `⊢`), or
  /// `at *` ([everywhere]); neither: the goal only.
  final List<String> hypotheses;
  final bool goal;
  final bool everywhere;

  const _Unfold(
    this.names, {
    this.hypotheses = const [],
    this.goal = true,
    this.everywhere = false,
  });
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

/// `induction x (using r) with | c names => tactics …`.
final class _Induction extends _Tactic {
  final String variable;

  /// Constructor (or minor premise) name → its binder names and tactics.
  final Map<String, (List<String>, List<_Tactic>)> cases;

  /// The eliminator of `using r` (`Nat.strongRecOn`), or null: the type's
  /// recursor.
  final String? using;

  const _Induction(this.variable, this.cases, {this.using});
}

/// `cases x with | c names => tactics …`, or `cases x` alone (since
/// 0.54.0): the goal once per constructor of `x`'s project inductive type
/// that its index allows, no hypotheses. On an indexed family at an index
/// of its own (`v : Vec ℕ 1`), the index equation is solved: a
/// constructor whose index cannot be it is no case, and one whose index
/// is a field plus a numeral (`m + 1`) has that field fixed (`m := 0`).
final class _Cases extends _Tactic {
  final String variable;

  /// Constructor name → its fields' names and tactics; null for `cases x`
  /// alone, whose cases are left to the tactics after it.
  final Map<String, (List<String>, List<_Tactic>)>? cases;

  /// The line of a `cases x` alone: on a variable that is no project
  /// inductive type's (`h : False`), it goes to the prover as a
  /// [_Finish], as it did before 0.54.0.
  final String? text;

  const _Cases(this.variable, this.cases, {this.text});
}

/// `have name : type := value` (`this` when unnamed; the type inferred
/// from the value when omitted); [block] for `:= by` with the tactics on
/// the following lines.
final class _Have extends _Tactic {
  final String name;
  final _Term? type;
  final _Term? value;
  final List<_Tactic>? block;

  const _Have(this.name, this.type, this.value, this.block);
}

/// `show T`: the goal, restated as a definitionally equal [type].
final class _Show extends _Tactic {
  final _Term type;

  const _Show(this.type);
}

/// `change T at h` (since 0.44.0): the hypothesis [name] retyped as a
/// definitionally equal [type], in place (as `unfold … at h` does).
final class _ChangeAt extends _Tactic {
  final _Term type;
  final String name;

  const _ChangeAt(this.type, this.name);
}

/// `set x := e with h` (since 0.44.0): a new variable [name] for the term
/// [value], the goal's occurrences of it replaced, and [equation] `h : x =
/// e` (an inaccessible one without `with`). Lean makes `x` a `let`; here
/// it is bound and given its equation, the goal's proof applied to `e` and
/// `rfl`. The hypotheses keep `e`.
final class _SetTactic extends _Tactic {
  final String name;
  final _Term? type;
  final _Term value;
  final String? equation;

  const _SetTactic(this.name, this.type, this.value, this.equation);
}

/// `refine t`: [term] with `?_` holes, each a new goal.
final class _Refine extends _Tactic {
  final _Term term;

  const _Refine(this.term);
}

/// `· tactics`: the first goal, closed by [tactics].
final class _Focus extends _Tactic {
  final List<_Tactic> tactics;

  const _Focus(this.tactics);
}

/// `subst h` (an equation, or a variable an equation defines).
final class _Subst extends _Tactic {
  final String name;

  const _Subst(this.name);
}

/// `by_cases h : p`: one goal with `h : p`, one with `h : ¬p`.
final class _ByCases extends _Tactic {
  final String name;
  final _Term proposition;

  const _ByCases(this.name, this.proposition);
}

/// `rw [rules] (at locations)`, `rwa` ([assumption] after), and `simp only
/// [rules] (at locations)` ([simp]: definitions among the rules unfold,
/// and rewriting repeats while it changes something).
final class _Rewrite extends _Tactic {
  /// Each rule's term and whether it is reversed (`← h`).
  final List<(_Term, bool)> rules;

  /// The hypotheses rewritten; [goal] whether the goal is too (`⊢`, or no
  /// `at`).
  final List<String> hypotheses;
  final bool goal;
  final bool assumption;
  final bool simp;

  /// Whether the rewritten goal is closed when its sides are the same
  /// (`rw` and `simp only` do; `rewrite` does not).
  final bool rfl;

  /// The rules' text, for [simp]'s definitions (`simp only [factorial]`).
  final List<String> names;

  /// Whether a rule's side matches syntactically only, no definition
  /// unfolded (since 0.44.0, `push_neg`'s): as `simp` matches at reducible
  /// transparency, so `Nat.not_le`'s `¬ a ≤ b` does not take `¬ 3 < n`
  /// (`3 + 1 ≤ n` once `<` unfolds).
  final bool strict;

  const _Rewrite(
    this.rules, {
    this.hypotheses = const [],
    this.goal = true,
    this.assumption = false,
    this.simp = false,
    this.rfl = true,
    this.names = const [],
    this.strict = false,
  });

  /// This rewrite, its rules matching syntactically ([strict]).
  _Rewrite asStrict() => _Rewrite(
    rules,
    hypotheses: hypotheses,
    goal: goal,
    assumption: assumption,
    simp: simp,
    rfl: rfl,
    names: names,
    strict: true,
  );
}

/// `conv_lhs => rw [rules]` / `conv_rhs => rw [rules]`: [rewrite] on one
/// side of an equation goal only ([right]: the right side).
final class _Conv extends _Tactic {
  final bool right;
  final _Rewrite rewrite;

  const _Conv(this.right, this.rewrite);
}

/// Lean's `calc` tactic: each step's relation (its left side `_` after the
/// first, the previous step's right side), and its proof, a term or a
/// `by` block.
final class _Calc extends _Tactic {
  final List<(_Term relation, _Term? proof, List<_Tactic>? block)> steps;

  const _Calc(this.steps);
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

/// `p₁ | p₂ | …`: the cases of an `∨` (`a ∨ (b ∨ c)` for three, as Lean
/// nests them), each destructured by its pattern.
final class _PAlt extends _Pattern {
  final List<_Pattern> items;

  const _PAlt(this.items);
}

/// Goals and how their proofs make one proof: what a tactic step, or a
/// destructuring, turns a goal into.
typedef _Split = (List<_Goal>, Expr Function(List<Expr>));

/// A snapshot of the elaboration's state (see [_Run._saveMetas]): the
/// assignments of metavariables and of universe metavariables, the
/// postponed `by` blocks, and how many binders were retyped.
typedef _MetaState = (
  Map<int, Expr?>,
  Map<KName, Level?>,
  List<(FVar, String, List<FVar>)>,
  int,
  int,
);

/// Parses `rcases` patterns (see [_Pattern]).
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
      out.add(_primary());
      _skip();
    }
    return out;
  }

  void _skip() {
    while (_i < s.length && s[_i].trim().isEmpty) {
      _i++;
    }
  }

  /// One pattern, with `|` alternatives ([_PAlt]). For [single], and
  /// inside tuples and parentheses.
  _Pattern _pattern() {
    final first = _primary();
    _skip();
    if (_i >= s.length || s[_i] != '|') return first;
    final items = [first];
    while (_i < s.length && s[_i] == '|') {
      _i++;
      items.add(_primary());
      _skip();
    }
    return _PAlt(items);
  }

  /// One pattern without alternatives: `⟨p, …⟩` a tuple (flattened to the
  /// right, see [_PTuple]), `(p)` grouping, `_` and `rfl` the keywords,
  /// anything else a name. For [_pattern] and [all] (`rintro`'s patterns,
  /// whose alternatives need parentheses).
  _Pattern _primary() {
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

  /// `linarith [t₁, …]`'s and `nlinarith [t₁, …]`'s terms: facts the
  /// prover gets as hypotheses (each one that elaborates natively; the
  /// rest are left out, as the prover's own squares may do without them).
  final List<_Term> hints;

  const _Finish(this.text, {this.hints = const []});
}

/// `field_simp` (since 0.29.0): a goal `n / d = r` becomes `n = r * d`
/// (`r = n / d` becomes `r * d = n`), `d ≠ 0` a hypothesis, as Lean's
/// clears the denominator for the `ring` that usually follows. Any other
/// goal goes to the prover, as a [_Finish] (`field_simp` closing it, as
/// Lean's does when `ring_nf` finishes the job). [text] is kept for
/// messages; simp lemmas after it (`field_simp [h]`) are not read.
final class _FieldSimp extends _Tactic {
  final String text;

  const _FieldSimp(this.text);
}

/// `match n with | 0 => … | 1 => … | k + c => …` on a natural number
/// [variable] (since 0.33.0): [numerals]' tactics for `0`, …, `c − 1` in
/// order, then [rest]'s for `k + c` ([predecessor] `k`). The hypotheses
/// that mention `n` are reverted and introduced again in each case, as
/// Lean's `match` generalizes them.
final class _MatchNat extends _Tactic {
  final String variable;
  final List<List<_Tactic>> numerals;
  final String predecessor;
  final List<_Tactic> rest;

  const _MatchNat(this.variable, this.numerals, this.predecessor, this.rest);
}

/// `push_cast` on the goal (since 0.31.0): casts ℕ → ℝ moved to the leaves
/// (`↑(k + 1)` to `↑k + 1`, `↑(m * n)` to `↑m * ↑n`, `↑0` to `0`), by
/// rewriting with the ℝ helpers of `NativeReal.lean` ([rules]), in rounds
/// until nothing changes ([maxRounds] at most), the goal left open as
/// Lean's leaves it. It never fails, as Lean's does not: nothing to
/// move leaves the goal as it is. Not moved: a numeral `↑2` (Mathlib's
/// `Nat.cast_ofNat` takes an `AtLeastTwo` instance, which the native
/// tactics cannot synthesize), which the ℝ ring reads as `2` anyway.
final class _PushCast extends _Tactic {
  const _PushCast();

  /// The most rounds of [rules]: each moves at least one cast.
  static const maxRounds = 16;

  /// The helpers, in order.
  static const rules = [
    'ProofLang.Native.Real.natCast_succ',
    'ProofLang.Native.Real.natCast_add',
    'ProofLang.Native.Real.natCast_mul',
    'ProofLang.Native.Real.natCast_zero',
    'ProofLang.Native.Real.natCast_one',
  ];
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

/// `a op b`: arithmetic (`+ - * / % ^`, on ℕ, ℤ or ℝ by the operands'
/// type), relations (`= ≠ < ≤ > ≥ ∣`) and connectives (`∧ ∨ → ↔`).
final class _BinTerm extends _Term {
  final String op;
  final _Term left, right;

  const _BinTerm(this.op, this.left, this.right);
}

/// `¬ p`.
final class _NotTerm extends _Term {
  final _Term operand;

  const _NotTerm(this.operand);
}

/// `-t`: negation at ℤ or ℝ (Lean's `prefix:75`, so `-x ^ 2` is
/// `-(x ^ 2)` and `-a * b` is `(-a) * b`). Since 0.30.0, for witnesses
/// such as `⟨-k, …⟩`.
final class _NegTerm extends _Term {
  final _Term operand;

  const _NegTerm(this.operand);
}

/// `∀ x y, body`, `∃ x, body` or `fun x y => body` ([kind] `∀`, `∃`,
/// `fun`), the binders' type given (`∀ x : T, …`) or inferred from use.
final class _BinderTerm extends _Term {
  final String kind;
  final List<String> names;
  final _Term? type;
  final _Term body;

  const _BinderTerm(this.kind, this.names, this.type, this.body);
}

/// `(t).f`: dot notation on a term (`(Nat.dvd_add_right h).mp`), `f` in
/// the namespace of the head of `t`'s type.
final class _FieldTerm extends _Term {
  final _Term object;
  final String field;

  const _FieldTerm(this.object, this.field);
}

/// A term already elaborated ([expr]): what `calc`'s `_` stands for (the
/// previous step's right side), and the parts [_BigOpTerm] elaborates
/// first.
final class _ExprTerm extends _Term {
  final Expr expr;

  const _ExprTerm(this.expr);
}

/// `∏ x ∈ s, body` / `∑ x ∈ s, body` ([op]: `Finset.prod`/`Finset.sum`),
/// over a finite set.
final class _BigOpTerm extends _Term {
  final String op;
  final String name;
  final _Term set;
  final _Term body;

  const _BigOpTerm(this.op, this.name, this.set, this.body);
}

/// `?_` in `refine`: a new goal.
final class _GoalHole extends _Term {
  const _GoalHole();
}

/// `|t|`: Mathlib's absolute value (at ℝ, the only carrier native terms
/// take it at).
final class _AbsTerm extends _Term {
  final _Term operand;

  const _AbsTerm(this.operand);
}

/// `(t : T)`: [term] elaborated at [type], cast up the numeric tower when
/// it is a smaller number (`(N : ℝ)` for `N : ℕ`), as Lean's `↑` does.
final class _AscriptionTerm extends _Term {
  final _Term term;
  final _Term type;

  const _AscriptionTerm(this.term, this.type);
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
      // The lines after this one indented deeper: its continuation.
      List<String> deeper() {
        final body = <String>[];
        while (i < lines.length && _indent(lines[i]) > indent) {
          body.add(lines[i]);
          i++;
        }
        return body;
      }

      // `· tactics`: a block for the first goal, on this line and deeper.
      if (line.startsWith('·') || line.startsWith('. ')) {
        final first = line.substring(1).trim();
        out.add(
          _Focus(
            _block([
              if (first.isNotEmpty) '${' ' * (indent + 2)}$first',
              ...deeper(),
            ]),
          ),
        );
        continue;
      }
      // `have … := by`, its tactics on the deeper lines.
      // (`have` as a whole word: `haveI` is another tactic.)
      if (RegExp(r'^have(\s|:)').hasMatch(line) &&
          RegExp(r':=\s*by$').hasMatch(line) &&
          i < lines.length &&
          _indent(lines[i]) > indent) {
        final head = line.substring(0, line.lastIndexOf('by')).trim();
        // (An empty block stands for the deeper lines, parsed below.)
        final have = _have(head.substring(4).trim(), const []);
        final body = deeper();
        out.add(
          have == null
              // Outside the subset: one tactic for the prover, its block
              // with it (not run on the main goal).
              ? _Finish([line, for (final l in body) l.trim()].join(' '))
              : _Have(have.name, have.type, null, _block(body)),
        );
        continue;
      }
      if (line.startsWith('induction ') && line.endsWith(' with')) {
        var variable = line
            .substring('induction '.length, line.length - ' with'.length)
            .trim();
        String? using;
        final at = variable.indexOf(' using ');
        if (at >= 0) {
          using = variable.substring(at + ' using '.length).trim();
          variable = variable.substring(0, at).trim();
        }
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
          // A second alternative of the same name is an error in Lean; the
          // map would keep only the last.
          if (cases.containsKey(binders.first)) {
            throw _Unsupported('induction: case ${binders.first} twice');
          }
          cases[binders.first] = (binders.sublist(1), _block(body));
        }
        if (cases.isEmpty) throw const _Unsupported('induction without cases');
        out.add(_Induction(variable, cases, using: using));
        continue;
      }
      // `cases x with | c names => …` and `cases x` (since 0.54.0), on a
      // variable of a project inductive type.
      final casesLine = RegExp(r"^cases\s+([\w'₀-₉]+)(\s+with)?$")
          .firstMatch(line);
      if (casesLine != null) {
        final variable = casesLine[1]!;
        if (casesLine[2] == null) {
          out.add(_Cases(variable, null, text: line));
          continue;
        }
        final cases = <String, (List<String>, List<_Tactic>)>{};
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
          if (cases.containsKey(binders.first)) {
            throw _Unsupported('cases: case ${binders.first} twice');
          }
          cases[binders.first] = (binders.sublist(1), _block(body));
        }
        if (cases.isEmpty) throw const _Unsupported('cases without cases');
        out.add(_Cases(variable, cases));
        continue;
      }
      // `match n with`, its `| 0 => …`, …, `| k + c => …` cases (since
      // 0.33.0); any other match stays the prover's.
      final match = RegExp(r"^match\s+([\w'₀-₉]+)\s+with$").firstMatch(line);
      if (match != null) {
        final start = i;
        final numerals = <int, List<_Tactic>>{};
        String? predecessor;
        int? offset;
        List<_Tactic>? rest;
        var shaped = true;
        // Constructor patterns (since 0.55.0: `| .node x f => …`, every
        // variable a name): the `match` is that `cases`.
        final constructors = <String, (List<String>, List<_Tactic>)>{};
        var byConstructor = true;
        while (i < lines.length && lines[i].trim().startsWith('|')) {
          final caseIndent = _indent(lines[i]);
          final head = lines[i].trim().substring(1);
          i++;
          final arrow = head.indexOf('=>');
          final body = <String>[
            if (arrow >= 0 && head.substring(arrow + 2).trim().isNotEmpty)
              ' ' * (caseIndent + 2) + head.substring(arrow + 2).trim(),
          ];
          while (i < lines.length && _indent(lines[i]) > caseIndent) {
            body.add(lines[i]);
            i++;
          }
          final pattern = arrow < 0 ? '' : head.substring(0, arrow).trim();
          final ctor = RegExp(r"^\.([\w'₀-₉]+)((?:\s+[\w'₀-₉]+)*)$")
              .firstMatch(pattern);
          if (ctor != null && !constructors.containsKey(ctor[1])) {
            final vars = ctor[2]!.trim();
            constructors[ctor[1]!] = (
              vars.isEmpty ? <String>[] : vars.split(RegExp(r'\s+')),
              _block(body),
            );
          } else {
            byConstructor = false;
          }
          final numeral = int.tryParse(pattern);
          final successor = RegExp(r"^([\w'₀-₉]+)\s*\+\s*(\d+)$")
              .firstMatch(pattern);
          if (numeral != null && !numerals.containsKey(numeral)) {
            numerals[numeral] = _block(body);
          } else if (successor != null && rest == null) {
            predecessor = successor[1];
            offset = int.parse(successor[2]!);
            rest = _block(body);
          } else {
            shaped = false;
          }
        }
        final c = offset ?? -1;
        final whole = [line, ...lines.sublist(start, i)].join(' ');
        if (byConstructor && constructors.isNotEmpty) {
          // `cases` with these alternatives; [_step] gives the whole
          // `match` to the prover, as before, when the variable is no
          // project type's or `cases` declines it.
          out.add(_Cases(match[1]!, constructors, text: whole));
        } else if (shaped &&
            rest != null &&
            c >= 1 &&
            numerals.length == c &&
            Iterable.generate(c).every(numerals.containsKey)) {
          out.add(
            _MatchNat(
              match[1]!,
              [for (var v = 0; v < c; v++) numerals[v]!],
              predecessor!,
              rest,
            ),
          );
        } else {
          // Not this shape: the whole `match` the prover's, as before.
          out.add(_Finish(whole));
        }
        continue;
      }
      // `calc`, its steps on this line and the deeper ones.
      if (line == 'calc' || line.startsWith('calc ')) {
        final body = deeper();
        out.add(
          _calcSteps(line.substring(4).trim(), body) ??
              _Finish([line, for (final l in body) l.trim()].join(' ')),
        );
        continue;
      }
      // A tactic continued on deeper-indented lines (`exact foo\n  bar`).
      var full = line;
      for (final l in deeper()) {
        full = '$full ${l.trim()}';
      }
      // `t <;> u` (u on every goal t makes) is not a sequence: one tactic,
      // which the prover stands in for.
      if (full.contains('<;>')) {
        out.add(_Finish(full));
        continue;
      }
      // A `by` term at a tactic's top level (`have e : T := by rw [h]; ring`,
      // `exact by simp; ring`) and a `case … =>` or `next =>` body take the
      // rest of the line, `;` included, as in Lean (since 0.27.0): the
      // parts after them stay with them.
      final parts = _splitTopLevel(full, ';');
      for (var i = 0; i < parts.length; i++) {
        var part = parts[i];
        if (_takesRestOfLine(part) && i + 1 < parts.length) {
          part = parts.sublist(i).join(';');
          i = parts.length;
        }
        out.add(_tactic(part.trim()));
      }
    }
    return out;
  }

  /// Whether tactic [s] extends, in Lean, to the end of its line, a `;`
  /// included: a `case … =>` or `next … =>` (its body is a tactic
  /// sequence), or one with a term `by` at its top level (outside
  /// brackets), the word `by` anywhere past the tactic's own first word.
  /// For the `;` splitting of [parse].
  static bool _takesRestOfLine(String s) {
    final t = s.trimLeft();
    if (RegExp(r'^(case|next)\b').hasMatch(t) && t.contains('=>')) return true;
    var depth = 0;
    for (var i = 0; i < t.length; i++) {
      final c = t[i];
      if ('([{⟨'.contains(c)) depth++;
      if (')]}⟩'.contains(c)) depth--;
      if (depth != 0 || i == 0) continue;
      // `by` as a word: not inside an identifier (`hby`, `by_cases`).
      final before = t[i - 1];
      if (t.startsWith('by', i) &&
          !RegExp(r'[\w.\x27]').hasMatch(before) &&
          RegExp(r'by(?![\w\x27])').matchAsPrefix(t, i) != null) {
        return true;
      }
    }
    return false;
  }

  /// A `calc` block's steps: the first from the text after `calc`
  /// ([first]) on, each later one from a line of [rest] starting with
  /// `_`. Each step is `relation := proof`, the proof a term or `by` and
  /// its tactics (on that line, and the step's lines after). Null when a
  /// step is outside the subset. For [_block].
  _Calc? _calcSteps(String first, List<String> rest) {
    final steps = <List<String>>[
      [if (first.isNotEmpty) first],
    ];
    // The steps after the first align, at the least indentation of the
    // `_ ` lines: a deeper one belongs to a step's block (a nested calc).
    int? stepIndent;
    for (final l in rest) {
      if (l.trim().startsWith('_ ')) {
        final i = _indent(l);
        if (stepIndent == null || i < stepIndent) stepIndent = i;
      }
    }
    for (final l in rest) {
      if (l.trim().startsWith('_ ') &&
          _indent(l) == stepIndent &&
          steps.last.isNotEmpty) {
        steps.add([l]);
      } else {
        steps.last.add(l);
      }
    }
    final out = <(_Term, _Term?, List<_Tactic>?)>[];
    for (final lines in steps) {
      final text = lines.join('\n');
      final at = _topLevelIndex(text, ':=');
      if (at < 0) return null;
      final relation = _termOrNull(text.substring(0, at).replaceAll('\n', ' '));
      if (relation == null) return null;
      final proof = text.substring(at + 2).trim();
      if (proof == 'by' ||
          proof.startsWith('by ') ||
          proof.startsWith('by\n')) {
        final after = proof.substring(2);
        final newline = after.indexOf('\n');
        final head = (newline < 0 ? after : after.substring(0, newline)).trim();
        final tail = newline < 0
            ? const <String>[]
            : after.substring(newline + 1).split('\n');
        final indent = tail.isEmpty ? 0 : _indent(tail.first);
        out.add((
          relation,
          null,
          _block([if (head.isNotEmpty) '${' ' * indent}$head', ...tail]),
        ));
      } else {
        final term = _termOrNull(proof.replaceAll('\n', ' '));
        if (term == null) return null;
        out.add((relation, term, null));
      }
    }
    return _Calc(out);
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
        var patternText = rest.substring(0, at).trim();
        var term = _termOrNull(rest.substring(at + 2).trim());
        // `obtain p : T := t` (since 0.32.0): `t` at `T`, as an ascription
        // (`obtain rfl | rfl : n = 0 ∨ n = 1 := by omega`). Patterns have no
        // `:` of their own, so the first ` : ` ends the pattern.
        final colon = patternText.indexOf(' : ');
        if (colon > 0 && term != null) {
          final type = _termOrNull(patternText.substring(colon + 3).trim());
          patternText = patternText.substring(0, colon).trim();
          term = type == null ? null : _AscriptionTerm(term, type);
        }
        final pattern = _patternsOrNull(
          () => [_PatternParser(patternText).single()],
        );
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
      case 'have':
        final h = _have(rest, null);
        if (h != null) return h;
      case 'show':
        final type = _termOrNull(rest);
        if (type != null) return _Show(type);
      // `change T` is `show T`; `change T at h` retypes `h`, definitionally
      // (since 0.44.0).
      case 'change':
        final at = rest.lastIndexOf(' at ');
        if (at < 0) {
          final type = _termOrNull(rest);
          if (type != null) return _Show(type);
        } else {
          final type = _termOrNull(rest.substring(0, at));
          final name = rest.substring(at + 4).trim();
          if (type != null && !name.contains(' ')) {
            return _ChangeAt(type, name);
          }
        }
      // `set x := e with h`, `set x : T := e` (since 0.44.0).
      case 'set' when _topLevelIndex(rest, ':=') > 0:
        final at = _topLevelIndex(rest, ':=');
        final head = rest.substring(0, at).trim();
        var valueText = rest.substring(at + 2).trim();
        String? equation;
        final withAt = valueText.lastIndexOf(' with ');
        if (withAt >= 0) {
          equation = valueText.substring(withAt + 6).trim();
          valueText = valueText.substring(0, withAt).trim();
        }
        final colon = _topLevelIndex(head, ':');
        final name = (colon < 0 ? head : head.substring(0, colon)).trim();
        final type = colon < 0 ? null : _termOrNull(head.substring(colon + 1));
        final value = _termOrNull(valueText);
        if (value != null &&
            !name.contains(' ') &&
            (colon < 0 || type != null) &&
            (equation == null || !equation.contains(' '))) {
          return _SetTactic(name, type, value, equation);
        }
      // `push_neg` (since 0.44.0): `simp only` with Mathlib's `push_neg`
      // lemmas, at the goal or `at h` ([_pushNegRules]).
      case 'push_neg':
        final rules = '[${[..._pushNegRules, ..._pushNegRules].join(', ')}]';
        // Not closing the goal by `rfl` after, as `push_neg` does not (only
        // a goal it turned into `True`).
        final r = _rewrite(
          rest.isEmpty ? rules : '$rules $rest',
          simp: true,
          rfl: false,
        );
        if (r != null) return r.asStrict();
      case 'refine':
        final term = _termOrNull(rest);
        if (term != null) return _Refine(term);
      case 'subst' when rest.isNotEmpty && !rest.contains(' '):
        return _Subst(rest);
      case 'by_cases' when rest.contains(':'):
        final at = rest.indexOf(':');
        final p = _termOrNull(rest.substring(at + 1).trim());
        if (p != null) return _ByCases(rest.substring(0, at).trim(), p);
      case 'rw' || 'rwa' || 'rewrite':
        // `rewrite` never tries `rfl` after; `rw` and `rwa` do.
        final r = _rewrite(
          rest,
          assumption: word == 'rwa',
          rfl: word != 'rewrite',
        );
        if (r != null) return r;
      case 'simp' when rest.startsWith('only '):
        final r = _rewrite(rest.substring(5).trim(), simp: true);
        if (r != null) return r;
      case 'linarith' || 'nlinarith'
          when rest.startsWith('[') && rest.endsWith(']'):
        // Each hint that parses; one outside the term subset is left out,
        // as one that does not elaborate is (see [_Finish.hints]).
        return _Finish(
          t,
          hints: [
            for (final h in _splitTopLevel(
              rest.substring(1, rest.length - 1),
              ',',
            ))
              ?_termOrNull(h.trim()),
          ],
        );
      // `conv_rhs => rw [rules]`: the conversion's one tactic a rewrite.
      case 'conv_lhs' || 'conv_rhs' when rest.startsWith('=>'):
        final inner = rest.substring(2).trim();
        if (inner.startsWith('rw ') || inner.startsWith('rewrite ')) {
          final r = _rewrite(inner.substring(inner.indexOf(' ') + 1).trim());
          if (r != null && r.hypotheses.isEmpty && r.goal) {
            return _Conv(word == 'conv_rhs', r);
          }
        }
      // `simpa [rules] using t`: `have this := t`, the rules at `this` and
      // the goal, then `this` closes it.
      case 'simpa' when rest.contains('using '):
        final at = rest.lastIndexOf('using ');
        final term = _termOrNull(rest.substring(at + 6).trim());
        final rulesText = rest.substring(0, at).trim();
        final r = rulesText.isEmpty
            ? const _Rewrite([])
            : _rewrite(rulesText, simp: true);
        if (term != null && r != null) {
          return _Focus([
            _Have('this', null, term, null),
            if (r.rules.isEmpty)
              const _Assumption()
            else
              _Rewrite(
                r.rules,
                hypotheses: const ['this'],
                assumption: true,
                simp: true,
                names: r.names,
              ),
          ]);
        }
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
        // `unfold f at h ⊢` / `at *`.
        final at = rest.indexOf(' at ');
        final defs = rest.substring(0, at).trim().split(RegExp(r'\s+'));
        final locations = rest.substring(at + 4).trim().split(RegExp(r'\s+'));
        if (locations.contains('*')) {
          return _Unfold(defs, everywhere: true);
        }
        return _Unfold(
          defs,
          hypotheses: [
            for (final l in locations)
              if (l != '⊢' && l != '|-') l,
          ],
          goal: locations.contains('⊢') || locations.contains('|-'),
        );
      case 'by_contra':
        // Unnamed: an inaccessible hypothesis, as Lean makes it.
        return _ByContra(rest);
      // Argument-less: with anything after them, they are not themselves.
      case 'constructor' when rest.isEmpty:
        return const _Constructor();
      case 'exfalso' when rest.isEmpty:
        return const _Exfalso();
      // A disjunct of `∨` (since 0.30.0): Lean's `left`/`right` apply the
      // first or second constructor, `Or.inl`/`Or.inr` at `∨`.
      case 'left' when rest.isEmpty:
        return const _Apply(_Name('Or.inl'));
      case 'right' when rest.isEmpty:
        return const _Apply(_Name('Or.inr'));
      case 'assumption' when rest.isEmpty:
        return const _Assumption();
      // At the goal only: `field_simp at h` leaves the goal alone in Lean,
      // so it stays the prover's (a [_Finish]).
      case 'field_simp' when !RegExp(r'\bat\b').hasMatch(rest):
        return _FieldSimp(t);
      // At the goal, with no simp lemmas of its own (since 0.31.0).
      case 'push_cast' when rest.isEmpty:
        return const _PushCast();
    }
    return _Finish(t);
  }

  /// `have`'s text after the keyword (`name : T := value`, `name :=
  /// value`, `: T := value`, `:= value`) as a [_Have], with the tactic
  /// [block] in place of a value (`:= by` with the tactics on the next
  /// lines); null when outside the subset.
  static _Have? _have(String rest, List<_Tactic>? block) {
    final at = _topLevelIndex(rest, ':=');
    final head = (at < 0 ? rest : rest.substring(0, at)).trim();
    final valueText = at < 0 ? '' : rest.substring(at + 2).trim();
    if (block == null && valueText.isEmpty && at >= 0) return null;
    final colon = _topLevelIndex(head, ':');
    final name = (colon < 0 ? head : head.substring(0, colon)).trim();
    if (name.contains(' ')) return null;
    final type = colon < 0 ? null : _termOrNull(head.substring(colon + 1));
    if (colon >= 0 && type == null) return null;
    final value = valueText.isEmpty ? null : _termOrNull(valueText);
    if (valueText.isNotEmpty && value == null) return null;
    // A bare `have h : T` (its proof the next goal) is not in the subset.
    if (value == null && block == null && at < 0) return null;
    return _Have(name.isEmpty ? 'this' : name, type, value, block);
  }

  /// `push_neg`'s rules (since 0.44.0), as Mathlib's `push_neg` rewrites:
  /// `¬∀` to `∃¬`, `¬∃` to `∀¬`, `¬(p ∧ q)` to `p → ¬q`, `¬(p ∨ q)` to
  /// `¬p ∧ ¬q`, `¬(p → q)` to `p ∧ ¬q`, `¬¬p` to `p`, `¬(a ≠ b)` to `a =
  /// b`, and `¬(a ≤ b)` to `b < a` (`<`, `≥`, `>` likewise) at ℕ and at ℝ:
  /// the rules match syntactically ([_Rewrite.strict]), so `≥` and `>`
  /// have their own. `¬(p → q)` before `¬∀`, whose `∀ x : ?α, ?p x` also
  /// takes the arrow, as Mathlib's `push_neg` checks an arrow first.
  /// [_parse] lists them twice, as each applies once in turn: a negation a
  /// rule brings in is pushed on the second pass (`¬∀ x, ∃ y, p` to `∃ x,
  /// ∀ y, ¬p`).
  static const _pushNegRules = [
    'Classical.not_imp',
    'Classical.not_forall',
    'not_exists',
    'not_and',
    'not_or',
    'Classical.not_not',
    'ProofLang.Native.Real.not_ne_iff',
    'Nat.not_le',
    'Nat.not_lt',
    'ProofLang.Native.Real.nat_not_ge',
    'ProofLang.Native.Real.nat_not_gt',
    'ProofLang.Native.Real.not_le_iff',
    'ProofLang.Native.Real.not_lt_iff',
    'ProofLang.Native.Real.not_ge_iff',
    'ProofLang.Native.Real.not_gt_iff',
  ];

  /// The first index of [token] in [s] outside brackets, or -1.
  static int _topLevelIndex(String s, String token) {
    var depth = 0;
    for (var i = 0; i < s.length; i++) {
      final c = s[i];
      if ('([{⟨'.contains(c)) depth++;
      if (')]}⟩'.contains(c)) depth--;
      // `:` of `:=` is not a type ascription.
      if (depth == 0 && s.startsWith(token, i)) {
        if (token == ':' && s.startsWith(':=', i)) continue;
        return i;
      }
    }
    return -1;
  }

  /// `rw`'s (or `simp only`'s) text after the keyword: `[r₁, ← r₂, …]`,
  /// then `at h₁ h₂ ⊢` optionally; null when outside the subset (`at *`,
  /// a rule that is not a term).
  static _Rewrite? _rewrite(
    String rest, {
    bool assumption = false,
    bool simp = false,
    bool rfl = true,
  }) {
    if (!rest.startsWith('[')) return null;
    final close = rest.indexOf(']');
    if (close < 0) return null;
    final rulesText = rest.substring(1, close);
    final after = rest.substring(close + 1).trim();
    final rules = <(_Term, bool)>[];
    final names = <String>[];
    for (final r in _splitTopLevel(rulesText, ',')) {
      var text = r.trim();
      var reverse = false;
      for (final arrow in const ['←', '<-']) {
        if (text.startsWith(arrow)) {
          reverse = true;
          text = text.substring(arrow.length).trim();
        }
      }
      final term = _termOrNull(text);
      if (term == null) return null;
      rules.add((term, reverse));
      names.add(text);
    }
    var hypotheses = const <String>[];
    var goal = true;
    if (after.isNotEmpty) {
      if (!after.startsWith('at ')) return null;
      final locations = after.substring(3).trim().split(RegExp(r'\s+'));
      if (locations.contains('*')) return null;
      goal = locations.contains('⊢') || locations.contains('|-');
      hypotheses = [
        for (final l in locations)
          if (l != '⊢' && l != '|-') l,
      ];
    }
    return _Rewrite(
      rules,
      hypotheses: hypotheses,
      goal: goal,
      assumption: assumption,
      simp: simp,
      rfl: rfl,
      names: names,
    );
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
    final t = _expr(0);
    _skip();
    if (_i < s.length) throw _Unsupported('unparsed term text at $_i');
    return t;
  }

  void _skip() {
    while (_i < s.length && s[_i].trim().isEmpty) {
      _i++;
    }
  }

  /// The binary operators, longest first, with Lean's binding powers and
  /// associativity (`right`): `↔` 20, `→` 25, `∨` 30, `∧` 35, relations
  /// 50, `+ -` 65, `* / %` 70, `^` 75.
  static const _operators = [
    ('<->', '↔', 20, false),
    ('->', '→', 25, true),
    ('↔', '↔', 20, false),
    ('→', '→', 25, true),
    ('∨', '∨', 30, true),
    ('∧', '∧', 35, true),
    ('≠', '≠', 50, false),
    ('≤', '≤', 50, false),
    ('≥', '≥', 50, false),
    ('<=', '≤', 50, false),
    ('>=', '≥', 50, false),
    ('=', '=', 50, false),
    ('<', '<', 50, false),
    ('>', '>', 50, false),
    ('∣', '∣', 50, false),
    ('≡', '≡', 50, false),
    // Set membership (since 0.44.0), [_setMembership].
    ('∈', '∈', 50, false),
    ('∉', '∉', 50, false),
    ('+', '+', 65, false),
    ('-', '-', 65, false),
    ('*', '*', 70, false),
    ('/', '/', 70, false),
    ('%', '%', 70, false),
    ('^', '^', 75, true),
  ];

  /// The operator at the cursor: (its spelling's length, its canonical
  /// symbol, binding power, right-associative), or null.
  (int, String, int, bool)? _operator() {
    _skip();
    for (final (spelling, op, bp, right) in _operators) {
      // `=>` ends a `fun`'s binders, `:=` belongs to the tactic.
      if (s.startsWith(spelling, _i) &&
          !(spelling == '=' && s.startsWith('=>', _i))) {
        return (spelling.length, op, bp, right);
      }
    }
    return null;
  }

  /// A term whose operators bind tighter than [minBp] (Pratt parsing).
  _Term _expr(int minBp) {
    _skip();
    _Term left;
    if (_i < s.length && s[_i] == '¬') {
      _i++;
      // `¬ a = b` is `¬ (a = b)`; `¬ p ∧ q` is `(¬ p) ∧ q`.
      left = _NotTerm(_expr(40));
    } else if (_i < s.length && s[_i] == '-' && !s.startsWith('->', _i)) {
      _i++;
      // Lean's `prefix:75 "-"`: the operand takes `^` (75), not `*` (70).
      left = _NegTerm(_expr(74));
    } else {
      left = _application();
    }
    while (true) {
      final o = _operator();
      if (o == null) break;
      final (length, op, bp, right) = o;
      // Left-associative operators parse their right side at their own
      // power (an equal one stops it); right-associative at one less.
      if (bp <= minBp) break;
      _i += length;
      if (op == '≡') {
        left = _congruence(left);
        continue;
      }
      left = _BinTerm(op, left, _expr(right ? bp - 1 : bp));
    }
    return left;
  }

  /// Mathlib's congruence notation after `a ≡`: `b [MOD n]` is `Nat.ModEq
  /// n a b`, `b [ZMOD n]` is `Int.ModEq n a b` (`notation:50`, so `b`
  /// parses at the relations' power). For [_expr].
  _Term _congruence(_Term a) {
    final b = _expr(50);
    _skip();
    final String relation;
    if (s.startsWith('[MOD', _i)) {
      relation = 'Nat.ModEq';
      _i += 4;
    } else if (s.startsWith('[ZMOD', _i)) {
      relation = 'Int.ModEq';
      _i += 5;
    } else {
      throw const _Unsupported('`≡` without `[MOD n]`');
    }
    final n = _expr(0);
    _expect(']');
    return _AppTerm(_Name(relation), [n, a, b]);
  }

  /// Whether an application argument starts at the cursor.
  bool _atArgument() {
    _skip();
    if (_i >= s.length) return false;
    final c = s[_i];
    if ('(⟨'.contains(c) || RegExp(r'\d').hasMatch(c)) return true;
    if (s.startsWith('?_', _i)) return true;
    final m = _ident.matchAsPrefix(s, _i);
    if (m == null) return false;
    // A binder or `by` takes the rest as the last argument; other
    // keywords end the application.
    return !const {'with', 'at', 'using', 'then', 'else'}.contains(m[0]);
  }

  _Term _application() {
    final head = _atom();
    final args = <_Term>[];
    while (_atArgument()) {
      args.add(_atom());
    }
    return args.isEmpty ? head : _AppTerm(head, args);
  }

  /// `∀ x y, body`, `∃ x, body`, `fun x y => body`, after the keyword:
  /// names, an optional `: T`, then the body (as far right as it goes).
  _Term _binder(String kind) {
    final names = <String>[];
    _Term? type;
    var parenthesised = false;
    _skip();
    if (_i < s.length && s[_i] == '(') {
      // `fun (x : T) => …`
      parenthesised = true;
      _i++;
    }
    while (true) {
      _skip();
      final m = _ident.matchAsPrefix(s, _i);
      if (m == null) break;
      names.add(m[0]!);
      _i = m.end;
    }
    if (names.isEmpty) throw _Unsupported('a `$kind` without binders');
    _skip();
    if (_i < s.length && s[_i] == ':' && !s.startsWith(':=', _i)) {
      _i++;
      type = _expr(0);
    }
    // A bounded binder (since 0.44.0), as Lean's binder predicates expand
    // it: `∀ x ∈ s, p` is `∀ x, x ∈ s → p`, `∃ x ∈ s, p` is `∃ x, x ∈ s ∧
    // p`, each name in turn (`∀ x y ∈ s` bounds both).
    if (kind != 'fun' &&
        !parenthesised &&
        type == null &&
        s.startsWith('∈', _i)) {
      _i++;
      final set = _expr(0);
      _skip();
      if (!s.startsWith(',', _i)) {
        throw const _Unsupported('expected `,` after a bounded binder');
      }
      _i++;
      var body = _expr(0);
      for (final name in names.reversed) {
        final bound = _BinTerm('∈', _Name(name), set);
        body = _BinderTerm(
          kind,
          [name],
          null,
          _BinTerm(kind == '∀' ? '→' : '∧', bound, body),
        );
      }
      return body;
    }
    if (parenthesised) _expect(')');
    _skip();
    final separator = kind == 'fun' ? '=>' : ',';
    if (kind == 'fun' && s.startsWith('↦', _i)) {
      _i++;
    } else if (s.startsWith(separator, _i)) {
      _i += separator.length;
    } else {
      throw _Unsupported('expected `$separator` after the binders');
    }
    return _BinderTerm(kind, names, type, _expr(0));
  }

  static final _ident = RegExp(r"[A-Za-z_À-ɏͰ-Ͽ][\w'.!?₀-₉Ͱ-Ͽ]*");

  _Term _atom() {
    _skip();
    if (_i >= s.length) throw const _Unsupported('a missing term');
    final c = s[_i];
    // The number types by their symbols, as Mathlib's notation names them.
    final numberType = const {'ℕ': 'Nat', 'ℤ': 'Int', 'ℝ': 'Real'}[c];
    if (numberType != null) {
      _i++;
      return _Name(numberType);
    }
    // `|t|`: the closing bar ends the inner term (no operator spells `|`).
    if (c == '|') {
      _i++;
      final inner = _expr(0);
      _expect('|');
      return _AbsTerm(inner);
    }
    if (c == '(') {
      _i++;
      _Term t = _expr(0);
      _skip();
      // `(t : T)`: a type ascription.
      if (_i < s.length && s[_i] == ':' && !s.startsWith(':=', _i)) {
        _i++;
        t = _AscriptionTerm(t, _expr(0));
      }
      _expect(')');
      // `(t).f.g`, `(t).2`: dot notation on the parenthesised term.
      while (_i < s.length && s[_i] == '.') {
        final m =
            _ident.matchAsPrefix(s, _i + 1) ??
            RegExp(r'\d+').matchAsPrefix(s, _i + 1);
        if (m == null) break;
        var field = m[0]!;
        if (field.endsWith('.')) field = field.substring(0, field.length - 1);
        for (final part in field.split('.')) {
          t = _FieldTerm(t, part);
        }
        _i = _i + 1 + field.length;
      }
      return t;
    }
    if (c == '⟨') {
      _i++;
      final items = <_Term>[_expr(0)];
      _skip();
      while (_i < s.length && s[_i] == ',') {
        _i++;
        items.add(_expr(0));
        _skip();
      }
      _expect('⟩');
      return _Anonymous(items);
    }
    if (c == '∀' || c == '∃' || c == 'λ') {
      _i++;
      return _binder(c == 'λ' ? 'fun' : c);
    }
    // `∏ x ∈ s, body`: Mathlib's big operators, the body at their
    // precedence (67: `∏ r ∈ s, r ≡ …` ends the body before `≡`).
    if (c == '∏' || c == '∑') {
      _i++;
      _skip();
      final m = _ident.matchAsPrefix(s, _i);
      if (m == null) throw const _Unsupported('a big operator without a name');
      _i = m.end;
      _skip();
      if (!s.startsWith('∈', _i)) {
        throw const _Unsupported('a big operator over no finite set');
      }
      _i++;
      final set = _expr(0);
      _expect(',');
      return _BigOpTerm(
        c == '∏' ? 'Finset.prod' : 'Finset.sum',
        m[0]!,
        set,
        _expr(66),
      );
    }
    if (s.startsWith('?_', _i)) {
      _i += 2;
      return const _GoalHole();
    }
    // `@f`: every argument explicit (kept on the name, for [_Run]).
    if (c == '@') {
      _i++;
      final inner = _atom();
      if (inner is! _Name) throw const _Unsupported('`@` on a non-name');
      return _Name('@${inner.name}');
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
    if (word == 'fun') return _binder('fun');
    if (const {'show', 'have', 'let', 'match', 'if'}.contains(word)) {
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

  /// The names of the free variables in [e] (each a metavariable, marked
  /// `?`, or a local), for [NativeTactics.prove]'s message.
  List<String> freeNames(Expr e) {
    final out = <String>{};
    final seen = <Expr>{};
    void go(Expr x) {
      if (!x.hasFVar || !seen.add(x)) return;
      switch (x) {
        case FVar():
          out.add('${_isMeta(x) ? '?' : ''}${tc.localOf(x).name}');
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
    return [...out];
  }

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
    // Tactics run out with goals left: those (as the tactics left them,
    // `simp only` having rewritten one) go to the prover.
    if (ts.isEmpty) return _fallback(goals);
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

  /// The native prover on each of [goals] (the tactics left for them are
  /// dropped; a goal a sibling solved is closed by its assignment), or
  /// null. A tactic block's last resort.
  List<Expr>? _fallback(List<_Goal> goals) {
    if (!tactics.fallback) return null;
    // With the premises unified first, then (that failing, its assignments
    // undone) as before 0.35.0: in order, each to the prover.
    final saved = _saveMetas();
    final unifying = _fallbackOnce(goals, unifyFirst: true);
    if (unifying != null) return unifying;
    _restoreMetas(saved);
    final plain = _fallbackOnce(goals, unifyFirst: false);
    if (plain == null) _restoreMetas(saved);
    return plain;
  }

  /// The heads of a comparison goal: [_fallbackOnce] unifies these last,
  /// as `?d > 0` matches any positive hypothesis, and a premise of another
  /// head (`HasDerivative(g, ?d, a)`) fixes `?d` by what it is about.
  static const _comparisonHeads = {
    'LT.lt',
    'LE.le',
    'GT.gt',
    'GE.ge',
    'Eq',
    'Ne',
  };

  /// [_fallback]'s one attempt. With [unifyFirst], first the goals whose
  /// type mentions an open metavariable (a premise `HasDerivative(g, ?d,
  /// a)` after `apply deriv_continuous`; not `?d : ℝ` itself), comparisons
  /// last: each unified with a hypothesis, the latest first, which assigns
  /// the metavariables (since 0.35.0). Without it, the prover takes the
  /// goals in order, and `?d : ℝ` first: it chose the first real at hand
  /// (`d₁`), and the premise then failed beside the `hg :
  /// HasDerivative(g, d₂, a)` that fixes it.
  List<Expr>? _fallbackOnce(List<_Goal> goals, {required bool unifyFirst}) {
    final unified = <int, Expr>{};
    bool isComparison(int i) {
      final (h, _) = appSpine(_subst(goals[i].type));
      return h is Const && _comparisonHeads.contains('${h.name}');
    }

    final candidates =
        [
          if (unifyFirst)
            for (final (i, g) in goals.indexed)
              if ((g.meta == null || _metasResolved[g.meta!.id] == null) &&
                  _hasMeta(_subst(g.type)))
                i,
        ]..sort((i, j) {
          final byKind = (isComparison(i) ? 1 : 0).compareTo(
            isComparison(j) ? 1 : 0,
          );
          return byKind != 0 ? byKind : i.compareTo(j);
        });
    for (final i in candidates) {
      final g = goals[i];
      final type = _subst(g.type);
      // An earlier unification may have closed its metavariables.
      if (!_hasMeta(type)) continue;
      for (final h in g.context.reversed) {
        final snapshot = _saveMetas();
        if (_unify(_subst(tc.localOf(h).type), type)) {
          unified[i] = h;
          break;
        }
        _restoreMetas(snapshot);
      }
    }
    final proofs = <Expr>[];
    for (final (i, g) in goals.indexed) {
      if (unified[i] case final h?) {
        proofs.add(h);
        continue;
      }
      if (g.meta != null && _metasResolved[g.meta!.id] != null) {
        proofs.add(_subst(g.meta!));
        continue;
      }
      final p = _finish(_Goal(g.context, _subst(g.type)));
      if (p == null) return null;
      proofs.add(p);
    }
    return proofs;
  }

  /// A proof of [g] by the native prover (its hypotheses as the
  /// statement's context), or null.
  Expr? _finish(_Goal g, [Set<FVar> split = const {}]) {
    // The same goal (statement and hypotheses) is asked again as the
    // fallback unwinds a block: answered once.
    final key = (g.type, [for (final h in g.context) h.id].join(','));
    if (_finishCache.containsKey(key)) return _finishCache[key];
    final proof = _finishUncached(g, split);
    _finishCache[key] = proof;
    return proof;
  }

  /// [_finish]'s answers in this run, by goal (its type and hypotheses):
  /// the prover is the costly part of a block, and a failing block asks
  /// for the same goals at each level of [_runAll] it unwinds through.
  final Map<(Expr, String), Expr?> _finishCache = {};

  /// How many times this run has called the prover ([_prove]).
  var _proverCalls = 0;

  /// The prover calls a run may make: past them, goals are left (to the
  /// prover at the top, or to Lean), so a failing block with many `≠`
  /// hypotheses (each split twice, three deep) cannot stall a build.
  static const _maxProverCalls = 48;

  /// The prover on [statement], counted against [_maxProverCalls]; null
  /// once they are spent. For [_finishDirect].
  Expr? _prove(Expr statement, {bool induction = false}) {
    if (_proverCalls >= _maxProverCalls) return null;
    _proverCalls++;
    return tactics.prover.prove(statement, induction: induction);
  }

  /// [_finish] without its cache.
  Expr? _finishUncached(_Goal g, Set<FVar> split) {
    final direct = _finishDirect(g) ?? _finishBySplitting(g, split);
    if (direct != null) return direct;
    // A goal `a ≠ b` (or `p → q`, `¬p`): its premise as a hypothesis, the
    // rest closed so (`m ≠ 1` from `m ≥ 2`: `m = 1` then contradiction).
    final pi = _asPi(g.type);
    if (pi == null || pi.body.hasLooseBVars) return null;
    final h = tc.mkLocal(_inaccessible(KName.parse('h')), pi.type);
    final body = _finish(_Goal([...g.context, h], pi.body), split);
    return body == null ? null : tc.lamOver([h], body);
  }

  /// [_finish] by a disequality: a hypothesis `a ≠ b` on ℕ (`¬ a = b`)
  /// split into `a < b` and `a > b` (`Nat.lt_or_gt_of_ne`), each case
  /// closed on its own, what `omega` does with `≠` and the linear closers
  /// cannot (`d ≤ m`, `d ≠ m` ⊢ `d < m`). At most three splits deep.
  Expr? _finishBySplitting(_Goal g, Set<FVar> split) {
    if (split.length >= 3) return null;
    for (final h in g.context) {
      if (split.contains(h)) continue;
      final type = tc.whnfCore(_subst(tc.localOf(h).type));
      var (head, xs) = appSpine(type);
      // `a ≠ b` (`Ne a b`, as ProofLang elaborates it) or `¬ (a = b)`.
      if (head is Const && '${head.name}' == 'Not' && xs.length == 1) {
        (head, xs) = appSpine(tc.whnfCore(xs.single));
        if (head is! Const || '${head.name}' != 'Eq' || xs.length != 3) {
          continue;
        }
      } else if (head is! Const || '${head.name}' != 'Ne' || xs.length != 3) {
        continue;
      }
      if (!_isNat(tc.whnf(xs[0]))) continue;
      final a = xs[1], b = xs[2];
      Expr lt(Expr x, Expr y) =>
          mkApp(_c('LT.lt', [Level.zero]), [_c('Nat'), _c('instLTNat'), x, y]);
      final l = tc.mkLocal(_inaccessible(KName.parse('h')), lt(a, b));
      final r = tc.mkLocal(
        _inaccessible(KName.parse('h')),
        mkApp(_c('GT.gt', [Level.zero]), [_c('Nat'), _c('instLTNat'), a, b]),
      );
      final more = {...split, h};
      final pl = _finish(_Goal([...g.context, l], g.type), more);
      if (pl == null) continue;
      final pr = _finish(_Goal([...g.context, r], g.type), more);
      if (pr == null) continue;
      return mkApp(_c('Or.elim'), [
        lt(a, b),
        mkApp(_c('GT.gt', [Level.zero]), [_c('Nat'), _c('instLTNat'), a, b]),
        g.type,
        mkApp(_c('Nat.lt_or_gt_of_ne'), [a, b, h]),
        tc.lamOver([l], pl),
        tc.lamOver([r], pr),
      ]);
    }
    return null;
  }

  /// [_finish] without case splits: the prover on the goal, then on `1 ≤
  /// 0` from contradictory hypotheses.
  Expr? _finishDirect(_Goal g) {
    final statement = tc.piOver(g.context, _betaHead(g.type));
    // Without induction first (cheaper), then with; each proof checked
    // here, since the prover returns some untyped (an induction on a
    // hypothesis of a structure type) and one bad goal must not sink the
    // whole block at the kernel.
    for (final induction in const [false, true]) {
      final proof = _prove(statement, induction: induction);
      if (proof != null && _checks(proof, statement)) {
        return mkApp(proof, g.context);
      }
    }
    // Contradictory hypotheses (`d > 0`, `d ≤ 0`: what `omega` closes any
    // goal with): `1 ≤ 0` from them, then `Nat.not_succ_le_zero`.
    if (g.context.isEmpty) return null;
    final absurd = mkApp(_c('LE.le', [Level.zero]), [
      _c('Nat'),
      _c('instLENat'),
      _natNumeral(BigInt.one),
      _natNumeral(BigInt.zero),
    ]);
    final absurdStatement = tc.piOver(g.context, absurd);
    final refuted = _prove(absurdStatement);
    if (refuted == null || !_checks(refuted, absurdStatement)) return null;
    return mkApp(_c('False.elim', [Level.zero]), [
      g.type,
      mkApp(_c('Nat.not_succ_le_zero'), [
        _natNumeral(BigInt.zero),
        mkApp(refuted, g.context),
      ]),
    ]);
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
      case _Unfold(:final names, :final hypotheses, :final goal):
        final constants = [
          for (final n in names)
            _constant(n) ?? (throw _Unsupported('unknown constant $n')),
        ];
        Expr unfoldAll(Expr e) {
          for (final c in constants) {
            e = _unfold(e, c);
          }
          return e;
        }

        // The hypotheses: each retyped in place, definitionally, as Lean
        // changes a local without replacing it (so the later hypotheses
        // and the goal that mention it still do). The proof is unchanged:
        // the kernel sees the types are equal. Logged in [_retypes], so a
        // rollback undoes it.
        final targets = t.everywhere
            ? g.context
            : [
                for (final n in hypotheses)
                  _local(n, g) ?? (throw _Unsupported('unfold: no $n')),
              ];
        for (final h in targets) {
          final type = _subst(tc.localOf(h).type);
          final unfolded = unfoldAll(type);
          if (unfolded == type) continue;
          _retypes.add((h, tc.localOf(h).type));
          tc.retypeLocal(h, unfolded);
        }
        final type = goal || t.everywhere ? unfoldAll(g.type) : g.type;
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
      case _FieldSimp(:final text):
        final cleared = _clearDenominator(g);
        if (cleared != null) return cleared;
        // Not a quotient equation: the prover, as for any finishing tactic.
        return _step(_Finish(text), g);
      case _PushCast():
        // Rounds of the rules until nothing changes: within a round, each
        // rule rewrites the instances of its first match only (`↑(a + 1)`,
        // then `↑(b + 1)` the next round), and a rule may expose work for
        // an earlier one (`↑(m * (n + 1))`). The goal stays open even when
        // its sides become the same: Lean's `push_cast` leaves `↑k + 1 =
        // ↑k + 1` too (checked against Lean 4.36.0 and Mathlib), for the
        // tactic after it.
        var goal = g;
        Expr Function(Expr) wrap = (p) => p;
        final rewrite = _Rewrite([
          for (final r in _PushCast.rules) (_Name(r), false),
        ], rfl: false);
        for (var round = 0; round < _PushCast.maxRounds; round++) {
          final _Split split;
          try {
            split = _rewriteTactic(goal, rewrite);
          } on _Unsupported {
            break; // Nothing (more) to move, or no ℝ helpers.
          }
          final (goals, build) = split;
          final outer = wrap;
          if (goals.isEmpty) {
            final closed = build(const []);
            return (const [], (_) => outer(closed));
          }
          goal = goals.single;
          wrap = (p) => outer(build([p]));
        }
        final done = wrap;
        return ([goal], (ps) => done(ps.single));
      case _Assumption():
        for (final h in g.context.reversed) {
          if (_defEq(_subst(tc.localOf(h).type), g.type)) {
            return (const [], (_) => h);
          }
        }
        throw const _Unsupported('no hypothesis matches');
      case _Induction():
        return _induction(t, g);
      case _Cases(:final text) when text != null && !_onProjectType(t, g):
        return _step(_Finish(text), g);
      // A bare `cases x` or a `match` (since 0.55.0) that `cases` declines
      // goes to the prover as a whole, as it did before.
      case _Cases(:final text?):
        try {
          return _cases(t, g);
        } on _Unsupported {
          return _step(_Finish(text), g);
        }
      case _Cases():
        return _cases(t, g);
      case _MatchNat():
        return _matchNat(t, g);
      case _RCases(:final patterns, :final term):
        if (term != null) {
          return _destruct(g, _elaborateClosed(term, g, null), patterns.single);
        }
        return _rintro(g, patterns);
      case _Have(:final name, :final type, :final value, :final block):
        return _have(g, name, type, value, block);
      case _Show(:final type):
        final t = _proposition(type, g);
        // Up to unification, which ends in definitional equality once no
        // metavariable is left ([_unifyCore]): `show 0 * 0 < 2` for `0 ∈
        // Below2`, through the definition and set-builder membership, as
        // Lean's `show` does. The proof of `t` is one of the goal by
        // conversion; the kernel checks it so.
        if (!_unify(t, g.type)) throw const _Unsupported('show: another goal');
        return ([_Goal(g.context, _subst(t))], (ps) => ps.single);
      case _SetTactic(:final name, :final type, :final value, :final equation):
        final expected = type == null ? null : _elaborate(type, g, null);
        final e = _subst(_elaborate(value, g, expected));
        if (_hasMeta(e)) throw const _Unsupported('set: an unsolved term');
        final alpha = _subst(_inferType(e));
        final sort = tc.whnf(tc.infer(alpha));
        if (sort is! Sort) {
          throw const _Unsupported('set: a term without a type');
        }
        final x = tc.mkLocal(KName.parse(name), alpha);
        final h = tc.mkLocal(
          equation == null
              ? _inaccessible(KName.parse('h'))
              : KName.parse(equation),
          mkApp(_c('Eq', [sort.level]), [alpha, x, e]),
        );
        final target = instantiate1(_abstractTerm(g.type, e), x);
        return (
          [
            _Goal([...g.context, x, h], target),
          ],
          (ps) => mkApp(tc.lamOver([x, h], ps.single), [
            e,
            mkApp(_c('Eq.refl', [sort.level]), [alpha, e]),
          ]),
        );
      case _ChangeAt(:final type, :final name):
        final h = _local(name, g) ?? (throw _Unsupported('change: no $name'));
        final current = _subst(tc.localOf(h).type);
        final t = _proposition(type, g);
        // Up to unification, definitional equality included ([_unifyCore]).
        if (!_unify(t, current)) {
          throw const _Unsupported('change: another type');
        }
        // Retyped in place, logged in [_retypes] for a rollback; the
        // proofs that use it are unchanged, the kernel seeing the types
        // are equal.
        _retypes.add((h, tc.localOf(h).type));
        tc.retypeLocal(h, _subst(t));
        return ([g], (ps) => ps.single);
      case _Refine(:final term):
        return _refine(g, term);
      case _Focus(:final tactics):
        // The first goal, closed by its own block (and nothing else).
        final proofs = _runAll([g], tactics);
        if (proofs == null) throw const _Unsupported('a `·` block not closed');
        return (const [], (_) => proofs.single);
      case _Subst(:final name):
        return _substTactic(g, name);
      case _ByCases(:final name, :final proposition):
        final p = _proposition(proposition, g);
        final yes = tc.mkLocal(KName.parse(name), p);
        final no = tc.mkLocal(KName.parse(name), App(_c('Not'), p));
        return (
          [
            _Goal([...g.context, yes], g.type),
            _Goal([...g.context, no], g.type),
          ],
          (ps) => mkApp(_c('Classical.byCases'), [
            p,
            g.type,
            tc.lamOver([yes], ps[0]),
            tc.lamOver([no], ps[1]),
          ]),
        );
      case _Rewrite():
        return _rewriteTactic(g, t);
      case _Conv(:final right, :final rewrite):
        return _conv(g, right, rewrite);
      case _Calc(:final steps):
        return _calcTactic(g, steps);
      case _Finish():
        // The prover is the finishing tactics' engine: off with the
        // fallback.
        if (!tactics.fallback) throw _Unsupported('`${t.text}`');
        // The hints as hypotheses (`have`), each one that elaborates.
        final hinted = <(FVar, Expr)>[];
        for (final hint in t.hints) {
          // A hint that fails part-way must leave nothing behind (assigned
          // metavariables, postponed `by`s, retyped binders): the next
          // hints and the prover run on the state before it.
          final saved = _saveMetas();
          try {
            final proof = _elaborateClosed(hint, g, null);
            final h = tc.mkLocal(
              _inaccessible(KName.parse('hint')),
              _subst(_inferType(proof)),
            );
            hinted.add((h, proof));
          } on _Unsupported {
            _restoreMetas(saved);
          }
        }
        final p = _finish(
          _Goal([...g.context, for (final (h, _) in hinted) h], g.type),
        );
        if (p == null) throw _Unsupported('`${t.text}` not closed natively');
        var proof = p;
        for (final (h, value) in hinted.reversed) {
          proof = App(tc.lamOver([h], proof), value);
        }
        return (const [], (_) => proof);
    }
  }

  // -------------------------------------------------------------------
  // Tactics

  /// [_FieldSimp]'s step on [g], or null when it is no quotient equation
  /// over ℝ with a hypothesis `d ≠ 0` for its denominator: `n / d = r`
  /// left as `n = r * d` (`div_eq_of_eq_mul'`), `r = n / d` as `r * d = n`
  /// (`eq_div_of_mul_eq'`). The new goal is read off the helper's own
  /// premise, so it is stated with ℝ's instances as the snapshot has them.
  (List<_Goal>, Expr Function(List<Expr>))? _clearDenominator(_Goal g) {
    final (eq, sides) = appSpine(tc.whnfCore(g.type));
    if (eq is! Const || '${eq.name}' != 'Eq' || sides.length != 3) return null;
    final type = sides[0];
    if (type is! Const || '${type.name}' != 'Real') return null;
    // `n / d` at ℝ: its numerator and denominator.
    (Expr, Expr)? quotient(Expr e) {
      final (div, xs) = appSpine(e);
      if (div is! Const || '${div.name}' != 'HDiv.hDiv' || xs.length != 6) {
        return null;
      }
      return (xs[4], xs[5]);
    }

    for (final (helper, side, other) in [
      ('div_eq_of_eq_mul\'', sides[1], sides[2]),
      ('eq_div_of_mul_eq\'', sides[2], sides[1]),
    ]) {
      final q = quotient(side);
      if (q == null) continue;
      final (n, d) = q;
      final lemma = _c('ProofLang.Native.Real.$helper');
      if (tc.env[KName.parse('ProofLang.Native.Real.$helper')] == null) {
        return null;
      }
      final partial = mkApp(lemma, [n, d, other]);
      final hdPi = _asPi(tc.whnf(tc.infer(partial, inferOnly: true)));
      if (hdPi == null) return null;
      // `d ≠ 0` from the context, as Lean's discharger finds it.
      FVar? hd;
      for (final h in g.context.reversed) {
        if (_defEq(_subst(tc.localOf(h).type), hdPi.type)) {
          hd = h;
          break;
        }
      }
      if (hd == null) continue;
      final withHd = App(partial, hd);
      final goalPi = _asPi(tc.whnf(tc.infer(withHd, inferOnly: true)));
      if (goalPi == null) return null;
      final cleared = _Goal(g.context, goalPi.type);
      return ([cleared], (ps) => App(withHd, ps.single));
    }
    return null;
  }

  /// `apply t`: [t]'s conclusion unified with the goal after as few
  /// explicit premises as needed; the premises left unassigned become the
  /// new goals.
  (List<_Goal>, Expr Function(List<Expr>)) _apply(_Term term, _Goal g) {
    final saved = _saveMetas();
    var f = _elaborate(term, g, null);
    var type = _inferType(_subst(f));
    final premises = <FVar>[];
    for (var k = 0; k < 16; k++) {
      final snapshot = _saveMetas();
      if (_unify(type, g.type)) {
        // `apply f (by tac)`: the postponed blocks, their types now known.
        _runPostponed();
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

  /// `have name : type := value` (or `:= by` [block]): [value] elaborated
  /// at [type] (or [type] inferred from it), then the goal with `name` as
  /// a hypothesis, the proof a β-redex `(λ name, rest) value`.
  _Split _have(
    _Goal g,
    String name,
    _Term? type,
    _Term? value,
    List<_Tactic>? block,
  ) {
    var t = type == null ? null : _proposition(type, g);
    final Expr proof;
    if (block != null) {
      if (t == null) throw const _Unsupported('`have … := by` without a type');
      // The stated type complete before a block proves it: its pending
      // instances (a `∏`'s `CommMonoid ℕ`) synthesized, its solved
      // metavariables substituted; the local gets that type. (A term
      // value may still fill its holes: `have h : _ ∣ n := dvd_refl n`.)
      _runPostponed();
      t = _subst(t);
      if (_hasMeta(t) || _hasLevelMeta(t)) {
        throw const _Unsupported('have: a type with unsolved parts');
      }
      final proofs = _runAll([_Goal(g.context, t)], block);
      if (proofs == null) throw const _Unsupported('a `have` not closed');
      proof = proofs.single;
    } else {
      proof = _elaborateClosed(value!, g, t);
      // The stated type's holes are filled now, by the value's type.
      t = t == null ? _subst(_inferType(proof)) : _subst(t);
    }
    final h = tc.mkLocal(KName.parse(name), t);
    return (
      [
        _Goal([...g.context, h], g.type),
      ],
      (ps) => App(tc.lamOver([h], ps.single), proof),
    );
  }

  /// `refine t`: [term] at the goal, its `?_` holes the new goals (in
  /// order; a hole another solves is closed already).
  _Split _refine(_Goal g, _Term term) {
    // A `refine` inside this one's term (in a `by` it runs) has holes and a
    // base of its own: the outer ones come back after it.
    final outerHoles = [..._goalHoles];
    final outerBase = _goalHoleBase;
    _goalHoles.clear();
    _goalHoleBase = g.context;
    final Expr e;
    final List<({FVar meta, List<FVar> binders, List<FVar> context, Expr type})>
    holes;
    try {
      e = _elaborate(term, g, g.type);
      if (!_unify(_inferType(_subst(e)), g.type)) {
        throw const _Unsupported('refine: a term of another type');
      }
      _runPostponed();
      holes = [..._goalHoles];
    } finally {
      _goalHoleBase = outerBase;
      _goalHoles
        ..clear()
        ..addAll(outerHoles);
    }
    return (
      [
        for (final h in holes)
          h.binders.isEmpty
              ? _premiseGoal(g, h.meta)
              // Under binders (`fun n _ => ?_`): a goal in their context,
              // its type the hole's (`Π binders, T`) opened on them.
              : _Goal(h.context, _subst(h.type)),
      ],
      (ps) {
        for (var i = 0; i < holes.length; i++) {
          final h = holes[i];
          _metasResolved[h.meta.id] ??= h.binders.isEmpty
              ? ps[i]
              : tc.lamOver(h.binders, ps[i]);
        }
        return _subst(e);
      },
    );
  }

  /// `subst h`: [name] an equation `x = e` (or `e = x`), or a variable some
  /// hypothesis equates; substituted as the `rfl` pattern does.
  _Split _substTactic(_Goal g, String name) {
    final local = _local(name, g);
    if (local == null) throw _Unsupported('subst: no $name');
    final type = _subst(tc.localOf(local).type);
    final (head, _) = appSpine(tc.whnfCore(type));
    if (head is Const && '${head.name}' == 'Eq') {
      final (goal, build) = _substitute(g, local, type);
      return ([goal], (ps) => build(ps.single));
    }
    // A variable: the latest equation with it on one side.
    for (final h in g.context.reversed) {
      final ht = _subst(tc.localOf(h).type);
      final (eq, xs) = appSpine(tc.whnfCore(ht));
      if (eq is Const &&
          '${eq.name}' == 'Eq' &&
          xs.length == 3 &&
          (xs[1] == local || xs[2] == local)) {
        final (goal, build) = _substitute(g, h, ht);
        return ([goal], (ps) => build(ps.single));
      }
    }
    throw _Unsupported('subst: no equation for $name');
  }

  /// `rw [rules] at locations` (and `rwa`, and `simp only`, see
  /// [_Rewrite]): each location rewritten by each rule in turn, then the
  /// goal closed by `rfl` when it can be (as `rw` does), or by an
  /// assumption (`rwa`).
  _Split _rewriteTactic(_Goal g, _Rewrite t) {
    final outerStrict = _strictRewriteResolved;
    final outerSimp = _simpRewriteResolved;
    _strictRewriteResolved = t.strict;
    _simpRewriteResolved = t.simp;
    try {
      return _rewriteTacticWithin(g, t);
    } finally {
      _strictRewriteResolved = outerStrict;
      _simpRewriteResolved = outerSimp;
    }
  }

  /// Whether the rewrite running matches its rules syntactically
  /// ([_Rewrite.strict]): read by [_rewriteOnceAs]'s matching, set by
  /// [_rewriteTactic] for the rewrite's duration.
  bool _strictRewriteResolved = false;

  /// Whether the rewrite running is `simp only`'s (or `push_neg`'s,
  /// [_Rewrite.simp]), which rewrites under binders by congruence
  /// ([_rewriteUnderBinder]); `rw` does not, as Lean's cannot abstract an
  /// instance mentioning a bound variable. Set by [_rewriteTactic].
  bool _simpRewriteResolved = false;

  /// [_rewriteTactic]'s work, [_strictRewriteResolved] and
  /// [_simpRewriteResolved] set.
  _Split _rewriteTacticWithin(_Goal g, _Rewrite t) {
    var goal = g;
    final hypothesisProofs = <Expr Function(Expr)>[];
    for (final name in t.hypotheses) {
      final h = _local(name, goal);
      if (h == null) throw _Unsupported('rw: no hypothesis $name');
      var type = _subst(tc.localOf(h).type);
      Expr proof = h;
      var changed = false;
      for (var i = 0; i < t.rules.length; i++) {
        final r = _rewriteBy(t, i, type, goal);
        if (r == null) continue;
        final (next, congr) = r;
        if (congr != null) {
          proof = mkApp(_c('Eq.mp', [Level.zero]), [type, next, congr, proof]);
        }
        type = next;
        changed = true;
      }
      if (!changed) throw _Unsupported('rw: nothing to rewrite in $name');
      final h2 = tc.mkLocal(KName.parse(name), type);
      goal = _Goal([for (final x in goal.context) x == h ? h2 : x], goal.type);
      final value = proof;
      hypothesisProofs.add((q) => App(tc.lamOver([h2], q), value));
    }
    var target = goal.type;
    final congruences = <(Expr, Expr, Expr)>[];
    if (t.goal) {
      var changed = false;
      for (var i = 0; i < t.rules.length; i++) {
        final r = _rewriteBy(t, i, target, goal);
        if (r == null) continue;
        final (next, congr) = r;
        if (congr != null) congruences.add((target, next, congr));
        target = next;
        changed = true;
      }
      if (!changed && t.hypotheses.isEmpty) {
        throw const _Unsupported('rw: nothing to rewrite in the goal');
      }
    }
    // The goal's proof, back through each rewrite (`Eq.mpr`), then the
    // rewritten hypotheses' β-redexes around it.
    Expr finish(Expr q) {
      for (final (before, after, congr) in congruences.reversed) {
        q = mkApp(_c('Eq.mpr', [Level.zero]), [before, after, congr, q]);
      }
      for (final b in hypothesisProofs.reversed) {
        q = b(q);
      }
      return q;
    }

    final rewritten = _Goal(goal.context, target);
    // `rw` closes the goal by `rfl` when it can; `rwa` by an assumption;
    // `simp only` also on `True`.
    // `simp only` closes up to definitional unfolding (its normal forms
    // make `p ≥ 2` and `2 ≤ p` one), `rw` only syntactically.
    final closed =
        (t.rfl ? _closeBySyntacticRfl(rewritten) : null) ??
        // (Not `push_neg`'s: it closes only a goal it made `True`.)
        (t.simp && !t.strict ? _closeByRfl(rewritten) : null) ??
        (t.simp ? _closeTrue(rewritten) : null) ??
        (t.assumption ? _closeByAssumption(rewritten) : null);
    if (closed != null) return (const [], (_) => finish(closed));
    if (t.assumption) throw const _Unsupported('rwa: no assumption closes it');
    return ([rewritten], (ps) => finish(ps.single));
  }

  /// Lean's `calc` on [g]: each step's relation elaborated (`_` the
  /// previous right side) and proved, by its term or block, the steps
  /// chained ([_calcTrans]), and the chain's relation unified with the
  /// goal. For [_step].
  _Split _calcTactic(_Goal g, List<(_Term, _Term?, List<_Tactic>?)> steps) {
    Expr? proof, relation;
    for (final (term, proofTerm, block) in steps) {
      final stated = relation == null
          ? term
          : _fillHole(term, _ExprTerm(appSpine(relation).$2.last));
      final p = _subst(_proposition(stated, g));
      final Expr q;
      if (proofTerm != null) {
        q = _elaborateClosed(proofTerm, g, p);
      } else {
        final ps = _runAll([_Goal(g.context, p)], block!);
        if (ps == null) throw const _Unsupported('calc: a step not closed');
        q = ps.single;
      }
      if (proof == null || relation == null) {
        (proof, relation) = (q, p);
      } else {
        (proof, relation) = _calcTrans(g, proof, relation, q, p);
      }
    }
    if (proof == null || !_unify(relation!, g.type)) {
      throw const _Unsupported('calc: a relation other than the goal');
    }
    final result = proof;
    return (const [], (_) => _subst(result));
  }

  /// [t] with its first `_` (leftmost, outermost first) replaced by
  /// [value]. For [_calcTactic]'s steps after the first.
  static _Term _fillHole(_Term t, _Term value) {
    var done = false;
    _Term go(_Term x) {
      if (done) return x;
      switch (x) {
        case _Hole():
          done = true;
          return value;
        case _BinTerm(:final op, :final left, :final right):
          final l = go(left);
          return _BinTerm(op, l, go(right));
        case _AppTerm(:final fn, :final args):
          final f = go(fn);
          return _AppTerm(f, [for (final a in args) go(a)]);
        default:
          return x;
      }
    }

    return go(t);
  }

  /// Two `calc` steps chained: [p1] proving [r1] (`R a b`) and [p2]
  /// proving [r2] (`S b c`) give a proof of `a … c` and that relation. An
  /// equation on either side substitutes (`Eq.subst`, as Lean's `Trans`
  /// instances for `=` do); two relations take their transitivity lemma.
  /// For [_calcTactic].
  (Expr, Expr) _calcTrans(_Goal g, Expr p1, Expr r1, Expr p2, Expr r2) {
    final (h1, a1) = appSpine(r1);
    final (h2, a2) = appSpine(r2);
    String nameOf(Expr h) => h is Const ? '${h.name}' : '';
    bool isEq(Expr h, List<Expr> a) => nameOf(h) == 'Eq' && a.length == 3;
    if (a1.length < 2 || a2.length < 2) {
      throw const _Unsupported('calc: a step that is not a relation');
    }
    // The chain's joint: this step starts where the last one ended (`_`
    // need not be the whole left side: `_ + 0 = c` does not continue
    // `a = b`).
    if (!_unify(a1.last, a2[a2.length - 2])) {
      throw const _Unsupported('calc: a step that does not continue the chain');
    }
    if (isEq(h2, a2)) {
      // `R a b` and `b = c`: `Eq.subst (motive := λ x, R a x) h₂ h₁`.
      final prefix = mkApp(h1, a1.sublist(0, a1.length - 1));
      final motive = Lam(
        KName.parse('x'),
        a2[0],
        App(liftLooseBVars(prefix, 1), BVar(0)),
      );
      final q = mkApp(Const(KName.parse('Eq.subst'), (h2 as Const).levels), [
        a2[0],
        motive,
        a2[1],
        a2[2],
        p2,
        p1,
      ]);
      return (q, App(prefix, a2[2]));
    }
    if (isEq(h1, a1)) {
      // `a = b` and `S b c`: `Eq.subst (motive := λ x, S x c) h₁.symm h₂`.
      final c = a2.last;
      final prefix = mkApp(h2, a2.sublist(0, a2.length - 2));
      final levels = (h1 as Const).levels;
      final motive = Lam(
        KName.parse('x'),
        a1[0],
        mkApp(liftLooseBVars(prefix, 1), [BVar(0), liftLooseBVars(c, 1)]),
      );
      final symm = mkApp(Const(KName.parse('Eq.symm'), levels), [
        a1[0],
        a1[1],
        a1[2],
        p1,
      ]);
      final q = mkApp(Const(KName.parse('Eq.subst'), levels), [
        a1[0],
        motive,
        a1[2],
        a1[1],
        symm,
        p2,
      ]);
      return (q, mkApp(prefix, [a1[1], c]));
    }
    final lemmas = switch ((nameOf(h1), nameOf(h2))) {
      ('Iff', 'Iff') => ['Iff.trans'],
      ('Nat.ModEq', 'Nat.ModEq') => ['Nat.ModEq.trans'],
      ('Int.ModEq', 'Int.ModEq') => ['Int.ModEq.trans'],
      ('LE.le', 'LE.le') => ['Nat.le_trans', 'le_trans'],
      ('LT.lt', 'LT.lt') => ['Nat.lt_trans', 'lt_trans'],
      ('LE.le', 'LT.lt') => ['Nat.lt_of_le_of_lt', 'lt_of_le_of_lt'],
      ('LT.lt', 'LE.le') => ['Nat.lt_of_lt_of_le', 'lt_of_lt_of_le'],
      ('Dvd.dvd', 'Dvd.dvd') => ['Nat.dvd_trans', 'dvd_trans'],
      _ => const <String>[],
    };
    for (final lemma in lemmas) {
      final saved = _saveMetas();
      try {
        final q = _application(
          _Name(lemma),
          [_ExprTerm(p1), _ExprTerm(p2)],
          g,
          null,
        );
        return (q, _subst(_inferType(_subst(q))));
      } on _Unsupported {
        _restoreMetas(saved);
      }
    }
    throw const _Unsupported('calc: no transitivity for these relations');
  }

  /// The opaque local standing for the side a running [_conv] keeps,
  /// which [_rewriteOnce] never takes as an occurrence; null otherwise.
  FVar? _convKept;

  /// `conv_lhs`/`conv_rhs => rw […]` on [g], an equation `l = r`: the side
  /// kept ([right]: `l`) is hidden behind an opaque local while [rewrite]
  /// runs, so no occurrence in it is rewritten, then put back in the new
  /// goal and the proof. As `conv` does, the result closes by `rfl` when
  /// its sides are the same. For [_step].
  _Split _conv(_Goal g, bool right, _Rewrite rewrite) {
    final (head, xs) = appSpine(tc.whnfCore(_subst(g.type)));
    if (head is! Const || '${head.name}' != 'Eq' || xs.length != 3) {
      throw const _Unsupported('conv: not an equation');
    }
    final kept = right ? xs[1] : xs[2];
    final hidden = tc.mkLocal(KName.parse('conv'), xs[0]);
    Expr back(Expr e) => instantiate1(abstractFVars(e, [hidden]), kept);
    final sides = right ? [hidden, xs[2]] : [xs[1], hidden];
    final _Split rewritten;
    final saved = _convKept;
    _convKept = hidden;
    try {
      rewritten = _rewriteTactic(
        _Goal(g.context, mkApp(head, [xs[0], ...sides])),
        _Rewrite(rewrite.rules, rfl: false, names: rewrite.names),
      );
    } finally {
      _convKept = saved;
    }
    final (goals, build) = rewritten;
    final restored = [
      for (final h in goals)
        _Goal(h.context, back(_subst(h.type)), meta: h.meta),
    ];
    if (restored.length == 1) {
      final closed = _closeBySyntacticRfl(restored.single);
      if (closed != null) {
        return (const [], (_) => back(_subst(build([closed]))));
      }
    }
    return (restored, (ps) => back(_subst(build(ps))));
  }

  /// [target] rewritten by the [i]-th rule of [t]: the new target, and the
  /// proof `target = new` (null when the change is definitional: a
  /// definition `simp only` unfolds); null when the rule does not apply.
  /// `simp only` rewrites with a rule while it applies (a few times).
  (Expr, Expr?)? _rewriteBy(_Rewrite t, int i, Expr target, _Goal g) {
    final (term, reverse) = t.rules[i];
    // A definition's name unfolds it (`rw [Nat.ModEq]`, by its equation
    // lemma in Lean): a definitional change, so no proof.
    if (term is _Name && !reverse) {
      final c = _local(term.name, g) == null ? _constant(term.name) : null;
      final d = c == null ? null : env[c];
      if (d is DefinitionDecl) {
        // β-reduced: a recursor step leaves redexes inside functions
        // (`lim(fun n ↦ (fun a ↦ Ord.rec … (f a)) n)`, a reflexive
        // field's hypothesis applied), which Lean's equation lemma does not
        // have.
        final unfolded = _refold(
          _betaAll(_reduceRecursors(_unfold(target, c!))),
          c,
          _applicationsOf(target, c),
        );
        return unfolded == target ? null : (unfolded, null);
      }
    }
    final saved = _saveMetas();
    try {
      var current = target;
      Expr? proof;
      final times = t.simp ? 8 : 1;
      for (var n = 0; n < times; n++) {
        final step = _rewriteOnce(current, term, reverse, g);
        if (step == null) break;
        final (next, congr) = step;
        proof = proof == null
            ? congr
            : mkApp(Const(KName.parse('Eq.trans'), [Level.zero.succ()]), [
                Sort(Level.zero),
                target,
                current,
                next,
                proof,
                congr,
              ]);
        current = next;
      }
      return proof == null ? null : (current, proof);
    } on _Unsupported {
      _restoreMetas(saved);
      return null;
    }
  }

  /// One rewrite of [target] by the equation (or `↔`, through `propext`)
  /// [term] states: its left side (right, [reverse]) matched against the
  /// first subterm it unifies with (outermost first), every occurrence of
  /// that instance abstracted into a motive, and `congrArg motive eq :
  /// target = target'`. Null when no subterm matches.
  (Expr, Expr)? _rewriteOnce(Expr target, _Term term, bool reverse, _Goal g) {
    // A rule naming several constants (Mathlib's `abs_lt`, whose instance
    // arguments match no ℝ goal, and its ℝ fact), bare or applied
    // (`abs_of_pos h`): each in turn, until one rewrites something.
    final (head, args) = switch (term) {
      _Name() => (term, const <_Term>[]),
      _AppTerm(:final _Name fn, :final args) => (fn, args),
      _ => (null, const <_Term>[]),
    };
    if (head != null &&
        !head.name.startsWith('@') &&
        _local(head.name, g) == null) {
      final all = _constants(head.name);
      if (all.length > 1) {
        // The last candidate's failure, reported when none rewrites (a
        // failing `by` in the rule's arguments, not "nothing to rewrite").
        _Unsupported? failure;
        for (final c in all) {
          final saved = _saveMetas();
          final rule = args.isEmpty ? _Name('$c') : _AppTerm(_Name('$c'), args);
          try {
            final step = _rewriteOnceAs(target, rule, reverse, g);
            if (step != null && step.$1 != target) return step;
          } on _Unsupported catch (e) {
            failure = e;
          }
          _restoreMetas(saved);
        }
        if (failure != null) throw failure;
        return null;
      }
    }
    return _rewriteOnceAs(target, term, reverse, g);
  }

  /// [_rewriteOnce] with [term] the one rule.
  (Expr, Expr)? _rewriteOnceAs(Expr target, _Term term, bool reverse, _Goal g) {
    var eq = _elaborate(term, g, null);
    var type = _subst(_inferType(_subst(eq)));
    // Arguments not given are metavariables (`rw [Nat.gcd_comm]`).
    while (true) {
      final t = _subst(type);
      if (t is! Pi) break;
      final m = _newMeta(t.type);
      eq = App(eq, m);
      type = instantiate1(t.body, m);
    }
    var (head, xs) = appSpine(tc.whnfCore(_subst(type)));
    Expr alpha, l, r;
    Level u;
    if (head is Const && '${head.name}' == 'Iff' && xs.length == 2) {
      // `propext : (a ↔ b) → a = b`.
      eq = mkApp(_c('propext'), [xs[0], xs[1], eq]);
      (alpha, l, r, u) = (Sort(Level.zero), xs[0], xs[1], Level.zero.succ());
    } else if (head is Const && '${head.name}' == 'Eq' && xs.length == 3) {
      (alpha, l, r, u) = (xs[0], xs[1], xs[2], head.levels.single);
    } else {
      throw const _Unsupported('rw: not an equation');
    }
    if (reverse) {
      eq = mkApp(Const(KName.parse('Eq.symm'), [u]), [alpha, l, r, eq]);
      (l, r) = (r, l);
    }
    // The first subterm (without loose variables) the left side unifies
    // with.
    Expr? instance;
    final seen = <Expr>{};
    // Keyed matching, as Lean's `kabstract`: a candidate has the pattern's
    // head (constant or variable) and number of arguments before any
    // unification, so `a` does not match `a + 0` (which only unfolds to
    // it).
    final (lHead, lArgs) = appSpine(_subst(l));
    bool keyed(Expr e) {
      final (h, xs) = appSpine(e);
      if (xs.length != lArgs.length) return false;
      return switch ((lHead, h)) {
        (Const(name: final a), Const(name: final b)) => identical(a, b),
        (FVar(), FVar()) => _isMeta(lHead) || lHead == h,
        _ => _isMeta(lHead),
      };
    }

    bool find(Expr e) {
      if (!seen.add(e)) return false;
      // The side a `conv` keeps is no candidate (a bare pattern `?n`
      // would match it first).
      if (e == _convKept) return false;
      // A subterm with loose variables is no instance itself, but closed
      // instances may sit inside it, under its binders too (`∀ m, n ≤ m →
      // f a = m`), as Lean's `kabstract` finds them.
      if (e.hasLooseBVars) {
        return switch (e) {
          App(:final fn, :final arg) => find(fn) || find(arg),
          Lam(:final type, :final body) ||
          Pi(:final type, :final body) => find(type) || find(body),
          _ => false,
        };
      }
      // (Depth 8: no definition unfolded, for a strict rewrite.)
      if (keyed(e) && _unify(l, e, _strictRewriteResolved ? 8 : 0)) {
        instance = _subst(e);
        return true;
      }
      return switch (e) {
        App(:final fn, :final arg) => find(fn) || find(arg),
        Lam(:final type, :final body) ||
        Pi(:final type, :final body) => find(type) || find(body),
        _ => false,
      };
    }

    if (!find(target) || instance == null) {
      // No closed instance: occurrences under binders (`∃ p, Prime p ∧ …`)
      // need the function itself rewritten; or (since 0.44.0) an instance
      // mentioning the bound variable, by congruence under the binder.
      final saved = _saveMetas();
      final function = _rewriteFunction(target, eq, l, r, alpha, u);
      if (function != null) return function;
      _restoreMetas(saved);
      return _simpRewriteResolved
          ? _rewriteUnderBinder(target, term, reverse, g, 0)
          : null;
    }
    // The subterm matched is what gets abstracted: the instantiated left
    // side may differ from it by β (a pattern `?p x` solved as `λ x, …`),
    // which the kernel accepts in `congrArg`'s type but `==` would not.
    // `rw [f (by tac)]`: the postponed blocks, now that matching fixed
    // their types.
    _runPostponed();
    final lhs = instance!, rhs = _betaAll(_subst(r));
    final proof = _subst(eq);
    if (_hasMeta(proof) || _hasLevelMeta(proof)) {
      throw const _Unsupported('rw: a rule with unsolved arguments');
    }
    final body = _abstractTerm(target, lhs);
    final next = instantiate1(body, rhs);
    // The rule's universe, read before matching, may have been a
    // metavariable the match solved (`mul_one.{?u}`).
    final level = _substLevel(u);
    if (_levelMentionsMeta(level)) {
      throw const _Unsupported('rw: a rule at an unsolved universe');
    }
    final congr = mkApp(
      Const(KName.parse('congrArg'), [level, Level.zero.succ()]),
      [
        _subst(alpha),
        Sort(Level.zero),
        lhs,
        rhs,
        Lam(KName.parse('x'), _subst(alpha), body),
        proof,
      ],
    );
    return (next, congr);
  }

  /// A rewrite of the proposition [target] by [term] inside a binder, the
  /// instance mentioning the bound variable (since 0.44.0): `∃ n, ¬ f n ≤
  /// 3` to `∃ n, 3 < f n` by `Nat.not_le`, as `simp` rewrites by
  /// congruence. The binder's body is opened at a fresh local `x` and
  /// rewritten ([_rewriteOnce], so deeper binders recurse), `body = body'`
  /// closed over `x` again: through `forall_congr` for `∀ x, body` (and an
  /// implication's conclusion), through `funext` then `congrArg` for a
  /// function applied to `λ x, body` (`Exists`, …), and through
  /// `congrArg` for another application's last argument (`¬ …`, `a ∧ …`).
  /// Null when nothing matches; [depth] bounds the descent at 8. For
  /// [_rewriteOnceAs], when no closed instance matches.
  (Expr, Expr)? _rewriteUnderBinder(
    Expr target,
    _Term term,
    bool reverse,
    _Goal g,
    int depth,
  ) {
    if (depth > 8) return null;
    Level sortOf(Expr t) {
      final s = tc.whnf(_inferType(t));
      if (s is! Sort) throw const _Unsupported('rw: a binder at a non-type');
      return s.level;
    }

    // `body` at a fresh local for the binder, rewritten: `(x, body', p)`
    // with `p : body = body'`, or null. The local is inaccessible, so a
    // rule named like the binder (`simp only [h]` under `∀ h`) still
    // names the hypothesis. A proposition only: [_rewriteOnceAs]'s motive
    // returns `Prop` (`λ n, a n + 0` is no candidate).
    (FVar, Expr, Expr)? open(KName name, Expr domain, Expr body) {
      final x = tc.mkLocal(_inaccessible(name), domain);
      final opened = instantiate1(body, x);
      if (!_isProp(opened)) return null;
      final saved = _saveMetas();
      final step = _rewriteOnce(
        opened,
        term,
        reverse,
        _Goal([...g.context, x], opened),
      );
      if (step == null || step.$1 == opened) {
        _restoreMetas(saved);
        return null;
      }
      return (x, step.$1, step.$2);
    }

    switch (target) {
      case Pi(:final name, :final type, :final body):
        // `∀ x, body`: `forall_congr (λ x, p) : (∀ x, body) = (∀ x, body')`.
        final opened = open(name, type, body);
        if (opened == null) return null;
        final (x, next, p) = opened;
        final level = sortOf(type);
        final before = Lam(name, type, body);
        final after = tc.lamOver([x], next);
        return (
          Pi(name, type, abstractFVars(next, [x])),
          mkApp(Const(KName.parse('forall_congr'), [level]), [
            type,
            before,
            after,
            tc.lamOver([x], p),
          ]),
        );
      case App():
        // `h a₁ … aₙ`: each argument in turn, the last first, that is a
        // `λ x, body` (`Exists`'s) or a proposition with a binder inside
        // (`¬ (∃ x, …)`, either side of `∧`, `∨`, `↔`), rewritten and put
        // back by `congrArg (λ y, h a₁ … y … aₙ)`. `congrArg.{u, v}`'s `β :
        // Sort v`: the level of the target's type (`Prop : Sort 1`).
        final targetType = _subst(_inferType(target));
        final targetLevel = sortOf(targetType);
        final (head, args) = appSpine(target);
        for (var i = args.length - 1; i >= 0; i--) {
          final arg = args[i];
          final argType = _subst(_inferType(arg));
          final step = arg is Lam
              ? _rewriteLambda(arg, open, sortOf)
              : _isProp(arg)
              ? _rewriteUnderBinder(arg, term, reverse, g, depth + 1)
              : null;
          if (step == null) continue;
          final (next, p) = step;
          final y = tc.mkLocal(_inaccessible(KName.parse('y')), argType);
          final motive = tc.lamOver(
            [y],
            mkApp(head, [
              for (var j = 0; j < args.length; j++) j == i ? y : args[j],
            ]),
          );
          return (
            mkApp(head, [
              for (var j = 0; j < args.length; j++) j == i ? next : args[j],
            ]),
            mkApp(
              Const(KName.parse('congrArg'), [sortOf(argType), targetLevel]),
              [argType, targetType, arg, next, motive, p],
            ),
          );
        }
        return null;
      default:
        return null;
    }
  }

  /// `λ x, body` with its proposition [open]ed and rewritten: `(λ x,
  /// body', funext (λ x, p))`, or null. For [_rewriteUnderBinder]'s
  /// application case (`Exists (λ x, …)`), with its `open` and `sortOf`.
  (Expr, Expr)? _rewriteLambda(
    Lam arg,
    (FVar, Expr, Expr)? Function(KName, Expr, Expr) open,
    Level Function(Expr) sortOf,
  ) {
    final opened = open(arg.name, arg.type, arg.body);
    if (opened == null) return null;
    final (x, next, p) = opened;
    final bodyType = _subst(_inferType(next));
    final after = tc.lamOver([x], next);
    return (
      after,
      mkApp(
        Const(KName.parse('funext'), [sortOf(arg.type), sortOf(bodyType)]),
        [
          arg.type,
          Lam(arg.name, arg.type, abstractFVars(bodyType, [x])),
          arg,
          after,
          tc.lamOver([x], p),
        ],
      ),
    );
  }

  /// Whether [e] is a proposition (its type `Prop`). For
  /// [_rewriteUnderBinder]: only propositions are opened and descended
  /// into, its proofs being of `Prop`-valued motives.
  bool _isProp(Expr e) {
    try {
      final type = tc.whnf(_subst(_inferType(e)));
      return type is Sort && Level.isEquiv(type.level, Level.zero);
    } on KernelError {
      return false;
    }
  }

  /// A rewrite of [target] by a rule `f x = r x` (or `↔`, turned to `=`
  /// by `propext` already: [eq] its proof at the metavariable `x`, [l] and
  /// [r] its sides, [alpha] their type) whose left side is a function `f`
  /// applied to exactly its quantified variable: `f` itself rewritten to
  /// `λ x, r x` by `funext`, so every occurrence `f t` changes, under
  /// binders too (`∃ p, Prime p ∧ …` by `prime_iff`), as `simp` rewrites
  /// there. Null when the rule has another shape, or `f` does not occur.
  (Expr, Expr)? _rewriteFunction(
    Expr target,
    Expr eq,
    Expr l,
    Expr r,
    Expr alpha,
    Level ruleLevel,
  ) {
    final u = _substLevel(ruleLevel);
    if (_levelMentionsMeta(u)) return null;
    final (f, xs) = appSpine(_subst(l));
    if (xs.length != 1 || !_isMeta(xs.single)) return null;
    final x = xs.single as FVar;
    if (_metasResolved[x.id] != null || _hasMeta(f)) return null;
    // `f` must occur, and the rule's proof depend on nothing else open.
    if (_abstractTerm(target, f) == target) return null;
    final domain = _subst(tc.localOf(x).type);
    final carrier = _subst(alpha);
    final rhs = _subst(r), proof = _subst(eq);
    final others =
        _hasMeta(tc.lamOver([x], proof)) || _hasMeta(tc.lamOver([x], rhs));
    if (others) return null;
    Level sortOf(Expr t) {
      final s = tc.whnf(_inferType(t));
      if (s is! Sort) throw const _Unsupported('rw: a rule at a non-type');
      return s.level;
    }

    final g = tc.lamOver([x], rhs);
    final fnType = Pi(KName.parse('x'), domain, carrier);
    // `funext.{u, v} {α} {β := λ _, carrier} {f} {g} (λ x, eq x) : f = g`.
    final funext = mkApp(Const(KName.parse('funext'), [sortOf(domain), u]), [
      domain,
      Lam(KName.parse('x'), domain, carrier),
      f,
      g,
      tc.lamOver([x], proof),
    ]);
    final body = _abstractTerm(target, f);
    final next = _betaAll(instantiate1(body, g));
    final congr = mkApp(
      Const(KName.parse('congrArg'), [sortOf(fnType), Level.zero.succ()]),
      [
        fnType,
        Sort(Level.zero),
        f,
        g,
        Lam(KName.parse('F'), fnType, body),
        funext,
      ],
    );
    return (next, congr);
  }

  /// [e] with every occurrence of [pattern] abstracted, for a rewrite's
  /// motive (see [_rewriteOnce]): [abstractOccurrences].
  static Expr _abstractTerm(Expr e, Expr pattern) =>
      abstractOccurrences(e, pattern);

  /// [e] with each recursor application whose major premise reduces to a
  /// constructor taken one step (`Nat.rec z s (k + 1)` → `s k (Nat.rec z s
  /// k)`): what a definition's equation lemma says, after `simp only`
  /// unfolds it.
  Expr _reduceRecursors(Expr e) {
    final (h, xs) = appSpine(e);
    if (h is Const && env[h.name] is RecursorDecl) {
      final reduced = tc.whnfCore(
        mkApp(h, [
          for (var i = 0; i < xs.length; i++)
            i == xs.length - 1 ? tc.whnf(xs[i]) : xs[i],
        ]),
      );
      if (reduced != e) return reduced;
    }
    return switch (e) {
      App(:final fn, :final arg) => App(
        _reduceRecursors(fn),
        _reduceRecursors(arg),
      ),
      Lam(:final name, :final type, :final body, :final info) => Lam(
        name,
        _reduceRecursors(type),
        _reduceRecursors(body),
        info,
      ),
      Pi(:final name, :final type, :final body, :final info) => Pi(
        name,
        _reduceRecursors(type),
        _reduceRecursors(body),
        info,
      ),
      _ => e,
    };
  }

  /// [e] with each application of the recursor that the definition [name]
  /// compiles to (`λ xs, T.rec … x`), at arguments that are its body's at
  /// some arguments `as`, folded back into `name as` (since 0.49.0). What
  /// [_reduceRecursors] leaves of a recursive call after a step
  /// (`length(cons(x, xs))` → `Vec.rec … xs + 1`) is then `length(xs) +
  /// 1`, as Lean's equation lemma states it, so a rewrite by an induction
  /// hypothesis (`rw [ih]`) finds it. Definitional (the folded term
  /// unfolds to the recursor application), so no proof. Inner
  /// applications first. For [_rewriteBy]'s definitions.
  ///
  /// A recursor application under a binder folds too (`lim(fun n ↦
  /// Ord.rec … (f n))` to `lim(fun n ↦ double(f(n)))`): its arguments may
  /// mention the binders around it. A parameter the body does not use
  /// (`len(c, v)` that ignores `c`) is not in the recursor application:
  /// it is the one every application in [known] (the arguments of [name]
  /// before unfolding) agrees on, else nothing folds.
  Expr _refold(Expr e, KName name, List<List<Expr>> known) {
    final d = env[name];
    if (d is! DefinitionDecl || d.levelParams.isNotEmpty) return e;
    // The body under the definition's n parameters.
    var body = d.value;
    var n = 0;
    while (body is Lam) {
      body = body.body;
      n++;
    }
    final (recHead, recArgs) = appSpine(body);
    if (recHead is! Const || env[recHead.name] is! RecursorDecl) return e;
    // Whether [pat] (under [k] binders of its own; a looser bound variable
    // i is parameter n - 1 - (i - k)) matches [x], parameters assigned in
    // [assigned]: at the recursor application's own level (k = 0) to any
    // term (its bound variables are the binders around the application),
    // under the pattern's binders to closed terms only.
    bool match(Expr pat, Expr x, int k, Map<int, Expr> assigned) {
      if (pat is BVar) {
        if (pat.index < k) return x is BVar && x.index == pat.index;
        if (k > 0 && x.hasLooseBVars) return false;
        final p = n - 1 - (pat.index - k);
        final seen = assigned[p];
        if (seen != null) return seen == x;
        assigned[p] = x;
        return true;
      }
      if (!pat.hasLooseBVars) return pat == x;
      return switch ((pat, x)) {
        (App(fn: final pf, arg: final pa), App(fn: final xf, arg: final xa)) =>
          match(pf, xf, k, assigned) && match(pa, xa, k, assigned),
        (
          Lam(type: final pt, body: final pb),
          Lam(type: final xt, body: final xb),
        ) ||
        (
          Pi(type: final pt, body: final pb),
          Pi(type: final xt, body: final xb),
        ) => match(pt, xt, k, assigned) && match(pb, xb, k + 1, assigned),
        _ => false,
      };
    }

    final cache = <Expr, Expr>{};
    Expr go(Expr x) {
      final hit = cache[x];
      if (hit != null) return hit;
      final Expr inner = switch (x) {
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
      var r = inner;
      final (h, xs) = appSpine(inner);
      if (h is Const &&
          identical(h.name, recHead.name) &&
          xs.length == recArgs.length) {
        final assigned = <int, Expr>{};
        var ok = true;
        for (var i = 0; ok && i < xs.length; i++) {
          ok = match(recArgs[i], xs[i], 0, assigned);
        }
        // The parameters the body does not use, from [known].
        for (var p = 0; ok && p < n; p++) {
          if (assigned.containsKey(p)) continue;
          final values = {for (final args in known) args[p]};
          ok = values.length == 1;
          if (ok) assigned[p] = values.single;
        }
        if (ok && assigned.length == n) {
          r = mkApp(Const(name, const []), [
            for (var p = 0; p < n; p++) assigned[p]!,
          ]);
        }
      }
      cache[x] = r;
      return r;
    }

    return go(e);
  }

  /// The argument lists of the closed, full applications of the definition
  /// [name] in [e] (as many arguments as its value has λs). For
  /// [_refold]'s parameters that the body does not use.
  List<List<Expr>> _applicationsOf(Expr e, KName name) {
    final d = env[name];
    if (d is! DefinitionDecl) return const [];
    var n = 0;
    for (var v = d.value; v is Lam; v = v.body) {
      n++;
    }
    final out = <List<Expr>>[];
    final seen = <Expr>{};
    void go(Expr x) {
      if (!seen.add(x)) return;
      final (h, xs) = appSpine(x);
      if (h is Const &&
          identical(h.name, name) &&
          xs.length == n &&
          !x.hasLooseBVars) {
        out.add(xs);
      }
      switch (x) {
        case App(:final fn, :final arg):
          go(fn);
          go(arg);
        case Lam(:final type, :final body) || Pi(:final type, :final body):
          go(type);
          go(body);
        default:
      }
    }

    go(e);
    return out;
  }

  /// A proof of [g] by `rfl` (bounded definitional equality), or null.
  /// For `simp only`'s closing step.
  Expr? _closeByRfl(_Goal g) {
    try {
      return _subst(_rfl(g));
    } on _Unsupported {
      return null;
    } on KernelError {
      return null;
    }
  }

  /// `Eq.refl`/`Iff.refl` when [g]'s two sides are the same term, or null:
  /// `rw`'s closing `rfl`, which Lean runs at reducible transparency, so
  /// it must not close what only unfolding shows (`b + 0 = b`: the next
  /// tactic is meant for that).
  Expr? _closeBySyntacticRfl(_Goal g) {
    final (h, xs) = appSpine(tc.whnfCore(g.type));
    if (h is! Const) return null;
    switch ('${h.name}') {
      case 'Eq' when xs.length == 3 && _subst(xs[1]) == _subst(xs[2]):
        return mkApp(Const(KName.parse('Eq.refl'), h.levels), [xs[0], xs[1]]);
      case 'Iff' when xs.length == 2 && _subst(xs[0]) == _subst(xs[1]):
        return App(_c('Iff.refl'), xs[0]);
    }
    return null;
  }

  /// `True.intro` when [g] is `True`. For `simp only`'s closing step.
  Expr? _closeTrue(_Goal g) {
    final t = tc.whnfCore(g.type);
    return t is Const && '${t.name}' == 'True' ? _c('True.intro') : null;
  }

  /// A hypothesis of [g] that is its goal, or null. For `rwa`.
  Expr? _closeByAssumption(_Goal g) {
    for (final h in g.context.reversed) {
      if (_defEq(_subst(tc.localOf(h).type), g.type)) return h;
    }
    return null;
  }

  /// `rintro p₁ … pₙ`: one binder per pattern, introduced (under the
  /// pattern's name, or inaccessibly) and destructured by it.
  _Split _rintro(_Goal g, List<_Pattern> patterns) {
    var acc = _one(g);
    for (final p in patterns) {
      acc = _andThen(acc, (goal) {
        final pi = _asPi(goal.type);
        if (pi == null) throw const _Unsupported('rintro: nothing to intro');
        final name = p is _PName ? KName.parse(p.name) : _inaccessible(pi.name);
        final x = tc.mkLocal(name, pi.type);
        final introduced = _Goal([
          ...goal.context,
          x,
        ], instantiate1(pi.body, x));
        final inner = p is _PName || p is _PHole
            ? _one(introduced)
            : _destruct(introduced, x, p);
        return _wrap(inner, (q) => tc.lamOver([x], q));
      });
    }
    return acc;
  }

  /// One goal, proved by its own proof: the start of a [_Split].
  static _Split _one(_Goal g) => ([g], (ps) => ps.single);

  /// [s] with its one proof (of the goal [s] was made for) passed through
  /// [f]: `intro`'s λ around a destructuring.
  static _Split _wrap(_Split s, Expr Function(Expr) f) {
    final (goals, build) = s;
    return (goals, (ps) => f(build(ps)));
  }

  /// [s], then [next] on each of its goals: the goals [next] leaves, in
  /// order, and their proofs assembled back through both. For sequences
  /// of destructurings ([_rintro], `⟨a, b⟩` on `∧`).
  static _Split _andThen(_Split s, _Split Function(_Goal) next) {
    final (goals, build) = s;
    final subs = [for (final g in goals) next(g)];
    return (
      [for (final (gs, _) in subs) ...gs],
      (ps) {
        var i = 0;
        final inner = <Expr>[];
        for (final (gs, b) in subs) {
          inner.add(b(ps.sublist(i, i + gs.length)));
          i += gs.length;
        }
        return build(inner);
      },
    );
  }

  /// [g] with the hypothesis proof [h] destructured by [p]: the goals left
  /// (the same statement, other hypotheses), and how their proofs make one
  /// of [g]. The patterns of the subset:
  /// - a name: [h] as a hypothesis of that name;
  /// - `⟨a, h'⟩` on `∃`: by `Exists.elim`; on `∧`, by its projections;
  ///   the destructured hypothesis leaves the context, as Lean clears it;
  /// - `p | q` on `∨`: two goals, by `Or.elim`;
  /// - `rfl` on `x = e` (or `e = x`) with `x` a variable: `x` replaced by
  ///   `e` in the goal (by `Eq.mpr` along `congrArg`), and both gone.
  _Split _destruct(_Goal g, Expr h, _Pattern p) {
    final hType = _subst(_inferType(h));
    final without = [
      for (final x in g.context)
        if (x != h) x,
    ];
    // A hypothesis for [pattern] of [type]: under its name, else
    // inaccessible and destructured by it.
    _Split bind(
      _Pattern pattern,
      Expr type,
      List<FVar> context,
      Expr goal,
      Expr Function(Expr local, Expr proof) build,
    ) {
      final x = tc.mkLocal(
        pattern is _PName
            ? KName.parse(pattern.name)
            : _inaccessible(KName.parse('h')),
        type,
      );
      final introduced = _Goal([...context, x], goal);
      final inner = pattern is _PName || pattern is _PHole
          ? _one(introduced)
          : _destruct(introduced, x, pattern);
      return _wrap(inner, (q) => build(x, q));
    }

    switch (p) {
      case _PHole():
        return _one(g);
      case _PName(:final name):
        final x = tc.mkLocal(KName.parse(name), hType);
        return _wrap(
          _one(_Goal([...without, x], g.type)),
          (q) => App(tc.lamOver([x], q), h),
        );
      case _PRfl():
        final (goal, build) = _substitute(g, h, hType);
        return ([goal], (ps) => build(ps.single));
      case _PAlt(:final items):
        final (head, args) = appSpine(tc.whnf(hType));
        if (head is! Const || '${head.name}' != 'Or' || args.length != 2) {
          throw const _Unsupported('`|` on this type');
        }
        final rest = items.length == 2 ? items[1] : _PAlt(items.sublist(1));
        final left = bind(
          items.first,
          args[0],
          without,
          g.type,
          (x, q) => tc.lamOver([x as FVar], q),
        );
        final right = bind(
          rest,
          args[1],
          without,
          g.type,
          (x, q) => tc.lamOver([x as FVar], q),
        );
        return (
          [...left.$1, ...right.$1],
          (ps) => mkApp(_c('Or.elim'), [
            args[0],
            args[1],
            g.type,
            h,
            left.$2(ps.sublist(0, left.$1.length)),
            right.$2(ps.sublist(left.$1.length)),
          ]),
        );
      case _PTuple(:final items):
        final (head, args) = appSpine(tc.whnf(hType));
        if (head is! Const) {
          throw const _Unsupported('a ⟨…⟩ pattern on a non-structure');
        }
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
            final inner = bind(
              rest,
              _betaHead(App(args[1], a)),
              [...without, a],
              g.type,
              (ha, q) => tc.lamOver([a, ha as FVar], q),
            );
            return _wrap(
              inner,
              (body) => mkApp(Const(KName.parse('Exists.elim'), head.levels), [
                args[0],
                args[1],
                g.type,
                h,
                body,
              ]),
            );
          case 'And' when args.length == 2 && items.length >= 2:
            final l = tc.mkLocal(_inaccessible(KName.parse('left')), args[0]);
            final r = tc.mkLocal(_inaccessible(KName.parse('right')), args[1]);
            final both = _andThen(
              _destruct(_Goal([...without, l, r], g.type), l, items.first),
              // An `rfl` on the left (`⟨rfl, hx⟩`) re-introduces `r`,
              // rewritten: the later pattern destructures that one.
              (goal) => _destruct(goal, _current(goal, r), rest),
            );
            return _wrap(
              both,
              (q) => mkApp(tc.lamOver([l, r], q), [
                mkApp(_c('And.left'), [args[0], args[1], h]),
                mkApp(_c('And.right'), [args[0], args[1], h]),
              ]),
            );
        }
        throw _Unsupported('a ⟨…⟩ pattern on ${head.name}');
    }
  }

  /// [x] as it stands in [g]: itself, or (after a substitution re-introduced
  /// it, rewritten, under its name; see [_substitute]) the latest local of
  /// that name. For a pattern's later components ([_destruct]).
  FVar _current(_Goal g, FVar x) {
    if (g.context.contains(x)) return x;
    final name = '${tc.localOf(x).name}';
    for (final y in g.context.reversed) {
      if ('${tc.localOf(y).name}' == name) return y;
    }
    return x;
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
    // The hypotheses that mention `x` (or such a one) are rewritten too, as
    // Lean's `subst` does: reverted into the goal, the goal substituted,
    // then introduced again (at `e`) under their names.
    final deps = <FVar>[];
    for (final y in g.context) {
      if (y == x || y == h) continue;
      final type = _subst(tc.localOf(y).type);
      if ([x, ...deps].any((d) => _mentionsFVar(type, d))) deps.add(y);
    }
    final context = [
      for (final y in g.context)
        if (y != x && y != h && !deps.contains(y)) y,
    ];
    final reverted = tc.piOver(deps, g.type);
    final body = abstractFVars(reverted, [x]);
    final motive = Lam(KName.parse('y'), alpha, body);
    final substituted = instantiate1(body, e);
    // `congrArg.{u, 1} {α : Sort u} {β := Prop} {x} {e} motive (x = e)`.
    final u = eq.levels.single;
    final congr = mkApp(
      Const(KName.parse('congrArg'), [u, Level.zero.succ()]),
      [alpha, Sort(Level.zero), x, e, motive, xEqE],
    );
    // The reverted hypotheses again, now about `e`.
    var goal = substituted;
    final fresh = <FVar>[];
    for (final d in deps) {
      final pi = goal as Pi;
      final y = tc.mkLocal(tc.localOf(d).name, pi.type);
      fresh.add(y);
      goal = instantiate1(pi.body, y);
    }
    return (
      _Goal([...context, ...fresh], goal),
      (q) => mkApp(
        mkApp(_c('Eq.mpr', [Level.zero]), [
          reverted,
          substituted,
          congr,
          tc.lamOver(fresh, q),
        ]),
        deps,
      ),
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
      // β-reduced (since 0.46.0), as Lean's `apply` instantiates them: a
      // pattern solved as `?a := λ x, a x` would leave `(λ x, a x) k` in
      // the premise, which the prover's closers do not see through.
      _Goal(g.context, _betaAll(_subst(tc.localOf(m).type)), meta: m);

  /// Whether [t]'s variable is of a project inductive type, the only kind
  /// [_cases] takes. For [_step]: a bare `cases h` on another (`h : False`)
  /// goes to the prover instead.
  bool _onProjectType(_Cases t, _Goal g) {
    final x = _local(t.variable, g);
    if (x == null) return false;
    final head = appHead(tc.whnf(_subst(tc.localOf(x).type)));
    return head is Const && tactics.projectInductives.contains(head.name);
  }

  /// [e] as `base + offset` at ℕ (whnf by whnf: a numeral, `Nat.succ`, a
  /// local): `base` null for a closed numeral; null when it has no such
  /// form. For [_cases]' index equations.
  (FVar?, int)? _natForm(Expr e) {
    var offset = 0;
    var x = tc.whnf(e);
    for (var guard = 0; guard < 10000; guard++) {
      switch (x) {
        case NatLit(:final value):
          return (null, offset + value.toInt());
        case Const(:final name) when '$name' == 'Nat.zero':
          return (null, offset);
        case FVar():
          return (x, offset);
        case App(:final fn, :final arg)
            when fn is Const && '${fn.name}' == 'Nat.succ':
          offset++;
          x = tc.whnf(arg);
        default:
          return null;
      }
    }
    return null;
  }

  /// `cases x …` (since 0.54.0, [_Cases]): `T.rec` into `Prop` with the
  /// motive `λ k w, Π (h : k = I), goal[x := h ▸ w]` at `I x (Eq.refl I)`
  /// on an indexed family at the index `I` (`λ w, goal[x := w]` on a type
  /// without indices). Per constructor, under its fields, hypotheses
  /// (unused: `cases` gives none) and equation `h : J = I`:
  /// - `J` and `I` distinct numerals, one of them 0, or a field `m + c`
  ///   against a numeral below `c` that is 0: impossible, `Nat.noConfusion`;
  /// - the same numeral (or no index): the case's goal at `x := c(fields)`,
  ///   the cast the identity by K;
  /// - a field `m + c` against a numeral `k ≥ c`: `m = k − c` by
  ///   `Nat.add_right_cancel`, then `Eq.rec` back from the case at `m := k −
  ///   c`, whose fields after `m` are typed with it.
  /// Anything else is [_Unsupported]. With alternatives, each possible case
  /// runs its own tactics; without, the cases are the next tactics' goals.
  _Split _cases(_Cases t, _Goal g) {
    final x = _local(t.variable, g);
    if (x == null) throw const _Unsupported('cases on this variable');
    final xType = tc.whnf(_subst(tc.localOf(x).type));
    final (head, args) = appSpine(xType);
    final ind = head is Const ? env[head.name] : null;
    final rec = head is Const ? env[head.name.str('rec')] : null;
    if (head is! Const ||
        ind is! InductiveDecl ||
        rec is! RecursorDecl ||
        // A mutual block's (since 0.55.0) or a nested type's (since
        // 0.56.0): one motive per type or nested occurrence, the others'
        // `λ _, True`, on types without parameters or indices.
        (rec.numMotives > 1 && ind.numIndices > 0) ||
        ind.numIndices > 1 ||
        args.length != ind.numParams + ind.numIndices ||
        !tactics.projectInductives.contains(head.name)) {
      throw const _Unsupported('cases on this variable');
    }
    for (final h in g.context) {
      if (h != x && _mentionsFVar(_subst(tc.localOf(h).type), x)) {
        throw const _Unsupported('cases: a hypothesis mentions the variable');
      }
    }
    final np = ind.numParams;
    final params = args.sublist(0, np);
    final indexed = ind.numIndices == 1;
    final index = indexed ? args[np] : null;
    final context = [
      for (final h in g.context)
        if (h != x) h,
    ];
    final nat = _c('Nat');
    final one = [Level.zero.succ()];
    Expr eqNat(Expr a, Expr b) => mkApp(_c('Eq', one), [nat, a, b]);
    Expr family(Expr k) => mkApp(head, [...params, k]);
    final familySort = indexed ? tc.whnf(_inferType(family(index!))) : null;
    if (indexed && familySort is! Sort) {
      throw const _Unsupported('cases: the family');
    }
    final eqRec = _c('Eq.rec', [
      (familySort as Sort?)?.level ?? Level.zero,
      one.single,
    ]);
    // `h ▸ w : T params I`.
    Expr cast(Expr k, Expr h, Expr w) {
      final kk = tc.mkLocal(KName.parse('k'), nat);
      final hh = tc.mkLocal(KName.parse('h'), eqNat(k, kk));
      return mkApp(eqRec, [
        nat,
        k,
        tc.lamOver([kk, hh], family(kk)),
        w,
        index!,
        h,
      ]);
    }

    final goal = g.type;
    final Expr motive;
    if (indexed) {
      final k = tc.mkLocal(KName.parse('k'), nat);
      final w = tc.mkLocal(KName.parse('w'), family(k));
      final h = tc.mkLocal(KName.parse('h'), eqNat(k, index!));
      motive = tc.lamOver([
        k,
        w,
      ], tc.piOver([h], instantiate1(abstractFVars(goal, [x]), cast(k, h, w))));
    } else {
      final w = tc.mkLocal(KName.parse('w'), xType);
      motive = tc.lamOver([w], instantiate1(abstractFVars(goal, [x]), w));
    }
    final levels = rec.levelParams.length == ind.levelParams.length + 1
        ? [Level.zero, ...head.levels]
        : head.levels;
    var recType = instantiateLevels(rec.type, rec.levelParams, levels);
    // One motive per type of the block or nested occurrence (the
    // recursor's motives' domains): the goal's for `x`'s, `λ _, True` for
    // the others (their cases are `True.intro`).
    final trueProp = _c('True');
    final motiveDomains = <Expr>[];
    if (rec.numMotives == 1) {
      motiveDomains.add(xType);
    } else {
      var raw = instantiateLevels(rec.type, rec.levelParams, levels);
      // Past the parameters (a parametric mutual block, `A(α)`/`B(α)`), at
      // the variable's.
      for (final p in params) {
        final pi = tc.whnf(raw);
        if (pi is! Pi) throw const _Unsupported('cases: the recursor');
        raw = instantiate1(pi.body, p);
      }
      for (var k = 0; k < rec.numMotives; k++) {
        final pi = tc.whnf(raw);
        if (pi is! Pi || pi.type is! Pi) {
          throw const _Unsupported('cases: the recursor');
        }
        motiveDomains.add(tc.whnf((pi.type as Pi).type));
        raw = pi.body;
      }
    }
    final selfK = motiveDomains.indexOf(xType);
    if (selfK < 0) throw const _Unsupported('cases: the recursor');
    final motives = [
      for (var k = 0; k < motiveDomains.length; k++)
        if (k == selfK)
          motive
        else
          () {
            final w = tc.mkLocal(KName.parse('w'), motiveDomains[k]);
            return tc.lamOver([w], trueProp);
          }(),
    ];
    for (final p in [...params, ...motives]) {
      final pi = tc.whnf(recType);
      if (pi is! Pi) throw const _Unsupported('cases: the recursor');
      recType = instantiate1(pi.body, p);
    }
    final indexForm = indexed ? _natForm(index!) : null;
    if (indexed && (indexForm == null || indexForm.$1 != null)) {
      // A variable index is `induction`'s, which generalizes it.
      throw const _Unsupported('cases: an index that is not a numeral');
    }
    // Per constructor: the subgoal (null when impossible) and how its
    // proof becomes the minor premise.
    final subgoals = <_Goal>[];
    final minorOf = <Expr Function(Expr? proof)>[];
    // Whether each constructor's case is possible: it takes a subgoal's
    // proof.
    final takesProof = <bool>[];
    final names = <String>[];
    final allCtors = [
      for (var k = 0; k < motiveDomains.length; k++)
        if (appHead(motiveDomains[k]) case Const(:final name))
          if (env[name] case InductiveDecl(:final ctors))
            for (final c in ctors) (k, c),
    ];
    for (final (motiveK, ctorName) in allCtors) {
      final pi = tc.whnf(recType);
      if (pi is! Pi) throw const _Unsupported('cases: the recursor');
      if (motiveK != selfK) {
        // Another type of the block: `λ binders, True.intro`.
        final binders = <FVar>[];
        var minorType = pi.type;
        while (true) {
          final w = tc.whnf(minorType);
          if (w is! Pi) break;
          final b = tc.mkLocal(w.name, w.type);
          binders.add(b);
          minorType = instantiate1(w.body, b);
        }
        takesProof.add(false);
        minorOf.add((_) => tc.lamOver(binders, _c('True.intro')));
        recType = instantiate1(pi.body, Sort(Level.zero));
        continue;
      }
      final ctor = env[ctorName];
      if (ctor is! ConstructorDecl) throw const _Unsupported('cases');
      final short = '$ctorName'.split('.').last;
      final alternative = t.cases?[short];
      // The minor's binders: fields, hypotheses, then the equation.
      final binders = <FVar>[];
      var minorType = pi.type;
      // The alternative's names go to the explicit fields, in order (an
      // implicit one, `cons`'s `{n}`, keeps its own), as Lean's do.
      final given = alternative?.$1 ?? const <String>[];
      // Each field's binder info, from the constructor's own type (past
      // the parameters).
      final infos = <BinderInfo>[];
      for (Expr ct = ctor.type; ct is Pi; ct = ct.body) {
        infos.add(ct.info);
      }
      var nextName = 0;
      while (true) {
        final w = tc.whnf(minorType);
        if (w is! Pi) break;
        final i = binders.length;
        final explicit =
            np + i < infos.length && infos[np + i] == BinderInfo.defaultInfo;
        final name = i < ctor.numFields && explicit && nextName < given.length
            ? KName.parse(given[nextName++])
            : w.name;
        final b = tc.mkLocal(name, w.type);
        binders.add(b);
        minorType = instantiate1(w.body, b);
      }
      // More names than explicit fields: Lean rejects the alternative.
      if (nextName < given.length) {
        throw _Unsupported('cases: too many names for $short');
      }
      final fields = binders.sublist(0, ctor.numFields);
      final rest = binders.sublist(ctor.numFields);
      final eq = indexed ? rest.last : null;
      // The case's goal: at `x := c(fields)`.
      Expr caseGoal(List<Expr> fs) => instantiate1(
        abstractFVars(goal, [x]),
        mkApp(Const(ctorName, head.levels), [...params, ...fs]),
      );
      if (!indexed) {
        if (alternative == null && t.cases != null) {
          throw _Unsupported('cases: no alternative for $short');
        }
        subgoals.add(_Goal([...context, ...fields], caseGoal(fields)));
        names.add(short);
        takesProof.add(true);
        minorOf.add((p) => tc.lamOver(binders, p!));
        recType = instantiate1(pi.body, Sort(Level.zero));
        continue;
      }
      final (eqHead, eqArgs) = appSpine(tc.whnf(tc.localOf(eq!).type));
      if (eqHead is! Const || eqArgs.length != 3) {
        throw const _Unsupported('cases: the index equation');
      }
      final ctorIndex = eqArgs[1];
      final jForm = _natForm(ctorIndex);
      final k = indexForm!.$2;
      if (jForm == null) throw const _Unsupported('cases: an index form');
      final (m, c) = jForm;
      final impossible = m == null
          ? c != k && (c == 0 || k == 0)
          : k < c && k == 0;
      if (impossible) {
        takesProof.add(false);
        minorOf.add(
          (_) => tc.lamOver(
            binders,
            mkApp(_c('Nat.noConfusion', [Level.zero]), [
              minorType,
              ctorIndex,
              index!,
              eq,
            ]),
          ),
        );
        recType = instantiate1(pi.body, Sort(Level.zero));
        continue;
      }
      if (alternative == null && t.cases != null) {
        throw _Unsupported('cases: no alternative for $short');
      }
      names.add(short);
      takesProof.add(true);
      if (m == null) {
        if (c != k) throw const _Unsupported('cases: an index equation');
        subgoals.add(_Goal([...context, ...fields], caseGoal(fields)));
        minorOf.add((p) => tc.lamOver(binders, p!));
        recType = instantiate1(pi.body, Sort(Level.zero));
        continue;
      }
      // `m + c = k`, `m` a field: `m := k − c`.
      final at = fields.indexOf(m);
      if (at < 0 || k < c) throw const _Unsupported('cases: an index');
      final value = NatLit(BigInt.from(k - c));
      final after = binders.sublist(at + 1);
      // `Π after, goal[x := h ▸ c(fields)]`, over `m`.
      final general = tc.piOver(after, minorType);
      final atValue = instantiate1(abstractFVars(general, [m]), value);
      // Its binders at `m := k − c`, fresh: the subgoal's fields after `m`
      // (and the unused hypotheses and equation).
      final fresh = <FVar>[];
      var opened = atValue;
      for (var i = 0; i < after.length; i++) {
        final w = tc.whnf(opened);
        if (w is! Pi) throw const _Unsupported('cases: a case');
        final y = tc.mkLocal(tc.localOf(after[i]).name, w.type);
        fresh.add(y);
        opened = instantiate1(w.body, y);
      }
      final freshFields = fresh.sublist(0, ctor.numFields - at - 1);
      final fs = [...fields.sublist(0, at), value, ...freshFields];
      subgoals.add(
        _Goal([
          ...context,
          ...fields.sublist(0, at),
          ...freshFields,
        ], caseGoal(fs)),
      );
      final b2 = tc.mkLocal(KName.parse('b'), nat);
      final e2 = tc.mkLocal(KName.parse('e'), eqNat(value, b2));
      final eqMotive = tc.lamOver([
        b2,
        e2,
      ], instantiate1(abstractFVars(general, [m]), b2));
      // `m = k − c` from `h : m + c = k`.
      final mEq = c == 0
          ? eq
          : mkApp(_c('Nat.add_right_cancel'), [
              m,
              _natNumeral(BigInt.from(c)),
              value,
              eq,
            ]);
      final symm = mkApp(_c('Eq.symm', one), [nat, m, value, mEq]);
      minorOf.add((p) {
        final base = tc.lamOver(fresh, p!);
        return tc.lamOver(
          binders,
          mkApp(_c('Eq.rec', [Level.zero, one.single]), [
            nat,
            value,
            eqMotive,
            base,
            m,
            symm,
            ...after,
          ]),
        );
      });
      recType = instantiate1(pi.body, Sort(Level.zero));
    }
    Expr build(List<Expr> proofs) {
      // The minors in order, each possible one taking the next proof (an
      // impossible one takes none).
      var next = 0;
      final built = [
        for (var i = 0; i < minorOf.length; i++)
          minorOf[i](takesProof[i] ? proofs[next++] : null),
      ];
      return mkApp(Const(rec.name, levels), [
        ...params,
        ...motives,
        ...built,
        if (indexed) index!,
        x,
        if (indexed) mkApp(_c('Eq.refl', one), [nat, index!]),
      ]);
    }

    if (t.cases == null) return (subgoals, build);
    // An alternative for no possible case (an impossible constructor, a
    // misspelled one): Lean rejects it, so a native proof must not pass.
    for (final name in t.cases!.keys) {
      if (!names.contains(name)) {
        throw _Unsupported('cases: the alternative $name matches no case');
      }
    }
    // With alternatives: each case's own tactics, now.
    final proofs = <Expr>[];
    for (var i = 0; i < subgoals.length; i++) {
      final alternative = t.cases![names[i]]!;
      final p = _runAll([subgoals[i]], alternative.$2);
      if (p == null) throw _Unsupported('cases: the case ${names[i]}');
      proofs.add(p.single);
    }
    return (const [], (_) => build(proofs));
  }

  /// `induction n with | zero => … | succ k ih => …` on a natural number
  /// `n` (by `Nat.rec`), or `induction n using r with | c names => …` (by
  /// the eliminator `r`, `Nat.strongRecOn`: its motive first, its major
  /// premise the binder at ℕ, and one case per minor premise, by name).
  ///
  /// Hypotheses that mention `n` are reverted into the motive and
  /// introduced again in each case under their names, as Lean's
  /// `induction` generalizes them: the induction hypothesis then takes
  /// them as premises (`ih : d ≤ k → d ∣ k!`).
  _Split _induction(_Induction t, _Goal g) {
    final x = _local(t.variable, g);
    if (x == null) throw const _Unsupported('induction on this variable');
    final xType = tc.whnf(_subst(tc.localOf(x).type));
    // On a project inductive type (since 0.34.0): its recursor, as `using`
    // an eliminator, the cases named by its constructors (`| node l r ihl
    // ihr`).
    String? eliminator = t.using;
    // The constructors' names in order, for a project type: the minors of
    // its (natively generated) recursor are not named after them.
    List<String>? constructors;
    // A project type's parameters and indices (since 0.49.0: `Vec(α, n)`,
    // `Le(a, b)`), the recursor's arguments around the motive and minors.
    var params = const <Expr>[];
    var indices = const <FVar>[];
    if (!_isNat(xType)) {
      final (head, args) = appSpine(xType);
      final ind = head is Const ? env[head.name] : null;
      if (t.using != null ||
          head is! Const ||
          ind is! InductiveDecl ||
          args.length != ind.numParams + ind.numIndices ||
          !tactics.projectInductives.contains(head.name) ||
          env[head.name.str('rec')] is! RecursorDecl) {
        throw const _Unsupported('induction on this variable');
      }
      params = args.sublist(0, ind.numParams);
      // As Lean's `induction`: each index a distinct variable of the
      // context, which the motive generalizes.
      final found = <FVar>[];
      for (final a in args.sublist(ind.numParams)) {
        if (a is! FVar || found.contains(a) || !g.context.contains(a)) {
          throw const _Unsupported(
            'induction: an index that is not a variable',
          );
        }
        found.add(a);
      }
      indices = found;
      if (params.any((p) => indices.any((i) => _mentionsFVar(p, i)))) {
        throw const _Unsupported('induction: a parameter mentions an index');
      }
      eliminator = '${head.name}.rec';
      constructors = [for (final c in ind.ctors) '$c'.split('.').last];
      // One alternative per constructor, no other: Lean rejects an unknown
      // alternative name, and needs every constructor's.
      if (t.cases.length != constructors.length ||
          !constructors.every(t.cases.containsKey)) {
        throw _Unsupported(
          'induction: the cases must be ${constructors.join(', ')}',
        );
      }
    }
    final at = g.context.indexOf(x);
    // The hypotheses after `n` that depend on it (or on such a one); with
    // indices, also those after the first index that depend on one (as
    // Lean's `induction` reverts them), in context order.
    final from = indices.isEmpty
        ? at + 1
        : indices.map(g.context.indexOf).reduce((a, b) => a < b ? a : b) + 1;
    final deps = <FVar>[];
    for (final h in g.context.skip(from)) {
      if (h == x || indices.contains(h)) continue;
      final type = _subst(tc.localOf(h).type);
      if ([x, ...indices, ...deps].any((d) => _mentionsFVar(type, d))) {
        if (g.context.indexOf(h) < at && _mentionsFVar(xType, h)) {
          // The variable's own type depends on it: it cannot be reverted
          // after the variable.
          throw const _Unsupported('induction: a dependency of the variable');
        }
        deps.add(h);
      }
    }
    // The indices are generalized: out of the cases' context, as Lean
    // clears them (a case naming `n` must not reach the outer one). What
    // mentions them after them is among [deps].
    final others = [
      for (final h in g.context)
        if (h != x && !deps.contains(h) && !indices.contains(h)) h,
    ];
    // The motive: `λ k₁ … kₘ n, Π deps(n), goal(n)`, the indices and the
    // variable abstracted, each binder typed as what it abstracts.
    final body = abstractFVars(tc.piOver(deps, g.type), [...indices, x]);
    Expr motive = Lam(KName.parse('n'), abstractFVars(xType, indices), body);
    for (var k = indices.length - 1; k >= 0; k--) {
      motive = Lam(
        KName.parse('k'),
        abstractFVars(
          _subst(tc.localOf(indices[k]).type),
          indices.sublist(0, k),
        ),
        motive,
      );
    }

    // A case whose goal is [target] (`Π deps(v), goal(v)`): the reverted
    // hypotheses introduced again under their names, then [tactics].
    Expr runCase(List<FVar> context, Expr target, List<_Tactic> tactics) {
      var type = target;
      final fresh = <FVar>[];
      for (final d in deps) {
        final pi = _betaAll(type);
        if (pi is! Pi) throw const _Unsupported('induction: a case goal');
        final y = tc.mkLocal(tc.localOf(d).name, pi.type);
        fresh.add(y);
        type = instantiate1(pi.body, y);
      }
      final proofs = _runAll([
        _Goal([...context, ...fresh], _betaAll(type)),
      ], tactics);
      if (proofs == null) throw const _Unsupported('an induction case');
      return tc.lamOver(fresh, proofs.single);
    }

    if (eliminator == null) {
      final zero = t.cases['zero'], succ = t.cases['succ'];
      if (zero == null || succ == null || t.cases.length != 2) {
        throw const _Unsupported('induction cases other than zero and succ');
      }
      // zero: the goal at 0; succ k ih: at k + 1, ih at k.
      final zeroProof = runCase(
        others,
        instantiate1(body, _natNumeral(BigInt.zero)),
        zero.$2,
      );
      final names = succ.$1;
      final k = tc.mkLocal(
        KName.parse(names.isNotEmpty ? names[0] : 'n'),
        _c('Nat'),
      );
      final ih = tc.mkLocal(
        KName.parse(names.length > 1 ? names[1] : 'ih'),
        instantiate1(body, k),
      );
      final succProof = runCase(
        [...others, k, ih],
        instantiate1(body, _natSucc(k)),
        succ.$2,
      );
      final proof = mkApp(_c('Nat.rec', [Level.zero]), [
        motive,
        zeroProof,
        tc.lamOver([k, ih], succProof),
        x,
      ]);
      return (const [], (_) => mkApp(proof, deps));
    }

    // `using r`, or a project type's recursor: its binders in order.
    final name = t.using != null
        ? _constant(t.using!)
        : KName.parse(eliminator);
    final decl = name == null ? null : env[name];
    if (decl == null) throw _Unsupported('induction using $eliminator');
    final levels = [for (final _ in decl.levelParams) Level.zero];
    Expr f = Const(name!, levels);
    var type = instantiateLevels(decl.type, decl.levelParams, levels);
    // A project type's recursor takes its parameters first.
    for (final p in params) {
      if (type is! Pi) throw const _Unsupported('induction: the recursor');
      f = App(f, p);
      type = instantiate1(type.body, p);
    }
    var motiveGiven = false, majorGiven = false;
    var minors = 0, indicesGiven = 0;
    while (type is Pi) {
      final pi = type;
      final Expr arg;
      if (!motiveGiven) {
        arg = motive;
        motiveGiven = true;
      } else if (constructors != null &&
          minors == constructors.length &&
          indicesGiven < indices.length) {
        // After the cases, the indices.
        arg = indices[indicesGiven++];
      } else if (!majorGiven && _defEq(pi.type, xType)) {
        arg = x;
        majorGiven = true;
      } else {
        // A minor premise: its case's binders, then the motive's goal. Its
        // case by its binder's name, or (a project type's recursor) by its
        // constructor's, in order.
        final key = constructors != null && minors < constructors.length
            ? constructors[minors]
            : '${pi.name}';
        minors++;
        final c = t.cases[key];
        if (c == null) throw _Unsupported('induction: no case $key');
        // The minor's own binders (the fields, then the hypotheses),
        // counted before β: after it the motive's body adds the reverted
        // hypotheses' Πs (`Π deps, goal`), which are the case's to
        // introduce, not these names'. Fewer names than binders is Lean's
        // `| node l r =>`: the rest inaccessible; more, an error there.
        // An implicit field (`cons`'s `{n}`) takes no name, as in Lean's
        // `| cons x xs ih` (since 0.49.0): it stays inaccessible. The
        // fields' binder infos are the constructor's (the natively
        // generated recursor's minors leave them all default).
        final fieldInfos = <BinderInfo>[];
        if (constructors != null) {
          final ind =
              env[appSpine(xType).$1 is Const
                  ? (appSpine(xType).$1 as Const).name
                  : KName.parse('')];
          final ctor = ind is InductiveDecl && minors <= ind.ctors.length
              ? env[ind.ctors[minors - 1]]
              : null;
          if (ctor is ConstructorDecl) {
            var ct = ctor.type;
            for (var p = 0; p < ctor.numParams && ct is Pi; p++) {
              ct = ct.body;
            }
            for (var q = 0; q < ctor.numFields && ct is Pi; q++) {
              fieldInfos.add(ct.info);
              ct = ct.body;
            }
          }
        }
        bool explicitAt(int j, Pi p) => j < fieldInfos.length
            ? fieldInfos[j] == BinderInfo.defaultInfo
            : p.info == BinderInfo.defaultInfo;
        var own = 0, named = 0;
        for (var m = pi.type; m is Pi; m = m.body) {
          if (explicitAt(own, m)) named++;
          own++;
        }
        final names = c.$1;
        if (names.length > named) {
          throw const _Unsupported('induction: more names than binders');
        }
        var minor = pi.type;
        final locals = <FVar>[];
        var used = 0;
        for (var j = 0; j < own; j++) {
          final p = minor is Pi ? minor : null;
          if (p == null) throw const _Unsupported('induction: case binders');
          final explicit = explicitAt(j, p);
          final name = explicit && used < names.length
              ? names[used++]
              : '${p.name}✝';
          final y = tc.mkLocal(KName.parse(name), _betaAll(p.type));
          locals.add(y);
          minor = instantiate1(p.body, y);
        }
        minor = _betaAll(minor);
        arg = tc.lamOver(locals, runCase([...others, ...locals], minor, c.$2));
      }
      f = App(f, arg);
      type = instantiate1(pi.body, arg);
    }
    if (!majorGiven) throw const _Unsupported('induction: no major premise');
    final proof = f;
    return (const [], (_) => mkApp(proof, deps));
  }

  /// [_MatchNat]'s step on [g] (since 0.33.0): the hypotheses after `n`
  /// that mention it reverted (the motive `λ n, Π deps(n), goal(n)`), then
  /// `Nat.rec` nested `c` deep, each with its hypothesis unused: at level
  /// `i` the motive is the goal at `y + i`, its zero case the numeral `i`'s
  /// tactics, its successor case the next level; level `c`, under `k`, is
  /// the case `k + c`. Each case introduces the reverted hypotheses again
  /// under their names, then runs its tactics (as [_induction] does).
  _Split _matchNat(_MatchNat t, _Goal g) {
    final x = _local(t.variable, g);
    if (x == null || !_isNat(tc.whnf(_subst(tc.localOf(x).type)))) {
      throw const _Unsupported('match on this variable');
    }
    final at = g.context.indexOf(x);
    final deps = <FVar>[];
    for (final h in g.context.skip(at + 1)) {
      final type = _subst(tc.localOf(h).type);
      if ([x, ...deps].any((d) => _mentionsFVar(type, d))) deps.add(h);
    }
    final others = [
      for (final h in g.context)
        if (h != x && !deps.contains(h)) h,
    ];
    final body = abstractFVars(tc.piOver(deps, g.type), [x]);
    final nat = _c('Nat');
    Expr plus(Expr e, int v) => v == 0
        ? e
        : mkApp(_c('HAdd.hAdd', [Level.zero, Level.zero, Level.zero]), [
            nat,
            nat,
            nat,
            mkApp(_c('instHAdd', [Level.zero]), [nat, _c('instAddNat')]),
            e,
            _natNumeral(BigInt.from(v)),
          ]);
    Expr runCase(List<FVar> context, Expr target, List<_Tactic> tactics) {
      var type = target;
      final fresh = <FVar>[];
      for (final d in deps) {
        final pi = _betaAll(type);
        if (pi is! Pi) throw const _Unsupported('match: a case goal');
        final y = tc.mkLocal(tc.localOf(d).name, pi.type);
        fresh.add(y);
        type = instantiate1(pi.body, y);
      }
      final proofs = _runAll([
        _Goal([...context, ...fresh], _betaAll(type)),
      ], tactics);
      if (proofs == null) throw const _Unsupported('a match case');
      return tc.lamOver(fresh, proofs.single);
    }

    final c = t.numerals.length;
    // A proof of the motive at `e + i` ([e] a variable of [context]).
    Expr level(int i, Expr e, List<FVar> context) {
      final y = tc.mkLocal(KName.parse('y'), nat);
      final motive = tc.lamOver([y], instantiate1(body, plus(y, i)));
      final m = tc.mkLocal(KName.parse(i == c - 1 ? t.predecessor : 'm'), nat);
      final unused = tc.mkLocal(
        KName.parse('ih'),
        instantiate1(body, plus(m, i)),
      );
      // Only the last case names its variable (`k`): the levels between
      // bind theirs, which no case's goal mentions, outside its context.
      final successor = i == c - 1
          ? runCase([...context, m], instantiate1(body, plus(m, c)), t.rest)
          : level(i + 1, m, context);
      return mkApp(_c('Nat.rec', [Level.zero]), [
        motive,
        runCase(
          context,
          instantiate1(body, _natNumeral(BigInt.from(i))),
          t.numerals[i],
        ),
        tc.lamOver([m, unused], successor),
        e,
      ]);
    }

    final proof = mkApp(level(0, x, others), deps);
    return (const [], (_) => proof);
  }

  /// [e] with every β-redex reduced (`(λ x, b) a` anywhere): the case goals
  /// of an eliminator applied to a motive (`motive (n + 1)`). For
  /// [_induction].
  static Expr _betaAll(Expr e) {
    final b = _betaHead(e);
    return switch (b) {
      App(:final fn, :final arg) => _betaHead(App(_betaAll(fn), _betaAll(arg))),
      Lam(:final name, :final type, :final body, :final info) => Lam(
        name,
        _betaAll(type),
        _betaAll(body),
        info,
      ),
      Pi(:final name, :final type, :final body, :final info) => Pi(
        name,
        _betaAll(type),
        _betaAll(body),
        info,
      ),
      _ => b,
    };
  }

  // -------------------------------------------------------------------
  // Elaboration

  /// The `by` blocks postponed until their type is known: each one's
  /// metavariable, tactic text and hypotheses. [_runPostponed] runs them.
  final List<(FVar, String, List<FVar>)> _postponed = [];

  /// Runs the postponed `by` blocks ([_postponed]), now that the term
  /// around them is elaborated: each at its (now closed) type, its proof
  /// assigned to its metavariable.
  void _runPostponed() {
    // Pending instances first: a postponed block's type may mention one.
    for (final (m, g) in [..._pendingInstances]) {
      _synthesize([m], g);
    }
    _pendingInstances.removeWhere((p) => _metasResolved[p.$1.id] != null);
    while (_postponed.isNotEmpty) {
      final (m, text, context) = _postponed.removeAt(0);
      if (_metasResolved[m.id] != null) continue;
      final type = _subst(tc.localOf(m).type);
      if (_hasMeta(type)) throw const _Unsupported('`by` at an open type');
      final proofs = _runAll([
        _Goal(context, _betaHead(type)),
      ], _TacticParser(text).parse());
      if (proofs == null) throw const _Unsupported('a nested `by`');
      _metasResolved[m.id] = proofs.single;
    }
  }

  /// [term] elaborated against [expected], with every metavariable solved.
  Expr _elaborateClosed(_Term term, _Goal g, Expr? expected) {
    final saved = _saveMetas();
    final elaborated = _elaborate(term, g, expected);
    _runPostponed();
    final e = _subst(elaborated);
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
        // `0`/`1` at another known type (`h 1` with `h : ∀ a : G, …`):
        // through its `Zero`/`One`, from the instances at hand.
        if (e != null &&
            !(e is Const && '${e.name}' == 'Nat') &&
            !_hasMeta(e) &&
            value <= BigInt.one) {
          final sort = tc.whnf(_inferType(e));
          if (sort is Sort && sort.level is LSucc) {
            final u = (sort.level as LSucc).of;
            final (cls, toOfNat) = value == BigInt.zero
                ? ('Zero', 'Zero.toOfNat0')
                : ('One', 'One.toOfNat1');
            final instance = _instancesResolved.resolve(
              App(_c(cls, [u]), e),
              _localsOf(g),
            );
            if (instance != null) {
              return mkApp(_c('OfNat.ofNat', [u]), [
                e,
                NatLit(value),
                mkApp(_c(toOfNat, [u]), [e, instance]),
              ]);
            }
          }
        }
        return _natNumeral(value);
      case _ByTerm(:final text):
        if (expected == null) throw const _Unsupported('`by` without a type');
        final goal = _subst(expected);
        if (_hasMeta(goal)) {
          // Postponed, as Lean does: run when the rest of the term has
          // fixed its type (`Nat.le_of_dvd (by omega) h`).
          final m = _newMeta(goal);
          _postponed.add((m, text, g.context));
          return m;
        }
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
      case _Name() || _FieldTerm():
        return _application(term, const [], g, expected);
      case _ExprTerm(:final expr):
        return expr;
      // `∏ x ∈ s, body`: `Finset.prod s (λ x, body)`, the binder at the
      // set's element type (read off the set, elaborated first).
      case _BigOpTerm(:final op, :final name, :final set, :final body):
        final s = _subst(_elaborate(set, g, null));
        final (head, args) = appSpine(tc.whnf(_subst(_inferType(s))));
        if (head is! Const || '${head.name}' != 'Finset' || args.length != 1) {
          throw const _Unsupported('a big operator over a non-finite set');
        }
        return _application(
          _Name(op),
          [
            _ExprTerm(s),
            _BinderTerm('fun', [name], _ExprTerm(args.single), body),
          ],
          g,
          expected,
        );
      case _AppTerm(:final fn, :final args):
        return _application(fn, args, g, expected);
      case _BinTerm(:final op, :final left, :final right):
        return _operation(op, left, right, g, expected);
      case _NotTerm(:final operand):
        return App(_c('Not'), _proposition(operand, g));
      case _NegTerm(:final operand):
        return _negation(operand, g, expected);
      case _GoalHole():
        if (expected == null) throw const _Unsupported('`?_` without a type');
        final type = _subst(expected);
        // The binders between `refine`'s goal and the hole (a `fun`'s):
        // the hole is a function of them, `?m x₁ … xₖ`, as Lean makes it.
        final base = _goalHoleBase;
        final binders = base == null
            ? const <FVar>[]
            : [
                for (final x in g.context)
                  if (!base.contains(x)) x,
              ];
        final m = _newMeta(tc.piOver(binders, type));
        _goalHoles.add((
          meta: m,
          binders: binders,
          context: g.context,
          type: type,
        ));
        return mkApp(m, binders);
      case _BinderTerm():
        return _binderTerm(term, g, expected);
      case _AbsTerm(:final operand):
        // `@abs ℝ Real.lattice Real.instAddGroup t`, as Lean elaborates it.
        final real = _c('Real');
        final t = _elaborate(operand, g, real);
        if (!_unify(_inferType(_subst(t)), real)) {
          throw const _Unsupported('|·| outside ℝ');
        }
        return mkApp(_c('abs', [Level.zero]), [
          real,
          _c('Real.lattice'),
          _c('Real.instAddGroup'),
          t,
        ]);
      case _AscriptionTerm(:final term, :final type):
        final target = _elaborate(type, g, null);
        // A name is elaborated on its own, then cast up when it is a smaller
        // number (`(N : ℝ)` is `↑N`). Anything else is elaborated at the
        // type, as Lean does: its leaves get the casts (`(n + 1 : ℝ)` is
        // `↑n + 1`, `(1 / 2 : ℝ)` real division), never the whole term.
        // An ascription inside fixes its own type, so it is cast whole,
        // like a name (since 0.31.0: `((k + 1 : ℕ) : ℝ)` is `↑(k + 1)`, as
        // Lean's `induction` states the `succ` case).
        if (term is! _Name && term is! _AscriptionTerm) {
          final e = _elaborate(term, g, target);
          if (!_unify(_inferType(_subst(e)), target)) {
            throw const _Unsupported('an ascription at another type');
          }
          return e;
        }
        final e = _elaborate(term, g, null);
        final actual = tc.whnf(_subst(_inferType(_subst(e))));
        if (_unify(actual, target)) return e;
        final cast = _cast(e, actual, tc.whnf(_subst(target)));
        if (cast == null) {
          throw const _Unsupported('an ascription at another type');
        }
        return cast;
    }
  }

  /// The rank of the type [t] in the numeric tower ℕ < ℤ < ℝ, or null. For
  /// [_cast] and the operands of [_operation].
  static int? _numericRank(Expr t) => switch (t) {
    Const(:final name) => const {'Nat': 0, 'Int': 1, 'Real': 2}['$name'],
    _ => null,
  };

  /// [e] (of type [from]) cast up to [to] as Lean elaborates `↑e`: ℕ → ℝ
  /// by `@Nat.cast ℝ Real.instNatCast`, ℕ → ℤ by `instNatCastInt`, ℤ → ℝ
  /// by `@Int.cast ℝ Real.instIntCast`; null when [to] is not above
  /// [from] in the tower. For ascriptions (`(N : ℝ)`) and mixed operands.
  static Expr? _cast(Expr e, Expr from, Expr to) {
    final (cast, instance) = switch ((_numericRank(from), _numericRank(to))) {
      (0, 2) => ('Nat.cast', 'Real.instNatCast'),
      (0, 1) => ('Nat.cast', 'instNatCastInt'),
      (1, 2) => ('Int.cast', 'Real.instIntCast'),
      _ => (null, null),
    };
    if (cast == null) return null;
    return mkApp(_c(cast, [Level.zero]), [to, _c(instance!), e]);
  }

  /// The `?_` holes of the term being elaborated, in order: the new goals
  /// of `refine` ([_refine]). Each is its metavariable, the binders it sits
  /// under (it is `meta binders…`), the hole's context and its type there.
  final List<({FVar meta, List<FVar> binders, List<FVar> context, Expr type})>
  _goalHoles = [];

  /// The context of the goal `refine` elaborates its term against, while
  /// it does (null otherwise): a `?_` under binders is made a function of
  /// the locals past it. Set by [_refine].
  List<FVar>? _goalHoleBase;

  /// [t] elaborated as a proposition (at `Prop`).
  Expr _proposition(_Term t, _Goal g) {
    final e = _elaborate(t, g, Sort(Level.zero));
    if (!_unify(_inferType(_subst(e)), Sort(Level.zero))) {
      throw const _Unsupported('not a proposition');
    }
    return e;
  }

  /// `∀ x y, body`, `∃ x, body` or `fun x y => body`: each binder a local
  /// (its type the annotation, [expected]'s domain for `fun`, or a
  /// metavariable unification fixes from the body), then the body under
  /// them.
  Expr _binderTerm(_BinderTerm t, _Goal g, Expr? expected) {
    final locals = <FVar>[];
    var context = g.context;
    var target = expected == null ? null : _subst(expected);
    for (final name in t.names) {
      Expr type;
      if (t.type != null) {
        type = _elaborate(t.type!, _Goal(context, Sort(Level.zero)), null);
      } else if (t.kind == 'fun' && target != null && _asPi(target) != null) {
        type = _asPi(target)!.type;
      } else {
        type = _newMeta(Sort(_newLevelMeta()));
      }
      final x = tc.mkLocal(KName.parse(name), type);
      // Its type is fixed later, by unification in the body: [_assign]
      // retypes it then.
      if (_hasMeta(type)) _openTypedLocals.add(x);
      if (t.kind == 'fun' && target != null) {
        final pi = _asPi(target);
        target = pi == null ? null : instantiate1(pi.body, x);
      }
      locals.add(x);
      context = [...context, x];
    }
    final inner = _Goal(context, Sort(Level.zero));
    switch (t.kind) {
      case 'fun':
        final body = _elaborate(t.body, inner, target);
        return _subst(tc.lamOver(locals, _subst(body)));
      case '∀':
        return _subst(tc.piOver(locals, _subst(_proposition(t.body, inner))));
      default:
        // `∃ x y, p` is `∃ x, ∃ y, p`.
        var body = _subst(_proposition(t.body, inner));
        for (final x in locals.reversed) {
          final type = _subst(tc.localOf(x).type);
          final sort = tc.whnf(_inferType(type));
          if (sort is! Sort) throw const _Unsupported('∃ over a non-type');
          body = mkApp(Const(KName.parse('Exists'), [sort.level]), [
            type,
            tc.lamOver([x], body),
          ]);
        }
        return body;
    }
  }

  /// `x ∈ s` (`x ∉ s`, [negated]) for [s] a `Set α` (since 0.44.0): `s`
  /// elaborated first, its type `Set.{u} α` as inferred (not reduced:
  /// `Set α` unfolds to `α → Prop`), then `x` at `α`. As Lean elaborates
  /// it, `@Membership.mem α (Set α) (Set.instMembership α) s x`, as the
  /// IR's elaborator does. Another collection (a `Finset`) is outside the
  /// subset. For [_operation].
  Expr _setMembership(bool negated, _Term left, _Term right, _Goal g) {
    final s = _elaborate(right, g, null);
    final (head, args) = appSpine(_subst(_inferType(_subst(s))));
    if (head is! Const || '${head.name}' != 'Set' || args.length != 1) {
      throw const _Unsupported('∈ outside a set');
    }
    final alpha = args.single;
    final u = head.levels.single;
    final x = _elaborate(left, g, alpha);
    final membership = mkApp(_c('Membership.mem', [u, u]), [
      alpha,
      App(_c('Set', [u]), alpha),
      App(_c('Set.instMembership', [u]), alpha),
      s,
      x,
    ]);
    return negated ? App(_c('Not'), membership) : membership;
  }

  /// `a op b`: connectives at `Prop`; `=`/`≠` at the operands' type;
  /// `∈`/`∉` at a set ([_setMembership]); order, divisibility and
  /// arithmetic at ℕ, ℤ or ℝ, with the instances the native elaborator
  /// writes (`@HAdd.hAdd T T T (@instHAdd T inst)`, `@LE.le T inst`). The
  /// carrier is the type of the operand that is not a numeral (numerals
  /// then take it), or [expected]'s for arithmetic between numerals. No
  /// coercions, no other types: those need Lean.
  Expr _operation(String op, _Term left, _Term right, _Goal g, Expr? expected) {
    switch (op) {
      case '∧' || '∨' || '↔':
        final a = _proposition(left, g), b = _proposition(right, g);
        return mkApp(_c(const {'∧': 'And', '∨': 'Or', '↔': 'Iff'}[op]!), [
          a,
          b,
        ]);
      case '→':
        final a = _proposition(left, g), b = _proposition(right, g);
        return Pi(KName.anonymous, a, b);
      case '∈' || '∉':
        return _setMembership(op == '∉', left, right, g);
    }
    final arithmetic = const {'+', '-', '*', '/', '%', '^'}.contains(op);
    // The carrier: from the non-numeral side (left first).
    Expr? carrier;
    Expr? a, b;
    Expr typeOf(Expr e) => tc.whnf(_subst(_inferType(_subst(e))));
    // Arithmetic at a known number type (`(n + 1 : ℝ)`, an operand of a
    // larger operation): Lean's `binop%` puts the casts at the leaves, so
    // each side is elaborated at that type, a name of a smaller number
    // cast up (`↑n + 1`, not `↑(n + 1)`), a numeral taking the type.
    final target = arithmetic && expected != null
        ? tc.whnf(_subst(expected))
        : null;
    final targetRank = target == null ? null : _numericRank(target);
    if (target != null && targetRank != null) {
      Expr side(_Term t) {
        if (t is! _Name) return _elaborate(t, g, target);
        final e = _elaborate(t, g, null);
        final type = typeOf(e);
        final rank = _numericRank(type);
        return rank != null && rank < targetRank ? _cast(e, type, target)! : e;
      }

      a = side(left);
      b = op == '^' ? _elaborate(right, g, _c('Nat')) : side(right);
      carrier = target;
    } else {
      if (left is! _Num) {
        a = _elaborate(left, g, null);
        carrier = typeOf(a);
      }
      if (op == '^') {
        // The exponent is a natural number.
        b = _elaborate(right, g, _c('Nat'));
      } else if (carrier == null && right is! _Num) {
        b = _elaborate(right, g, null);
        carrier = typeOf(b);
      }
    }
    carrier ??= arithmetic && expected != null
        ? tc.whnf(_subst(expected))
        : _c('Nat');
    // A bare name at a number type is elaborated on its own: it may be a
    // smaller number, cast below (checked against the carrier, it would be
    // refused first).
    final numeric = _numericRank(carrier) != null;
    a ??= _elaborate(left, g, numeric && left is _Name ? null : carrier);
    b ??= _elaborate(right, g, numeric && right is _Name ? null : carrier);
    // Lean's `binop%`: operands of ℕ, ℤ and ℝ meet at the larger type,
    // the smaller cast (`(N : ℝ) ≤ n` is `↑N ≤ ↑n`). Lean puts the casts at
    // the leaves, so only a name is cast here: a compound side would be
    // cast whole, a different term.
    if (op != '^') {
      final ta = typeOf(a), tb = typeOf(b);
      final ra = _numericRank(ta), rb = _numericRank(tb);
      if (ra != null && rb != null && ra != rb) {
        if (ra < rb && left is _Name) {
          a = _cast(a, ta, tb)!;
          carrier = tb;
        } else if (rb < ra && right is _Name) {
          b = _cast(b, tb, ta)!;
          carrier = ta;
        }
      }
    }
    if (!_unify(typeOf(a), carrier) ||
        (op != '^' && !_unify(typeOf(b), carrier))) {
      throw const _Unsupported('an operation on operands of different types');
    }
    carrier = _subst(carrier);
    switch (op) {
      case '=' || '≠':
        final sort = tc.whnf(_inferType(carrier));
        if (sort is! Sort) throw const _Unsupported('= at a non-type');
        return mkApp(
          Const(KName.parse(op == '=' ? 'Eq' : 'Ne'), [sort.level]),
          [carrier, a, b],
        );
    }
    final name = carrier is Const ? '${carrier.name}' : '';
    final instance = _instances[(name, op)];
    if (instance == null) throw _Unsupported('`$op` at this type');
    final result = instance(carrier, a, b);
    if (arithmetic && expected != null && !_unify(carrier, expected)) {
      throw const _Unsupported('arithmetic at another type');
    }
    return result;
  }

  /// `-t` at ℤ (`@Neg.neg ℤ Int.instNegInt t`) or ℝ (`Real.instNeg`), as
  /// the native elaborator writes them: the operand at [expected] when
  /// that is a number type (a numeral takes it), else at its own type.
  /// For [_elaborate]'s [_NegTerm] case.
  Expr _negation(_Term operand, _Goal g, Expr? expected) {
    final target = expected == null ? null : tc.whnf(_subst(expected));
    final t = _elaborate(
      operand,
      g,
      target != null && _numericRank(target) != null ? target : null,
    );
    final type = tc.whnf(_subst(_inferType(_subst(t))));
    final instance = switch (type is Const ? '${type.name}' : '') {
      'Int' => 'Int.instNegInt',
      'Real' => 'Real.instNeg',
      _ => throw const _Unsupported('negation outside ℤ and ℝ'),
    };
    return mkApp(_c('Neg.neg', [Level.zero]), [type, _c(instance), t]);
  }

  /// `@HAdd.hAdd T T T (@instHAdd T inst) a b` and the like: Lean's
  /// homogeneous operator [cls] (`HAdd`) at [type], by [inst].
  static Expr _homogeneous(String cls, Expr type, Expr inst, Expr a, Expr b) =>
      mkApp(
        _c('$cls.h${cls.substring(1)}', [Level.zero, Level.zero, Level.zero]),
        [
          type,
          type,
          type,
          mkApp(_c('inst$cls', [Level.zero]), [type, inst]),
          a,
          b,
        ],
      );

  /// `@R T inst a b` (`LE.le`, `LT.lt`, `GE.ge`, `GT.gt`, `Dvd.dvd`).
  static Expr _relation(String r, Expr type, Expr inst, Expr a, Expr b) =>
      mkApp(_c(r, [Level.zero]), [type, inst, a, b]);

  /// `a ^ n` at [type] by the `Pow T ℕ` instance [pow]: `@HPow.hPow T ℕ T
  /// (@instHPow T ℕ pow) a n`.
  static Expr _power(Expr type, Expr pow, Expr a, Expr n) =>
      mkApp(_c('HPow.hPow', [Level.zero, Level.zero, Level.zero]), [
        type,
        _c('Nat'),
        type,
        mkApp(_c('instHPow', [Level.zero, Level.zero]), [type, _c('Nat'), pow]),
        a,
        n,
      ]);

  /// The operators [_operation] writes at each carrier (ℕ, ℤ, ℝ), as the
  /// native elaborator writes them (`native_elaborator.dart`'s `_binary`,
  /// `_intBinary`, `_realBinary`): the two must agree, or a hypothesis a
  /// tactic states would not unify with the statement's.
  static final Map<(String, String), Expr Function(Expr, Expr, Expr)>
  _instances = {
    for (final (carrier, add, sub, mul, div, mod, le, lt, dvd, pow) in [
      (
        'Nat',
        _c('instAddNat'),
        _c('instSubNat'),
        _c('instMulNat'),
        _c('Nat.instDiv'),
        _c('Nat.instMod'),
        _c('instLENat'),
        _c('instLTNat'),
        _c('Nat.instDvd'),
        mkApp(_c('instPowNat', [Level.zero]), [_c('Nat'), _c('instNatPowNat')]),
      ),
      (
        'Int',
        _c('Int.instAdd'),
        _c('Int.instSub'),
        _c('Int.instMul'),
        _c('Int.instDiv'),
        _c('Int.instMod'),
        _c('Int.instLEInt'),
        _c('Int.instLTInt'),
        _c('Int.instDvd'),
        mkApp(_c('instPowNat', [Level.zero]), [
          _c('Int'),
          _c('Int.instNatPow'),
        ]),
      ),
      (
        'Real',
        _c('Real.instAdd'),
        _c('Real.instSub'),
        _c('Real.instMul'),
        mkApp(_c('DivInvMonoid.toDiv', [Level.zero]), [
          _c('Real'),
          _c('Real.instDivInvMonoid'),
        ]),
        null,
        _c('Real.instLE'),
        _c('Real.instLT'),
        null,
        mkApp(_c('NPow.toPow', [Level.zero]), [
          _c('Real'),
          mkApp(_c('Monoid.toNPow', [Level.zero]), [
            _c('Real'),
            _c('Real.instMonoid'),
          ]),
        ]),
      ),
    ]) ...{
      (carrier, '+'): (t, a, b) => _homogeneous('HAdd', t, add, a, b),
      (carrier, '-'): (t, a, b) => _homogeneous('HSub', t, sub, a, b),
      (carrier, '*'): (t, a, b) => _homogeneous('HMul', t, mul, a, b),
      (carrier, '/'): (t, a, b) => _homogeneous('HDiv', t, div, a, b),
      if (mod != null)
        (carrier, '%'): (t, a, b) => _homogeneous('HMod', t, mod, a, b),
      (carrier, '≤'): (t, a, b) => _relation('LE.le', t, le, a, b),
      (carrier, '<'): (t, a, b) => _relation('LT.lt', t, lt, a, b),
      (carrier, '≥'): (t, a, b) => _relation('GE.ge', t, le, a, b),
      (carrier, '>'): (t, a, b) => _relation('GT.gt', t, lt, a, b),
      if (dvd != null)
        (carrier, '∣'): (t, a, b) => _relation('Dvd.dvd', t, dvd, a, b),
      (carrier, '^'): (t, a, b) => _power(t, pow, a, b),
    },
  };

  /// `⟨a, b, …⟩` at [expected]: its one constructor, the parameters from
  /// [expected], the fields from the items (the last field taking the rest
  /// as a nested `⟨…⟩`, as Lean flattens them).
  Expr _anonymous(List<_Term> items, _Goal g, Expr expected) {
    final target = _betaHead(tc.whnf(_subst(expected)));
    final (h, xs) = appSpine(target);
    final ind = h is Const ? env[h.name] : null;
    if (h is! Const || ind is! InductiveDecl || ind.ctors.length != 1) {
      throw _Unsupported(
        'a ⟨…⟩ term at ${h is Const ? h.name : 'a non-structure'}',
      );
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
      if (!_unify(_inferType(_subst(a)), fieldType)) {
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
    final List<(Expr, Expr, Expr?)> candidates;
    final String label;
    var explicit = false;
    if (fn is _FieldTerm) {
      // `(t).f args`: dot notation on the elaborated term.
      final object = _subst(_elaborate(fn.object, g, null));
      candidates = _dot(object, _subst(_inferType(object)), fn.field);
      if (candidates.isEmpty) throw _Unsupported('no field ${fn.field}');
      label = '.${fn.field}';
    } else if (fn is _Name) {
      // `@f`: every binder takes an argument; `_root_.` names the root.
      explicit = fn.name.startsWith('@');
      var name = explicit ? fn.name.substring(1) : fn.name;
      if (name.startsWith('_root_.')) name = name.substring(7);
      // Each thing the name may denote, in order, until one elaborates: a
      // Mathlib lemma with instance arguments (`mul_self_nonneg`, no
      // instance search here) gives way to its ℝ fact.
      candidates = _resolve(name, g);
      label = fn.name;
    } else {
      throw const _Unsupported('a function that is not a name');
    }
    _Unsupported? last;
    for (final c in candidates) {
      final saved = _saveMetas();
      try {
        return _applyTo(c, args, g, expected, explicit: explicit);
      } on _Unsupported catch (e) {
        _restoreMetas(saved);
        // Which application failed, for the message.
        last = e.reason.startsWith('`')
            ? e
            : _Unsupported('`$label`: ${e.reason}');
      }
    }
    throw last ?? _Unsupported('unknown name $label');
  }

  /// [_application] with the head [resolved] (one of [_resolve]'s).
  Expr _applyTo(
    (Expr, Expr, Expr?) resolved,
    List<_Term> args,
    _Goal g,
    Expr? expected, {
    bool explicit = false,
  }) {
    final allExplicit = explicit;
    // The instance-implicit arguments, synthesized at the end if
    // unification leaves them open.
    final instances = <FVar>[];
    // The `fun` arguments postponed (each with the metavariable standing
    // for it), elaborated once the expected type is unified.
    final deferred = <(FVar, _Term)>[];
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
      // With `@f`, every binder takes the next argument (while any).
      final explicit =
          pi.info == BinderInfo.defaultInfo || (allExplicit && more);
      if (!explicit) {
        final m = _newMeta(pi.type);
        if (pi.info == BinderInfo.instImplicit) instances.add(m);
        f = App(f, m);
        type = instantiate1(pi.body, m);
        continue;
      }
      final Expr a;
      if (pending != null) {
        a = pending;
        pending = null;
      } else if (queue.firstOrNull case _BinderTerm(kind: 'fun', type: null)
          when _hasMeta(_subst(pi.type))) {
        // `fun x hx => …` at a binder type still open (`∀ i ∈ ?t, …`):
        // postponed, as Lean does, until the result's unification with
        // the expected type fixes it; a metavariable stands for it.
        final m = _newMeta(_subst(pi.type));
        deferred.add((m, queue.removeAt(0)));
        a = m;
      } else if (queue.firstOrNull is _Num &&
          _subst(pi.type) is FVar &&
          _metasResolved.containsKey((_subst(pi.type) as FVar).id)) {
        // A numeral at a type still open (since 0.35.0: `min 1 (ε / …)`,
        // `min`'s `α`): postponed like a `fun`, so a later argument fixes
        // the type (ℝ) rather than the numeral defaulting it to ℕ.
        final m = _newMeta(_subst(pi.type));
        deferred.add((m, queue.removeAt(0)));
        a = m;
      } else if (queue.isNotEmpty) {
        a = _elaborate(queue.removeAt(0), g, _subst(pi.type));
      } else {
        break;
      }
      if (!_unify(_inferType(_subst(a)), _subst(pi.type))) {
        throw const _Unsupported('an argument of another type');
      }
      f = App(f, a);
      type = instantiate1(pi.body, a);
    }
    if (queue.isNotEmpty || pending != null) {
      throw const _Unsupported('too many arguments');
    }
    // Instance arguments whose class the arguments fixed (`[InvolutiveInv
    // G]` once `a : G` is in): synthesized now, as Lean does, before the
    // result is unified with the expected type (a projection over an open
    // instance would not unify); the rest once that unification fixed
    // theirs.
    _synthesize(instances, g);
    if (expected != null && !_unify(type, expected)) {
      throw const _Unsupported('a term of another type');
    }
    _synthesize(instances, g);
    for (final (m, term) in deferred) {
      final at = _subst(tc.localOf(m).type);
      final value = _elaborate(term, g, at);
      if (!_unify(m, value)) {
        throw const _Unsupported('an argument of another type');
      }
    }
    if (deferred.isNotEmpty) _synthesize(instances, g);
    // Still open with their class known (`[PosMulMono ℝ]`, which the
    // resolver does not find): this candidate fails, and the next (an ℝ
    // fact) may do. Open because their class is not known yet (a rule
    // elaborated without arguments, `rw [mul_one]`): synthesized later,
    // once matching fixes it ([_runPostponed]); a finished term must not
    // keep one.
    for (final m in instances) {
      if (_metasResolved[m.id] != null) continue;
      final cls = _subst(tc.localOf(m).type);
      if (!_hasMeta(cls) && !_hasLevelMeta(cls)) {
        throw const _Unsupported('no instance found');
      }
      _pendingInstances.add((m, g));
    }
    return f;
  }

  /// Synthesizes the pending instances whose class has no metavariable
  /// left; whether any was. For [_unifyCore] (guarded against re-entry:
  /// synthesis assigns, and assigning unifies types).
  bool _synthesizeReady() {
    if (_synthesizing) return false;
    _synthesizing = true;
    try {
      var any = false;
      for (final (m, g) in [..._pendingInstances]) {
        if (_metasResolved[m.id] != null) continue;
        final cls = _subst(tc.localOf(m).type);
        if (_hasMeta(cls) || _hasLevelMeta(cls)) continue;
        _synthesize([m], g);
        if (_metasResolved[m.id] != null) any = true;
      }
      return any;
    } finally {
      _synthesizing = false;
    }
  }

  /// Whether [_synthesizeReady] is running (it unifies, through [_assign]).
  var _synthesizing = false;

  /// The instance arguments left open when their application was
  /// elaborated, each with its goal (whose hypotheses are the local
  /// instances): [_runPostponed] synthesizes them.
  final List<(FVar, _Goal)> _pendingInstances = [];

  /// The instance resolver of [env] ([NativeInstances.of], shared across
  /// runs: its indexes of parent projections and global instances).
  late final NativeInstances _instancesResolved = NativeInstances.of(env);

  /// [g]'s hypotheses as the resolver's local instances, each with its
  /// type, innermost first (as Lean tries them). For [_synthesize] and
  /// class numerals.
  List<(Expr, Expr)> _localsOf(_Goal g) => [
    for (final h in g.context.reversed) (h, _subst(tc.localOf(h).type)),
  ];

  /// Synthesizes each of the instance metavariables [instances] still open
  /// whose class has no metavariable left: from [g]'s hypotheses and the
  /// global instances ([NativeInstances]). For [_applyTo].
  void _synthesize(List<FVar> instances, _Goal g) {
    for (final m in instances) {
      if (_metasResolved[m.id] != null) continue;
      final cls = _subst(tc.localOf(m).type);
      if (_hasMeta(cls) || _hasLevelMeta(cls)) continue;
      final found = _instancesResolved.resolve(cls, _localsOf(g));
      if (found != null) _assign(m, found);
    }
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
        final found = _dot(object, _subst(tc.localOf(object).type), field);
        if (found.isNotEmpty) return found;
      }
      // `h.2.1`: projections in a chain (since 0.32.0), each part a field
      // number of the one before (`h : a ∧ b ∧ c`, `h.2.1 : b`).
      if (object != null &&
          field.split('.').every((p) => RegExp(r'^\d+$').hasMatch(p))) {
        Expr value = object;
        Expr? type = _subst(tc.localOf(object).type);
        for (final part in field.split('.')) {
          final found = _dot(value, type!, part);
          if (found.isEmpty || found.first.$3 != null) {
            type = null;
            break;
          }
          (value, type, _) = found.first;
          type = _subst(type);
        }
        if (type != null) return [(value, type, null)];
      }
    }
    // `c.f` on a constant (`Nat.prime_def.symm`): the constant's leading
    // implicit arguments as metavariables, then dot notation on it.
    final last = name.lastIndexOf('.');
    if (last > 0) {
      final prefix = name.substring(0, last);
      // Every constant the prefix may denote, in order: Mathlib's
      // `abs_lt.mp` (instance arguments) must give way to its ℝ fact's.
      final all = <(Expr, Expr, Expr?)>[];
      for (final c in _constants(prefix)) {
        final d = env[c]!;
        final levels = [for (final _ in d.levelParams) _newLevelMeta()];
        Expr object = Const(c, levels);
        var type = instantiateLevels(d.type, d.levelParams, levels);
        while (type is Pi && type.info != BinderInfo.defaultInfo) {
          final m = _newMeta(type.type);
          object = App(object, m);
          type = instantiate1(type.body, m);
        }
        all.addAll(_dot(object, type, name.substring(last + 1)));
      }
      if (all.isNotEmpty) return all;
    }
    throw _Unsupported('unknown name $name');
  }

  /// Dot notation `o.f` on [object] of [objectType]: `o.1` a field of the
  /// structure the type reduces to; `o.f` the constant `T.f` in the
  /// namespace of the type's head, looked up as written first (`h : a ≠ b`
  /// finds `Ne.symm`, before `Ne` unfolds to a Π), then one unfolding at a
  /// time, as Lean's lookup goes; [object] is its first explicit argument.
  /// Empty when none is found. For [_resolve] and `(t).f` ([_FieldTerm]).
  List<(Expr, Expr, Expr?)> _dot(Expr object, Expr objectType, String field) {
    final index = int.tryParse(field);
    if (index != null && index > 0) {
      final (h, _) = appSpine(tc.whnf(objectType));
      if (h is Const) {
        final p = Proj(h.name, index - 1, object);
        return [(p, _inferType(p), null)];
      }
      return const [];
    }
    Expr? t = objectType;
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
    return const [];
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
      ?_exported[name],
      'ProofLang.Native.Real.$name',
      // Since 0.45.0: ℝ facts whose names the ℕ ones take (`le_max_left`).
      'ProofLang.Native.Real.atReal.$name',
    ])
      if (env[KName.parse(candidate)] != null) KName.parse(candidate),
  ];

  /// The names `Init` and Mathlib export from a class to the root (`export
  /// Max (max)`): `max a b` is `Max.max a b`; since 0.44.0 `sSup S` is
  /// `SupSet.sSup S` (`export SupSet (sSup)`), `sInf` likewise. For
  /// [_constants].
  static const _exported = {
    'max': 'Max.max',
    'min': 'Min.min',
    'sSup': 'SupSet.sSup',
    'sInf': 'InfSet.sInf',
  };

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
  ///
  /// The snapshot covers everything an attempt changes: the assignments,
  /// the postponed `by` blocks, and the binders retyped in [tc]
  /// ([_retypes], undone in reverse).
  _MetaState _saveMetas() => (
    Map.of(_metasResolved),
    Map.of(_levelMetasResolved),
    [..._postponed],
    _retypes.length,
    _pendingInstances.length,
  );

  /// The assignments back to [s] (from [_saveMetas]), with the postponed
  /// blocks and the binders' types as they were then.
  void _restoreMetas(_MetaState s) {
    _metasResolved
      ..clear()
      ..addAll(s.$1);
    _levelMetasResolved
      ..clear()
      ..addAll(s.$2);
    _postponed
      ..clear()
      ..addAll(s.$3);
    while (_retypes.length > s.$4) {
      final (x, type) = _retypes.removeLast();
      tc.retypeLocal(x, type);
    }
    // The instances an abandoned attempt left pending: not to be solved
    // (their metavariables are gone with it).
    if (_pendingInstances.length > s.$5) _pendingInstances.length = s.$5;
  }

  /// Each binder retyped in [tc] once its metavariable type was solved
  /// ([_assign]), with its type before: what [_restoreMetas] undoes when
  /// the attempt that solved it is abandoned (the checker's context is
  /// not rolled back by itself).
  final List<(FVar, Expr)> _retypes = [];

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

  /// Whether the level [l] mentions a universe metavariable. For
  /// [_hasLevelMeta], and a rewrite's levels (read before matching solved
  /// them).
  bool _levelMentionsMeta(Level l) => switch (l) {
    LParam(:final name) => _levelMetasResolved.containsKey(name),
    LSucc(:final of) => _levelMentionsMeta(of),
    LMax(:final a, :final b) ||
    LIMax(:final a, :final b) => _levelMentionsMeta(a) || _levelMentionsMeta(b),
    _ => false,
  };

  /// Whether [e] mentions a universe metavariable (in a constant's levels
  /// or a sort): [_hasMeta] for levels, with the same uses, and `apply`'s.
  bool _hasLevelMeta(Expr e) {
    if (_levelMetasResolved.isEmpty) return false;
    var found = false;
    final level = _levelMentionsMeta;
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
    // A pending instance whose class unification has just fixed (`?inst :
    // MulOneClass ?M` once `?M := G`): synthesized now, so instance
    // arguments compare as closed terms (by definitional equality, their
    // projection paths may differ) instead of failing on a projection of
    // an unknown instance.
    if (_pendingInstances.isNotEmpty && _synthesizeReady()) {
      a = _subst(a);
      b = _subst(b);
    }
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
    // Different heads: unfold one (the one that unfolds), and retry.
    if (depth < 8) {
      final ua = _unfoldHead(a), ub = _unfoldHead(b);
      final saved = _saveMetas();
      if (ua != null && (ub == null || _height(ha) >= _height(hb))) {
        if (_unifyCore(ua, b, depth + 1)) return true;
      } else if (ub != null) {
        if (_unifyCore(a, ub, depth + 1)) return true;
      }
      _restoreMetas(saved);
    }
    // Last, the first-order approximation (since 0.45.0), as Lean's
    // unifier tries: `?f a₁ … aₖ =?= g b₁ … bₙ` (not a pattern: an
    // argument a metavariable, `|?u ?k| ≤ …` against `|u b| ≤ …`) as `?f
    // := g b₁ … bₙ₋ₖ` and `aᵢ =?= bₙ₋ₖ₊ᵢ`. After unfolding, so it takes
    // only what would otherwise fail. Before, `?u ?k` held only where
    // unfolding reached a side that fixed `?u` first, so it hung on the
    // order the statement declared its variables in.
    return _firstOrder(ha, xa, hb, xb, depth) ||
        _firstOrder(hb, xb, ha, xa, depth);
  }

  /// [_unifyCore]'s first-order approximation: the unassigned
  /// metavariable [h] applied to [xs] against [g] applied to [ys] (at
  /// least as many): `h := g ys[0 … n−k)` and the last `k` of [ys]
  /// unified with [xs] in turn. False, with every assignment undone, when
  /// any part does not unify.
  bool _firstOrder(Expr h, List<Expr> xs, Expr g, List<Expr> ys, int depth) {
    if (xs.isEmpty || !_isMeta(h) || ys.length < xs.length) return false;
    final saved = _saveMetas();
    final split = ys.length - xs.length;
    var ok = _assign(h as FVar, mkApp(g, ys.sublist(0, split)));
    for (var i = 0; ok && i < xs.length; i++) {
      ok = _unifyCore(xs[i], ys[split + i], depth);
    }
    if (!ok) _restoreMetas(saved);
    return ok;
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
      vType = _inferType(_subst(v));
    } on KernelError {
      // Not typable yet (other metavariables pending): the kernel checks
      // the finished term anyway.
      return true;
    }
    if (_unifyCore(_subst(tc.localOf(m).type), vType, 0)) {
      // Binders whose type mentioned it now have their real type.
      for (final x in _openTypedLocals) {
        final type = tc.localOf(x).type;
        if (_mentionsFVar(type, m)) {
          _retypes.add((x, type));
          tc.retypeLocal(x, _subst(type));
        }
      }
      return true;
    }
    _metasResolved[m.id] = null;
    return false;
  }

  /// Whether the closed [proof] proves the closed [statement], by a fresh
  /// checking type checker (bounded). For [_finish]: the prover is
  /// untrusted, and its occasional ill-typed proof must not stand for a
  /// goal (the kernel would reject the whole block at the end).
  bool _checks(Expr proof, Expr statement) {
    final checker = TypeChecker(env, fuel: 20000000);
    try {
      return checker.isDefEq(checker.infer(proof), statement);
    } on KernelError {
      return false;
    } on StackOverflowError {
      return false;
    }
  }

  /// The type of [e], inferred without checking it (`inferOnly`): terms
  /// here carry universe metavariables (`?u`), which a checking inference
  /// rejects as undeclared parameters, and nothing here is trusted (the
  /// finished proof goes to the kernel). Every inference of the engine.
  Expr _inferType(Expr e) => tc.infer(e, inferOnly: true);

  /// The binders made with a metavariable type (`∀ d, …` without `: T`):
  /// [_assign] gives them their type as it is solved, so the checker can
  /// type the terms that mention them.
  final List<FVar> _openTypedLocals = [];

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

  /// [e] with its head β-redexes reduced (`(λ x, b) a` → `b[a]`; [a] may
  /// be open, see `instantiate1Open`: a β-redex inside a binder, `motive
  /// m` in an eliminator's `∀ m, …`, would capture variables otherwise).
  static Expr _betaHead(Expr e) {
    var (h, xs) = appSpine(e);
    var changed = false;
    while (h is Lam && xs.isNotEmpty) {
      h = instantiate1Open(h.body, xs.first);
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
