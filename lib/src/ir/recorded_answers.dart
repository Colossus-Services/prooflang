// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// One question asked while a declaration was worked on, and what the answer
/// was (since 0.156.0).
///
/// An import is checked many times over, each time with little changed. What
/// was made of a declaration is made again the same exactly when every
/// question asked on the way still has the same answer, those answered "there
/// is none" included. So nobody has to say what a declaration depends on: it
/// is written down as it happens ([AnswerRecorder]).
final class RecordedAnswer {
  /// What was asked: a value of the asker's own enum.
  final Enum question;

  /// What it was asked of: a constant or a name.
  final Object subject;

  /// What the answer was. Replaced by a later one found the same, so that the
  /// next comparison is of one object with itself, and the older is freed.
  Object? _answer;

  /// The latest answer found *not* the same, so that the many declarations
  /// that asked this compare it once. Null: none was.
  Object? _differingAnswerCache;

  RecordedAnswer(this.question, this.subject, this._answer);

  /// Whether [now], today's answer, is what was recorded, by [same].
  bool holds(Object? now, bool Function(Object? a, Object? b) same) {
    if (identical(now, _answer)) return true;
    if (now != null && identical(now, _differingAnswerCache)) return false;
    if (same(_answer, now)) {
      _answer = now;
      return true;
    }
    _differingAnswerCache = now;
    return false;
  }
}

/// Writes down the questions asked while one declaration after another is
/// worked on, each between [begin] and [end].
final class AnswerRecorder {
  /// The latest [RecordedAnswer] to each question, shared by every declaration
  /// that got that same answer: there are far fewer questions than times they
  /// are asked.
  final Map<Enum, Map<Object, RecordedAnswer>> _latestAnswersCache = {};

  /// Those of the declaration being worked on; null between two.
  Set<RecordedAnswer>? _asked;

  /// Whether a declaration is being worked on.
  bool get isRecording => _asked != null;

  void begin() => _asked = Set.identity();

  /// Everything asked since [begin].
  List<RecordedAnswer> end() {
    final asked = _asked!;
    _asked = null;
    return asked.toList(growable: false);
  }

  /// Writes down that [question] of [subject] was answered [answer].
  void note(Enum question, Object subject, Object? answer) {
    final asked = _asked;
    if (asked == null) return;
    final latest = _latestAnswersCache[question] ??= {};
    var recorded = latest[subject];
    // One question may be answered otherwise later on: a name is unknown until
    // it is declared. A record is made anew at each answer.
    if (recorded == null ||
        !(identical(recorded._answer, answer) ||
            answer is Record && recorded._answer == answer)) {
      recorded = latest[subject] = RecordedAnswer(question, subject, answer);
    }
    asked.add(recorded);
  }
}
