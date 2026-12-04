// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

part of 'ast.dart';

/// A name as written at a declaration or field site, with its own span so
/// tools can point at exactly the name.
final class Identifier extends AstNode {
  final String name;

  const Identifier(super.span, this.name);

  @override
  Map<String, Object?> get fields => {'name': name};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitIdentifier(this);
}

/// A dotted name such as `Foundations.Sets`.
final class QualifiedName extends AstNode {
  final List<Identifier> parts;

  /// Written as a string (since 0.64.0, an extern's Lean name only:
  /// `"Bool.true"`), for a name with a part that is no ProofLang
  /// identifier (`true` is a keyword). The printer writes the string form
  /// exactly when this is set; the importer sets it when needed.
  final bool quoted;

  QualifiedName(super.span, List<Identifier> parts, {this.quoted = false})
    : parts = _frozen(parts);

  String get dotted => parts.map((p) => p.name).join('.');

  @override
  Map<String, Object?> get fields => {
    'parts': parts,
    if (quoted) 'quoted': true,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitQualifiedName(this);
}

final class ModuleHeader extends AstNode {
  final QualifiedName name;

  const ModuleHeader(super.span, this.name);

  @override
  Map<String, Object?> get fields => {'name': name};

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitModuleHeader(this);
}

/// `import A.B` (a ProofLang module), or `import lean A.B` (a Lean module
/// the generated Lean must import — e.g. for a lemma a `by:` proof uses).
final class ImportDecl extends AstNode {
  final QualifiedName name;

  /// Whether this is an `import lean …` directive.
  final bool isLean;

  const ImportDecl(super.span, this.name, {this.isLean = false});

  @override
  Map<String, Object?> get fields => {
    'name': name,
    // Only present for `import lean`, so other imports' dumps are unchanged.
    if (isLean) 'lean': true,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitImportDecl(this);
}

/// The root of one `.prooflang` file.
final class AstModule extends AstNode {
  final ModuleHeader? header;
  final List<ImportDecl> imports;
  final List<Declaration> declarations;

  AstModule(
    super.span, {
    this.header,
    List<ImportDecl> imports = const [],
    List<Declaration> declarations = const [],
  }) : imports = _frozen(imports),
       declarations = _frozen(declarations);

  @override
  Map<String, Object?> get fields => {
    'header': header,
    'imports': imports,
    'declarations': declarations,
  };

  @override
  R accept<R>(AstVisitor<R> visitor) => visitor.visitModule(this);
}
