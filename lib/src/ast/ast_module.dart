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

  QualifiedName(super.span, List<Identifier> parts) : parts = _frozen(parts);

  String get dotted => parts.map((p) => p.name).join('.');

  @override
  Map<String, Object?> get fields => {'parts': parts};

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

final class ImportDecl extends AstNode {
  final QualifiedName name;

  const ImportDecl(super.span, this.name);

  @override
  Map<String, Object?> get fields => {'name': name};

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
