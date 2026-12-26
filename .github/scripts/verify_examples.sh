#!/usr/bin/env bash
# Runs `prooflang verify <folder> <flags>` on the benchmark and on every
# folder of example/lean_to_prooflang, one per core at a time. Fails if any
# of them fails, after running them all. For CI, from the repository's root:
#
#   verify_examples.sh --certify   # with Lean, writing the certificates
#   verify_examples.sh --offline   # without Lean, checking them
set -euo pipefail

# Compiled once: `dart run` would compile the CLI again for each folder. It
# finds the .lean files and library pins shipped in the package through the
# package configuration, which a snapshot has to be given.
snapshot="$(mktemp -d)/prooflang.dill"
packages="$PWD/.dart_tool/package_config.json"
dart compile kernel bin/prooflang.dart -o "$snapshot"
export snapshot packages

# Each folder's output is printed whole when it ends, so that those of
# folders running at once do not mix. xargs exits non-zero if any run did.
printf '%s\n' example/benchmark example/lean_to_prooflang/*/ |
  xargs -P "$(nproc)" -I{} bash -c '
    folder=$1; shift
    status=0
    output=$(dart --packages="$packages" "$snapshot" verify "$folder" "$@" 2>&1) || status=$?
    printf "== verify %s %s: exit %s\n%s\n" "$folder" "$*" "$status" "$output"
    [ "$status" -eq 0 ]
  ' _ {} "$@"
