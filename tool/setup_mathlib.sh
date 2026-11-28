#!/bin/sh
# Sets up the shared Mathlib that `prooflang build` / `verify` use, in the
# folder ProofLang finds automatically (README, "Requirements for
# verification"):
#   macOS:  ~/Library/Caches/prooflang/mathlib-v4.36.0
#   Linux:  ${XDG_CACHE_HOME:-~/.cache}/prooflang/mathlib-v4.36.0
#
# Needs `lake` (install Lean with elan). Downloads Mathlib and its prebuilt
# cache (~8 GB on disk); nothing is compiled. Pass a folder to override.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
if [ $# -ge 1 ]; then
  dest=$1
elif [ "$(uname)" = Darwin ]; then
  dest="$HOME/Library/Caches/prooflang/mathlib-v4.36.0"
else
  dest="${XDG_CACHE_HOME:-$HOME/.cache}/prooflang/mathlib-v4.36.0"
fi

mkdir -p "$dest"
cp "$here/mathlib-workspace/lakefile.toml" "$here/mathlib-workspace/lean-toolchain" "$dest/"
cd "$dest"
lake update
lake exe cache get
echo "Mathlib ready at $dest"
