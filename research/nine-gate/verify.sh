#!/bin/sh
set -eu
work=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$work/../../lean"
lake build PEqualNP.Defs.Represents
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
lake env sh -ec '
  work=$1
  build=$2
  export LEAN_PATH="$build:$LEAN_PATH"
  for name in ResidualCore PackedProgram ResidualWordCoverage ResidualPool PoolTests ResidualOutputs Relabel ResidualWitnesses; do
    printf "Checking %s\n" "$name"
    lean --root="$work" -o "$build/$name.olean" "$work/$name.lean" > "$build/$name.log" 2>&1 || {
      cat "$build/$name.log"
      exit 1
    }
    cat "$build/$name.log"
    if grep -Eq "sorryAx|declaration uses .sorry.|Lean.ofReduceBool" "$build/$name.log"; then exit 1; fi
  done
' proof-work "$work" "$build"
