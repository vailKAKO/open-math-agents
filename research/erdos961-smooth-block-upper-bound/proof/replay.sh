#!/bin/sh
set -eu

unit=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
fc=$(CDPATH= cd -- "${1:?pass the pinned Formal Conjectures checkout}" && pwd)
build="$unit/replay-build"
src="$fc/FormalConjectures/ErdosProblems/961.lean"

cd "$unit"
shasum -a 256 -c PROOF.sha256
printf '%s  %s\n' 1eb27b1c181a9cc81b29da48ba58673b80e62bec5c25239161ffddfdf3d6da45 "$src" |
  shasum -a 256 -c
mkdir -p "$build/FormalConjectures/ErdosProblems"

cd "$fc"
lake env lean -j1 --root="$fc" -o "$build/FormalConjectures/ErdosProblems/961.olean" "$src"
for module in QuantTheta Block Near Far SieveWeights SieveMass Interval IntervalAsymptotic \
  IntermediateCount Intermediate ExactPredicate Controls; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"' \
    sh "$build" -j1 --root="$unit" -o "$build/$module.olean" "$unit/$module.lean"
done
