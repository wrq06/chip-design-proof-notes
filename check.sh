#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
if grep -nwE 'sorry|admit|axiom' "$src"/*.lean; then
  echo 'Unexpected placeholder or axiom declaration' >&2
  exit 1
fi
unset LEAN_PATH
lean --root="$src" -o "$out/BorrowedCNOT.olean" "$src/BorrowedCNOT.lean"
for m in MixedWorkspace LineOptimality; do
  LEAN_PATH="$out" lean --root="$src" "$src/$m.lean"
done
for m in TwoPole MomentMatching MomentThreshold TwoPinTransfer ThreeSample; do
  lake env lean --root="$src" "$src/$m.lean"
done

