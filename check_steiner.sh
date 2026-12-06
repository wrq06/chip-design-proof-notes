#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
shopt -s nullglob
if grep -nwE 'sorry|admit|axiom' "$src"/*.lean; then
  echo 'Unexpected proof placeholder or axiom declaration' >&2
  exit 1
fi
lake env lean --root="$src" -o "$out/SteinerRadius.olean" "$src/SteinerRadius.lean" | tee "$out/SteinerRadius.log"
grep -F "'SteinerSix.seven_radius' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/SteinerRadius.log"
grep -F "'SteinerSix.eight_radius' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/SteinerRadius.log"
python3 "$src/check_radius_obstruction.py"
