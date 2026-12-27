#!/bin/sh
set -eu
cd "$(dirname "$0")/lean"
LEAN=${LEAN:-lean}
case "$("$LEAN" --version)" in
  "Lean (version 4.19.0,"*) ;;
  *) echo 'Lean 4.19.0 required' >&2; exit 1 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
"$LEAN" -j1 -o "$out/Surplus.olean" Surplus.lean
for f in Canonical Menus Ranks; do
  "$LEAN" -j1 "$f.lean"
done
