#!/bin/sh
set -eu
cd "$(dirname "$0")/lean"
LEAN=${LEAN:-lean}
case "$("$LEAN" --version)" in
  "Lean (version 4.19.0,"*) ;;
  *) echo 'Lean 4.19.0 required' >&2; exit 1 ;;
esac
"$LEAN" -j1 Surplus.lean
