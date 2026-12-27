#!/bin/sh
set -eu
LEAN=${LEAN:-lean}
case "$LEAN" in
  /*) ;;
  */*) LEAN="$PWD/$LEAN" ;;
esac
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
trap 'exit 1' HUP INT TERM
cp lean-toolchain lean/*.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD"
version=$("$LEAN" --version)
case "$version" in
  "Lean (version 4.19.0,"*) printf '%s\n' "$version" ;;
  *) echo 'Lean 4.19.0 required' >&2; exit 1 ;;
esac
if LC_ALL=C grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' ./*.lean; then
  echo 'Forbidden construct in Lean source' >&2
  exit 1
else
  [ "$?" -eq 1 ] || exit 1
fi
for module in Surplus Canonical Menus Ranks Tables Size Geometry Events Targets \
  Matching Blocks Padding Flow Paths Columns Advance Values Stages Forward \
  Cursors Cuts Windows Demand Ordering Retention Births Refreshes Backward Local Assign \
  Propagation Weigh Equality Reduction Examples
do
  printf '\nChecking %s.lean\n' "$module"
  "$LEAN" -j1 -o "$module.olean" "$module.lean"
done
for source in ./*.lean; do
  [ -f "${source%.lean}.olean" ] || { echo "Unchecked file $source" >&2; exit 1; }
done
