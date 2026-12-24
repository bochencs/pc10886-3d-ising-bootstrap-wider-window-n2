#!/bin/sh
set -eu
if [ -d "$HOME/.elan/bin" ]; then
  PATH="$HOME/.elan/bin:$PATH"
fi
LEAN_FILE="PC10886.lean"
if [ -n "${MATHLIB_CACHE_DIR:-}" ] && [ -d "$MATHLIB_CACHE_DIR/.lake" ]; then
  ABS_FILE="$(cd "$(dirname "$LEAN_FILE")" && pwd)/$(basename "$LEAN_FILE")"
  (cd "$MATHLIB_CACHE_DIR" && lake env lean -DwarningAsError=true "$ABS_FILE")
else
  lake env lean -DwarningAsError=true "$LEAN_FILE"
fi
