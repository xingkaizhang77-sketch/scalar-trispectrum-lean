#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Use the caller's Lean installation. An explicit bin directory overrides it.
if [ -n "${SCP_LEAN_BIN:-}" ]; then
    PATH="$SCP_LEAN_BIN:$PATH"
elif ! command -v lake >/dev/null 2>&1; then
    for bindir in "$HOME/.elan/bin" "$HOME/Library/Caches/ScalarChemicalPotential/appendix-first-4.36.0/toolchain/bin"; do
        if [ -x "$bindir/lake" ]; then
            PATH="$bindir:$PATH"
            break
        fi
    done
fi
export PATH
if ! command -v lake >/dev/null 2>&1; then
    echo "Lean 4.36.0 and Lake are required. Install elan or set SCP_LEAN_BIN to the toolchain bin directory." >&2
    exit 1
fi
exec python3 -B verify.py --central --negative "$@"
