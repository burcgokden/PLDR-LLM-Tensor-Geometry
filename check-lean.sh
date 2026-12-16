#!/bin/sh
# Use the toolchain selected by lean-toolchain.
set -eu
cd "$(dirname "$0")"
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
lake build
lake env lean Audit.lean
