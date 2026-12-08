#!/usr/bin/env sh
# Run from anywhere after installing elan (the toolchain is pinned in lean-toolchain).
set -eu
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
