#!/usr/bin/env sh
# Run from anywhere after installing elan (the toolchain is pinned in lean-toolchain).
set -eu
cd "$(dirname "$0")"
lake build Kpz ComparatorChallenges
lake env lean Audit.lean
lake env lean CheckStationary.lean
lake env lean CheckChallenges.lean
