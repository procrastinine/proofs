#!/usr/bin/env sh
# Run from anywhere after installing elan (the toolchain is pinned in lean-toolchain).
set -eu
cd "$(dirname "$0")"
ruby challenges.rb --check
lake build Quench ComparatorChallenges
lake env lean Audit.lean
ruby manuscript_table.rb --check --audit
lake env lean CheckChallenges.lean
