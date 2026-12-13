#!/bin/sh
# Check every project module and its correspondence with the manuscript.
set -eu
cd "$(dirname "$0")"
lean --version
ruby -rjson -e '
  pin = File.read("lakefile.toml")[/^rev = "([0-9a-f]+)"/, 1]
  lib = JSON.parse(File.read("lake-manifest.json")).fetch("packages").find { |p| p["name"] == "mathlib" }
  abort "Mathlib revision mismatch" unless pin && lib && lib["rev"] == pin
  puts "Mathlib #{pin}"
'
lake build
lake env lean Audit.lean
ruby manuscript_table.rb --check --audit
