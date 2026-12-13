#!/usr/bin/env ruby
# Make a standalone question for each public theorem in Quench.Headline.Main.
# CheckChallenges.lean independently compares the elaborated statements.
require 'json'

Dir.chdir(__dir__)
abort 'Usage: ruby challenges.rb [--check]' unless [[], ['--check']].include?(ARGV)
prefix = 'Quench.Headline'
defs = File.read('Quench/Headline/Defs.lean')
abort 'Expected only Mathlib imports in Defs' unless
  defs.lines.grep(/^(?:public )?import /).all? { |s| s.match?(/^(?:public )?import Mathlib(?:\.|$)/) }
names = defs.scan(/^(?:abbrev|def) (\w+)/).flatten.map { |n| "#{prefix}.#{n}" }
main = File.read('Quench/Headline/Main.lean')
output = {}
main.scan(%r{^(/-- (?:(?!-/).)*?-/\ntheorem (\w+) .*? := by)$}m) do |heading, name|
  mod = name.split('_').map(&:capitalize).join
  path = "ComparatorChallenges/#{mod}"
  abort "Duplicate question #{path}" if output.key?(path + '.json')
  config = {
    challenge_module: "ComparatorChallenges.#{mod}",
    solution_module: "#{prefix}.Main",
    theorem_names: ["#{prefix}.#{name}"],
    definition_names: names,
    permitted_axioms: %w[propext Quot.sound Classical.choice],
    enable_nanoda: false
  }
  output[path + '.json'] = JSON.pretty_generate(config) + "\n"
  output[path + '.lean'] = defs.sub(/^end Quench\.Headline$/) { |s| "#{heading}\n  sorry\n\n#{s}" }
end
abort 'Use a doc comment and a proof beginning with := by on each public theorem' unless
  output.size == 2 * main.scan(/^theorem /).size && !output.empty?
extra = Dir['ComparatorChallenges/*.{json,lean}'] - output.keys
abort "Unexpected questions: #{extra.join(', ')}" unless extra.empty?
stale = output.reject { |path, text| File.file?(path) && File.read(path) == text }
if ARGV.include?('--check')
  abort "Regenerate with ruby challenges.rb: #{stale.keys.join(', ')}" unless stale.empty?
else
  stale.each { |path, text| File.write(path, text) }
end
puts 'The independent statements and Comparator configurations agree with the headline sources.'
