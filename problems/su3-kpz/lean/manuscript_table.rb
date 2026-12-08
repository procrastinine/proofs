#!/usr/bin/env ruby
# Regenerates the Lean parts of the manuscript's appendix "Formal verification" from formalization.yaml:
#   * the rows of the table in the appendix "Formal verification", between the two marker lines;
#   * the margin marks \leanok / \leanpart on the \begin{...}\label{...} lines.
# Usage: ruby manuscript_table.rb [--check]
# With --check nothing is written; the exit status is 1 if the manuscript is out of date.
# Uses only the Ruby standard library.
require 'yaml'

here  = File.dirname(File.expand_path(__FILE__))
data  = YAML.load_file(File.join(here, 'formalization.yaml'))
align = data.fetch('alignment')
tex   = File.expand_path(align.fetch('source'), here)
lines = File.read(tex, encoding: 'UTF-8').split("\n", -1)
old   = lines.dup

# Group the entries by label: "lem:K (i)" -> label "lem:K", part "(i)".
groups = {}
align.fetch('statements').each do |s|
  label, part = s.fetch('source').split(' ', 2)
  (groups[label] ||= []) << s.merge('part' => part.to_s)
end

def lean_name(name)
  abort "unexpected declaration name #{name}" unless name.start_with?('Kpz.')
  body = name.sub(/\AKpz\./, '').each_char.map do |ch|
    case ch
    when '_' then '{\char95}\allowbreak '
    when '.' then '.\allowbreak '
    when "'" then '{\char13}'
    when 'Λ' then '$\Lambda$'
    when 'κ' then '$\kappa$'
    when 'γ' then '$\gamma$'
    when /[A-Za-z0-9]/ then ch
    else abort "character #{ch.inspect} in #{name} has no LaTeX form in manuscript_table.rb"
    end
  end.join
  "\\ld{#{body}}"
end

# Margin marks.
head = /\A(\\begin\{\w+\}(?:\[.*\])?\\label\{([^}]*)\})(?:\\leanok|\\leanpart)?\z/
seen = {}
lines.each_with_index do |line, i|
  m = head.match(line) or next
  entries = groups[m[2]]
  mark = ''
  if entries
    seen[m[2]] = true
    status = entries.map { |e| e['status'] }
    mark = if status.all? { |x| x == 'proved' } then '\leanok'
           elsif status.any? { |x| %w[proved partial].include?(x) } then '\leanpart'
           else '' end
    entries.each do |e|
      warn "note: #{e['source']} is at line #{i + 1}, formalization.yaml says #{e['line']}" if e['line'] && e['line'] != i + 1
    end
  end
  lines[i] = m[1] + mark
end
missing = groups.keys.reject { |k| seen[k] }
abort "labels in formalization.yaml not found in the manuscript: #{missing.join(', ')}" unless missing.empty?

# Table rows.
word = { 'proved' => 'full', 'partial' => 'part', 'other-route' => 'route', 'not-formalized' => '---' }
rows = []
groups.each do |label, entries|
  entries.each_with_index do |e, j|
    decl = e['lean'].to_s.split(';').map(&:strip).reject(&:empty?).map { |n| lean_name(n) }.join(', ')
    status = word.fetch(e['status'])
    status = '---' if decl.empty? && e['status'] == 'other-route'
    rows << "#{j.zero? ? "\\cref{#{label}}" : ''} & #{e['part']} & #{status} & #{decl} \\\\"
  end
  rows << '\addlinespace[2pt]'
end
b = lines.index { |l| l.start_with?('% BEGIN LEAN TABLE') }
e = lines.index { |l| l.start_with?('% END LEAN TABLE') }
abort 'the manuscript has no "% BEGIN LEAN TABLE" / "% END LEAN TABLE" marker lines' unless b && e && b < e
lines[(b + 1)...e] = rows

if lines == old
  puts 'manuscript is up to date'
elsif ARGV.include?('--check')
  puts 'manuscript is out of date: run ruby manuscript_table.rb'
  exit 1
else
  File.write(tex, lines.join("\n"))
  puts "updated #{tex}"
end
