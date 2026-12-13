#!/usr/bin/env ruby
# Reproduce the links and the Lean appendix from formalization.yaml.
# --check compares without writing. --audit also checks the Lean environment.
require 'yaml'

Dir.chdir(__dir__)
abort 'Usage: ruby manuscript_table.rb [--check] [--audit]' unless
  (ARGV - %w[--check --audit]).empty?
data = YAML.safe_load(File.read('formalization.yaml'))
alignment = data.fetch('alignment')
source = alignment.fetch('source')
files = File.read(source).scan(/\\input\{(chapters\/[^}]+)\}/).flatten.map do |name|
  File.join(File.dirname(source), name + '.tex')
end
locations = if ARGV.include?('--audit')
  File.readlines('.lake/build/monitored-theorems.tsv', chomp: true).to_h do |line|
    name, mod = line.split("\t")
    [name, mod.tr('.', '/') + '.lean']
  end
end

def names(entry)
  entry.fetch('lean').split('; ')
end

def tex_name(full)
  name = full.delete_prefix('Monitored.')
  abort "Unsupported Lean identifier #{full}" unless name.match?(/\A[A-Za-z0-9._]+\z/)
  name.gsub(/[._]/) { |c| c == '.' ? '.\allowbreak{}' : '\_\allowbreak{}' }
end

def tex_note(note)
  abort "Use plain prose in the correspondence note: #{note}" if note.match?(/[\\{}$%#&~_^]/)
  note
end

def verify(condition, msg)
  abort msg unless condition
end

kinds = %w[theorem proposition lemma corollary extresult definition example remark]
head = /\\begin\{(#{kinds.join('|')})\}/
marker = /\\leanmark\{[^}]+\}\{[^}]+\}/
status = {'proved' => 'full', 'partial' => 'step'}
entries = alignment.fetch('statements')
verify(entries.map { |s| s.fetch('source') }.uniq.length == entries.length, 'Repeated source label')
rows = entries.to_h { |s| [s.fetch('source'), s] }
found = []
mapped = []
used = {}
chapters = []
generated = {}
files.each do |path|
  raw = File.read(path)
  chapter = raw[/^\\chapter.*?\\label\{([^}]+)\}/, 1]
  linked = []
  updated = raw.lines.each_with_index.map do |line, i|
    heading = line.match(head)
    unless heading
      verify(!marker.match?(line), "Misplaced Lean mark at #{path}:#{i+1}")
      next line
    end
    label = line[/\\label\{([^}]+)\}/, 1]
    where = "#{path}:#{i+1}"
    verify(label && chapter && line.scan(head).size == 1, "Expected a single labeled heading at #{where}")
    entry = rows.fetch(label) { abort "Missing YAML entry for #{label} at #{where}" }
    found << label
    verify([entry['manuscript'],entry['line'],entry['kind']] == [path,i+1,heading[1]],
           "Stale location or kind for #{label}, now #{heading[1]} at #{where}")
    state = entry.fetch('status')
    decls = names(entry)
    mods = entry.fetch('module').split('; ')
    line = line.gsub(marker, '')
    if state == 'not-formalized'
      verify(decls.empty? && mods.empty?, "Unexpected Lean names for #{label}")
      next line
    end
    tag = status.fetch(state) { abort "Unknown status for #{label}" }
    verify(!decls.empty? && !mods.empty? && !entry.fetch('note', '').empty?,
           "Missing declaration, module or scope for #{label}")
    mods.each { |f| verify(File.file?(f), "Missing module #{f} for #{label}") }
    decls.each do |name|
      verify(name.start_with?('Monitored.'), "Unexpected declaration #{name}")
      used[name] = true
    end
    if locations
      actual = decls.map { |name| locations.fetch(name) { abort "Unknown public theorem #{name}" } }.uniq
      verify(actual == mods, "Wrong file list for #{label}. Expected #{actual.join('; ')}")
    end
    mapped << state
    linked << entry
    line.sub("\\label{#{label}}") { |s| s + "\\leanmark{#{tag}}{#{label}}" }
  end.join
  chapters << [chapter,linked] unless linked.empty?
  generated[path] = updated if updated != raw
end
verify(found == rows.keys, "Check statement order and obsolete labels: #{(rows.keys-found).join(', ')}")
data.fetch('status').fetch('main_results').each do |e|
  name = e.fetch('declaration')
  verify(used[name], "Headline theorem missing from the correspondence: #{name}")
  verify(!locations || locations[name] == e.fetch('file'), "Wrong headline location for #{name}")
end
tex = +"% Generated from lean/formalization.yaml by lean/manuscript_table.rb.\n"
chapters.each do |chapter, linked|
  tex << "\\proofchapter{#{chapter}}\n"
  linked.each do |e|
    label = e.fetch('source')
    tag = status.fetch(e.fetch('status'))
    tex << "\\proofentry{#{label}}{#{tag}}%\n"
    tex << "  {#{tex_note(e.fetch('note'))}}%\n"
    tex << "  {" + names(e).map { |name| tex_name(name) }.join(",\n   ") + "}\n"
  end
end
appendix = '../manuscript/chapters/lean-entries.tex'
generated[appendix] = tex unless File.file?(appendix) && File.read(appendix) == tex
if ARGV.include?('--check')
  verify(generated.empty?, "Regenerate manuscript links in #{generated.keys.join(', ')}")
else
  generated.each { |file, content| File.write(file, content) }
end
puts "Indexed #{found.length} numbered statements. #{mapped.count('proved')} full correspondences, " \
     "#{mapped.count('partial')} partial correspondences."
puts "Checked #{used.length} referenced public theorem names and their modules." if locations

