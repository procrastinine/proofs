#!/usr/bin/env ruby
# Generate the margin links and formal statements from formalization.yaml.
# --check never writes files. --audit checks the theorem index from Audit.lean.
require 'yaml'

Dir.chdir(__dir__)
abort 'Usage: ruby manuscript_table.rb [--check] [--audit] [--locate]' unless
  (ARGV - %w[--check --audit --locate]).empty? && !(ARGV.include?('--check') && ARGV.include?('--locate'))

manifest = 'formalization.yaml'
data = YAML.safe_load(File.read(manifest))
papers = data.fetch('sources').select { |s| s['type'] == 'chapter' }.map { |s| s.fetch('id') }
entries = data.fetch('alignment').fetch('statements')
by_paper = entries.group_by { |s| s.fetch('manuscript') }
abort 'Check the list and order of papers in formalization.yaml' unless by_paper.keys == papers

if ARGV.include?('--audit')
  locations = File.readlines('.lake/build/quench-theorems.tsv', chomp: true).to_h { |l| l.split("\t") }
  data.fetch('status').fetch('main_results').each do |item|
    name = item.fetch('declaration')
    mod = item.fetch('file').delete_suffix('.lean').tr('/', '.')
    abort "Check the file for #{name}" unless locations[name] == mod
  end
end

SCOPE = { 'proved' => 'Full', 'partial' => 'Partial', 'other-route' => 'Related', 'not-formalized' => '---' }
MARK = { 'proved' => 'Lean', 'partial' => '(Lean)' }
HEADING = /\A\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[(.*)\])?\\label\{([^}]+)\}\z/
LINK = /\\leanmark\{[^}]*\}\{[^}]*\}/
MACROS = <<~'TEX'.lines.map(&:chomp)
  \usepackage{longtable,array}
  \newcommand{\ld}[1]{{\ttfamily\small #1}}
  \makeatletter
  \newcommand{\leanmark}[2]{\global\setbox\@labels\hbox{\llap{\normalfont\sffamily\scriptsize\hyperlink{lean:#2}{#1}\enspace}\unhbox\@labels}}
  \makeatother
TEX

def names(item)
  item.fetch('lean').split(';').map(&:strip)
end

def check_entry(item, locations)
  label = item.fetch('source')
  declarations = names(item)
  modules = item.fetch('module').split(';').map(&:strip)
  if item.fetch('status') == 'not-formalized'
    abort "Unexpected Lean reference for #{label}" unless declarations.empty? && modules.empty?
    return
  end
  abort "Missing scope or name for #{label}" if declarations.empty? || modules.empty? || item.fetch('note').empty?
  modules.each do |mod|
    abort "Missing module #{mod}" unless File.file?(mod.tr('.', '/') + '.lean')
  end
  return unless locations
  actual = declarations.map { |name| locations.fetch(name) { abort "Unknown public theorem #{name}" } }.uniq
  abort "Expected #{actual.join('; ')} for #{label}" unless modules == actual
end

def lean_name(name)
  abort "Invalid Lean declaration name #{name}" unless /\AQuench\.[A-Za-z0-9_.]+\z/.match?(name)
  body = name.delete_prefix('Quench.').gsub(/[._]/) do |c|
    c == '_' ? '{\char95}\allowbreak ' : '.\allowbreak '
  end
  "\\ld{#{body}}"
end

def note(text)
  abort "Use plain text in the scope note for #{text}" if text.match?(/[\\{}$%#&~^]/)
  text.gsub('_') { '\_' }.gsub('√2') { '$\sqrt{2}$' }.gsub('<') { '$<$' }
end

def table(items)
  result = <<~'TEX'.lines.map(&:chomp)
    In the margin, \textsf{Lean} links to a proof of the stated result
    and \textsf{(Lean)} to a partial result. For each partial result
    we specify what is checked. Names omit the prefix \texttt{Quench.}
    A dash indicates a statement for which this table gives no Lean proof.

    \begin{longtable}{@{}p{.22\textwidth}p{.12\textwidth}>{\raggedright\arraybackslash}p{.59\textwidth}@{}}
    \toprule
    Statement & Scope & Lean declarations\\
    \midrule
    \endfirsthead
    \toprule
    Statement & Scope & Lean declarations\\
    \midrule
    \endhead
    \bottomrule
    \endfoot
  TEX
  items.each do |s|
    label = s.fetch('source')
    status = SCOPE.fetch(s.fetch('status'))
    decls = names(s).map { |d| lean_name(d) }
    decls << '' if decls.empty?
    decls.each_with_index do |name, i|
      head = i.zero? ? "\\hypertarget{lean:#{label}}{\\cref{#{label}}} & #{status}" : ' & '
      result << "#{head} & #{name} \\\\"
    end
    if status == 'Partial'
      result << "\\multicolumn{3}{@{}p{.98\\textwidth}@{}}{\\small #{note(s.fetch('note'))}}\\\\"
    end
    result << '\addlinespace[3pt]'
  end
  result << '\end{longtable}'
end

def replace_block(lines, key, body)
  first = lines.index("% BEGIN LEAN #{key}")
  last = lines.index("% END LEAN #{key}")
  abort "Missing or reversed markers for Lean #{key}" unless first && last && first < last
  lines[(first + 1)...last] = body
end

# Shared sections must have identical statements and scope in each paper.
def scan(path, texts, seen)
  abort "Repeated input of #{path}" if seen[path]
  seen[path] = true
  lines = texts[path] ||= File.read(path).split("\n", -1)
  lines.each_with_index.flat_map do |line, i|
    if (m = /\A\\input\{(chain\/[a-z-]+\.tex)\}\z/.match(line))
      scan("../manuscript/#{m[1]}", texts, seen)
    elsif (m = HEADING.match(line.gsub(LINK, '')))
      [[path, i, m]]
    elsif line.match?(/\\begin\{(?:theorem|lemma|proposition|corollary)\}|\\leanmark\{/) && !line.start_with?('%')
      abort "Expected one labelled statement heading at #{path}:#{i+1}"
    else
      []
    end
  end
end

texts = {}
texts['../manuscript/formal-marks.tex'] = MACROS + ['']
shared = {}
line_numbers = []
by_paper.each do |paper, items|
  heads = scan(paper, texts, {})
  labels = items.map { |s| s.fetch('source') }
  abort "Duplicate labels in #{paper}" unless labels.uniq == labels
  actual = heads.map { |_, _, m| m[3] }
  unless labels == actual
    warn "Only in manuscript: #{actual - labels}. Only in YAML: #{labels - actual}."
    abort "Update formalization.yaml in manuscript order for #{paper}"
  end
  heads.zip(items).each do |(path, i, m), s|
    label = s.fetch('source')
    unless [path, m[1], m[2]] == [s.fetch('fragment', paper), s.fetch('kind'), s['title']]
      abort "Check the file, kind and title of #{label} at #{path}:#{i+1}"
    end
    if s['line'] != i+1 && !ARGV.include?('--locate')
      abort "Moved #{label} to #{path}:#{i+1}. Use ruby manuscript_table.rb --locate to update line numbers."
    end
    line_numbers << i+1
    check_entry(s, locations)
    scope = s.reject { |k,_| k == 'manuscript' }
    key = [path, label]
    abort "Inconsistent entries for #{path} #{label}" if (shared[key] ||= scope) != scope
    mark = MARK[s.fetch('status')]
    texts[path][i] = m[0] + (mark ? "\\leanmark{#{mark}}{#{label}}" : '')
  end
  next if items.all? { |s| s.fetch('status') == 'not-formalized' } && !texts[paper].include?('% BEGIN LEAN TABLE')
  replace_block(texts[paper], 'TABLE', table(items))
end

if ARGV.include?('--locate')
  # Change only line numbers. A new label or a changed scope requires a YAML edit.
  index = 0
  yaml = File.read(manifest).gsub(/^      line: \d+$/) do
    index += 1
    "      line: #{line_numbers.fetch(index-1)}"
  end
  abort 'Check the alignment format' unless index == entries.size
  File.write(manifest, yaml) if yaml != File.read(manifest)
end
changes = texts.transform_values { |v| v.join("\n") }.reject { |path, text| File.exist?(path) && text == File.read(path) }
if ARGV.include?('--check')
  abort "Regenerate the Lean sections of #{changes.keys.join(', ')} with ruby manuscript_table.rb" unless changes.empty?
else
  changes.each { |path, text| File.write(path, text) }
end
puts 'Manuscript labels, margin links and appendices agree with formalization.yaml.'
puts 'Verified the Lean declarations and their modules against the compiled library.' if locations
