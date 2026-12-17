#!/usr/bin/env ruby
# Typeset all editions together, because the volumes cite one another.
require 'digest'
require 'fileutils'
require 'json'
require 'open3'
require 'set'
require 'tempfile'
require 'tmpdir'

Dir.chdir(__dir__)
abort 'Usage: ruby build.rb' unless ARGV.empty?
abort 'Check formalization.yaml before typesetting.' unless
  system('ruby', '../lean/manuscript_table.rb', '--check')

volumes = %w[critical-potts conformal-potts xxz golden-chain]
standalone = %w[currents long-range-ising quantum-ising]
editions = volumes + standalone

def fingerprint(dir, names)
  files = names.product(%w[aux toc out]).map { |n, ext| "#{dir}/#{n}.#{ext}" }
  files.select { |f| File.exist?(f) }.map { |f| Digest::SHA256.file(f).hexdigest }
end

def typeset(dir, names)
  env = { 'TEXINPUTS' => [dir, ENV['TEXINPUTS']].join(File::PATH_SEPARATOR) }
  previous = nil
  8.times do |i|
    names.each do |name|
      puts "Typesetting #{name}, pass #{i + 1}"
      log = "#{dir}/#{name}.run"
      unless system(env, 'pdflatex', '-file-line-error', '-interaction=nonstopmode',
                    '-halt-on-error', "-output-directory=#{dir}", "#{name}.tex",
                    out: log, err: [:child, :out])
        abort File.readlines(log).last(35).join
      end
    end
    current = fingerprint(dir, names)
    return if previous == current
    previous = current
  end
  abort "References did not settle in #{names.join(', ')}."
end

def check_pdf(dir, name)
  log = File.read("#{dir}/#{name}.log")
  errors = log.lines.grep(/undefined|multiply defined|duplicate|Rerun to get|Overfull|^!|destination with the same/i)
  abort "#{name} has typesetting errors.\n#{errors.join}" unless errors.empty?
  pdf = "#{dir}/#{name}.pdf"
  output, ok = Open3.capture2e('qpdf', '--check', pdf)
  abort output unless ok.success?
  text, ok = Open3.capture2e('pdftotext', '-layout', pdf, '-')
  abort "Failed to read #{name}." unless ok.success?
  abort "Unresolved references in #{name}." if text.include?('??')
  front = text.split("\f").first
  abort "Missing contents in #{name}." unless front.include?('Contents') && front.include?('Outlook')
  destinations, ok = Open3.capture2e('pdfinfo', '-dests', pdf)
  abort "Failed to read links in #{name}." unless ok.success?
  chapter_sources = %w[potts/spectrum.tex conformal/long-range-series.tex conformal/long-range-appendices.tex]
  source = File.read("#{name}.tex")
  chapter_sources.each { |path| source = source.sub("\\input{#{path}}") { File.read(path) } }
  source.scan(/^\\study\{([^}]+)\}/).flatten.each do |slug|
    abort "Missing chapter link for #{slug}." unless destinations.include?(%("study.#{slug}"))
  end
  destinations.scan(/"([^"]+)"$/).flatten.to_set
end

# A resolved LaTeX label may point to a chapter in a different PDF.
# Inspect the actual actions so that a stale file name cannot pass.
def check_links(dir, file, targets)
  json, ok = Open3.capture2e('qpdf', '--json', '--json-key=qpdf', "#{dir}/#{file}")
  abort "Cannot read the link actions in #{file}." unless ok.success?
  objects = JSON.parse(json).fetch('qpdf').last
  links = Set.new
  objects.each_value do |obj|
    value = obj['value']
    next unless value.is_a?(Hash)
    action = value.fetch('/A', value)
    next unless action.is_a?(Hash) && %w[/GoTo /GoToR].include?(action['/S'])
    dest = action.fetch('/D')
    other = action['/S'] == '/GoToR' ? action.fetch('/F').delete_prefix('u:') : file
    abort "Unknown PDF #{other} linked from #{file}." unless targets.key?(other)
    next if dest.is_a?(Array)
    dest = dest.delete_prefix('u:')
    abort "Missing #{other} destination #{dest} linked from #{file}." unless targets[other].include?(dest)
    links.add([other, dest]) unless file == other
  end
  puts "Checked #{links.size} distinct destinations in companion papers from #{file}."
end

Dir.mktmpdir('potts-editions') do |dir|
  typeset(dir, volumes)
  typeset(dir, standalone)
  targets = editions.to_h { |name| ["#{name}.pdf", check_pdf(dir, name)] }
  targets.each_key { |file| check_links(dir, file, targets) }
  editions.each do |name|
    Tempfile.create([name, '.pdf'], '.') do |f|
      f.close
      FileUtils.cp("#{dir}/#{name}.pdf", f.path)
      File.chmod(0o644, f.path)
      File.rename(f.path, "#{name}.pdf")
    end
    puts "Updated #{name}.pdf"
  end
end
