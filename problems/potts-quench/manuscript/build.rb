#!/usr/bin/env ruby
# Typeset all editions together, because the two volumes cite one another.
require 'digest'
require 'fileutils'
require 'open3'
require 'tempfile'
require 'tmpdir'

Dir.chdir(__dir__)
abort 'Usage: ruby build.rb' unless ARGV.empty?
abort 'Check formalization.yaml before typesetting.' unless
  system('ruby', '../lean/manuscript_table.rb', '--check')

volumes = %w[potts quenches]
extract = 'critical-potts'
editions = volumes + [extract]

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
  File.read("#{name}.tex").sub('\input{potts/spectrum.tex}') { File.read('potts/spectrum.tex') }.scan(/^\\study\{([^}]+)\}/).flatten.each do |slug|
    abort "Missing chapter link for #{slug}." unless destinations.include?(%("study.#{slug}"))
  end
end

Dir.mktmpdir('potts-editions') do |dir|
  typeset(dir, volumes)
  typeset(dir, [extract])
  editions.each { |name| check_pdf(dir, name) }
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
