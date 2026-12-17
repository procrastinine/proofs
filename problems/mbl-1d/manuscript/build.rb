#!/usr/bin/env ruby
# Typeset the main MBL paper and its four standalone editions.
require 'digest'
require 'fileutils'
require 'open3'
require 'set'
require 'tempfile'
require 'tmpdir'

Dir.chdir(__dir__)
abort 'Usage: ruby build.rb' unless ARGV.empty?

main = %w[mbl]
standalone = %w[ac-conductivity dephasing rare-cuts subdiffusion]
editions = main + standalone

def fingerprint(dir, names)
  files = names.product(%w[aux toc out]).map { |n, ext| "#{dir}/#{n}.#{ext}" }
  files.select { |f| File.exist?(f) }.map { |f| Digest::SHA256.file(f).hexdigest }
end

def typeset(dir, names)
  env = { 'TEXINPUTS' => [dir, ENV['TEXINPUTS']].join(File::PATH_SEPARATOR) }
  previous = nil
  6.times do |i|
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

def local_labels(tex_file)
  labels = Set.new
  queue = [tex_file]
  seen = Set.new
  while (path = queue.shift)
    next if seen.include?(path) || !File.file?(path)
    seen.add(path)
    content = File.read(path)
    content.scan(/\\label\{([^}]+)\}/) { |m| labels.add(m[0]) }
    content.scan(/\\bookpart\{([^}]+)\}/) { |m| labels.add("part:#{m[0]}") }
    content.scan(/\\input\{([^}]+)\}/) do |m|
      inc = m[0].end_with?('.tex') ? m[0] : "#{m[0]}.tex"
      queue << inc unless inc == 'preamble.tex'
    end
  end
  labels
end

def write_filtered_aux(dir, name)
  own = local_labels("#{name}.tex")
  lines = File.readlines("#{dir}/mbl.aux").reject do |line|
    if line =~ /\A\\newlabel\{([^}]+)\}/
      own.include?($1)
    elsif line.start_with?('\bibcite{')
      true
    else
      false
    end
  end
  File.write("#{dir}/mbl-ext-#{name}.aux", lines.join)
end

def check_pdf(dir, name)
  log = File.read("#{dir}/#{name}.log")
  errors = log.lines.grep(/Reference `|Citation `|There were undefined references|multiply defined|Rerun to get|^!/i)
  abort "#{name} has typesetting errors.\n#{errors.join}" unless errors.empty?
  pdf = "#{dir}/#{name}.pdf"
  output, ok = Open3.capture2e('qpdf', '--check', pdf)
  abort output unless ok.success?
  text, ok = Open3.capture2e('pdftotext', '-layout', pdf, '-')
  abort "Failed to read #{name}." unless ok.success?
  abort "Unresolved references in #{name}." if text.include?('??')
  puts "Verified #{name}.pdf"
end

Dir.mktmpdir('mbl-editions') do |dir|
  typeset(dir, main)
  standalone.each { |name| write_filtered_aux(dir, name) }
  typeset(dir, standalone)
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
