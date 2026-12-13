#!/usr/bin/env ruby
# Assemble the comparison and its imports as a standalone Lean project.
# Without a destination, compile the sources in a fresh directory using
# only the installed Mathlib and the packages in its manifest.

require 'fileutils'
require 'json'
require 'tmpdir'

abort 'Usage: ruby mathlib_profile.rb [new-directory]' unless ARGV.length <= 1
destination = File.expand_path(ARGV.first) unless ARGV.empty?
Dir.chdir(__dir__)
manifest = JSON.parse(File.read('lake-manifest.json'))
manifest['packages'].reject! { |p| %w[Physlib TauCeti].include?(p['name']) }
mathlib = manifest.fetch('packages').find { |p| p['name'] == 'mathlib' }
abort 'No Mathlib pin' unless mathlib && manifest['packages'].reject { |p| p['inherited'] } == [mathlib]

def collect(name, sources)
  return if sources.key?(name)
  file = "#{name.tr('.', '/')}.lean"
  File.foreach(file) do |line|
    next unless line =~ /^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)/
    dep = Regexp.last_match(1)
    case dep.split('.').first
    when 'Kpz' then collect(dep, sources)
    when 'Mathlib', 'Lean', 'Std', 'Init' then next
    else abort "Unexpected import #{dep} in #{file}"
    end
  end
  sources[name] = file
end

sources = {}
collect('ProfileAudit', sources)

def snapshot(sources, destination)
  sources.each_value do |file|
    target = File.join(destination, file)
    FileUtils.mkdir_p(File.dirname(target))
    FileUtils.cp(file, target)
  end
  FileUtils.cp('lean-toolchain', destination)
end

if destination
  Dir.mkdir(destination)
  snapshot(sources, destination)
  File.write(File.join(destination, 'README.md'), <<~'GUIDE')
    # Open permutation chains and stationary KPZ

    With the pinned Lean toolchain and Mathlib dependencies installed, run `lake build` in this directory. [ProfileAudit.lean](ProfileAudit.lean) checks the imported modules and the axioms of all local declarations.

    For a nonzero, traceless Hermitian charge, [Trace.lean](Kpz/Headline/Trace.lean) constructs the thermodynamic correlation from normalized finite open-chain traces. The absolute value of its rescaled cosine transform is at most one. [TraceResponse.lean](Kpz/Headline/TraceResponse.lean) bounds the error of replacing this response by finite traces uniformly over momentum as the radius grows at least as fast as 128 times the physical time.

    To compare the shapes, weight each correlation at position $j$ by $|x-j/N^2|$ at time $N^3$ and sum over the chain. This gives a height as a function of $x$. The reference height $B$ is defined for every real argument by a [Painlevé II integral](Kpz/Profile/WavePainleveStationary.lean). The proof includes existence and uniqueness of this value, [bounds at rational points](Kpz/Profile/WavePainleveSamples.lean) and [control between the sample points](Kpz/Profile/WaveStationarySeparation.lean).

    If the limiting height differs from the colour curve by at most $0.00155$ on $[0,1.8]$, [StationaryHeight.lean](Kpz/Headline/StationaryHeight.lean) rules out equality with $bB(x/b)$ for any width $b>0$. Assuming the spin scaling estimates, [StationaryResponse.lean](Kpz/Headline/StationaryResponse.lean) transfers this gap to all sufficiently late finite chains. This export uses Mathlib alone. A separate export with the supporting results from TauCeti and Physlib proves the required estimates and the finite-chain conclusion for each fixed $d\ge 10^{250}$.

    Several of the estimates have proofs here that depend only on Mathlib. In particular, [WaveSegmentVariance.lean](Kpz/Profile/WaveSegmentVariance.lean) bounds the trace variance by resampling independent subintervals. This gives the [matrix rectangle comparison](Kpz/Profile/WaveSquareRealization.lean) for the prescribed distribution of the cells. An independent [scalar Schur flow](Kpz/Profile/WaveSchurExistence.lean) gives a [probability law](Kpz/Profile/WaveSchurLaw.lean) and a [kernel on the circle](Kpz/Profile/WaveSchurRepresentation.lean). Its [variance](Kpz/Profile/WaveSchurReadout.lean) can be recovered by differentiating the kernel.

    For a comparison in frequency space using just two limiting measurements, see [TwoMeasurements.lean](Kpz/Headline/TwoMeasurements.lean). This version specifies hypotheses on the reference density, on two limits of weighted traces and on the estimates used to approximate those limits.
  GUIDE
  File.write(File.join(destination, 'lake-manifest.json'), JSON.pretty_generate(manifest) + "\n")
  File.write(File.join(destination, 'lakefile.toml'), <<~TOML)
    name = "kpz"
    version = "0.1.0"
    defaultTargets = ["ProfileAudit"]

    [[require]]
    name = "mathlib"
    git = "#{mathlib['url']}"
    rev = "#{mathlib['rev']}"

    [[lean_lib]]
    name = "Kpz"

    [[lean_lib]]
    name = "ProfileAudit"
  TOML
  puts "Run lake build in #{destination}"
  exit
end

packages = File.expand_path('.lake/packages')
imports = JSON.parse(File.read(File.join(packages, 'mathlib', 'lake-manifest.json')))
names = ['mathlib'] + imports.fetch('packages').map { |p| p['name'] }
libraries = names.map { |pkg| File.join(packages, pkg, '.lake/build/lib/lean') }
Dir.mktmpdir('profile') do |dir|
  snapshot(sources, dir)
  env = { 'LEAN_PATH' => ([dir] + libraries).join(File::PATH_SEPARATOR) }
  sources.each_value.with_index(1) do |file, i|
    out = File.join(dir, file.sub(/\.lean$/, '.olean'))
    FileUtils.mkdir_p(File.dirname(out))
    puts "[#{i}/#{sources.size}] #{file}"
    system(env, 'lean', '-o', out, file, chdir: dir, exception: true)
  end
end
