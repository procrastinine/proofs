#!/usr/bin/env ruby
# Export the import closure of the physical comparison. The smaller
# comparison without supporting libraries is in mathlib_profile.rb.

require 'digest'
require 'fileutils'
require 'json'
require 'tmpdir'

refresh = ARGV.first == '--refresh'
ARGV.shift if refresh
abort 'Usage: ruby physical_profile.rb [--refresh] directory' unless ARGV.length == 1
destination = File.expand_path(ARGV.first)
if refresh
  abort 'Expected an exported project' unless File.file?(File.join(destination, 'PhysicalAudit.lean'))
elsif File.exist?(destination) || File.symlink?(destination)
  abort "Destination exists: #{destination}"
end
Dir.chdir(__dir__)

# Read each support file from the pinned commit, even if the corresponding
# worktree is on a different revision or contains local changes.
class Pinned
  attr_reader :name, :url, :rev

  def initialize(package)
    @name, @url, @rev = package.values_at('name', 'url', 'rev')
    abort "Missing revision for #{@name}" unless @rev&.match?(/\A[0-9a-f]{40}\z/)
    path = File.join('.lake/packages', @name)
    @git = IO.popen(['git', '--no-replace-objects', '-C', path, 'cat-file', '--batch'], 'r+b')
    @git.sync = true
  end

  def read(file)
    @git.puts "#{@rev}:#{file}"
    blob, kind, size = @git.gets.to_s.split
    abort "Missing #{@name}/#{file} at #{@rev}" unless kind == 'blob'
    data = @git.read(Integer(size))
    unless @git.read(1) == "\n" && Digest::SHA1.hexdigest("blob #{size}\0".b + data) == blob
      abort "Cannot verify #{@name}/#{file} at #{@rev}"
    end
    data
  end

  def close
    @git.close
  end
end

HEADER = /^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)/
SUPPORT = { 'TauCeti' => 'TauCeti', 'Physlib' => 'Physlib', 'PhyslibAlpha' => 'Physlib' }.freeze

def collect(name, sources, packages)
  root = name.split('.').first
  return if %w[Mathlib Lean Init Std].include?(root)
  abort "Unknown import #{name}" unless root == 'Kpz' || SUPPORT.key?(root)
  file = "#{name.tr('.', '/')}.lean"
  dest = root == 'Kpz' ? file : "Support/#{file}"
  return if sources.key?(dest)
  data = if root == 'Kpz'
           File.binread(file)
         else
           packages.fetch(SUPPORT.fetch(root)).read(file)
         end
  sources[dest] = data
  data.scan(HEADER) { |dep| collect(dep.first, sources, packages) }
end

manifest = JSON.parse(File.read('lake-manifest.json'))
support = manifest.fetch('packages').select { |pkg| SUPPORT.value?(pkg['name']) }
manifest['packages'] -= support
mathlib = manifest.fetch('packages').find { |p| p['name'] == 'mathlib' }
unless mathlib && manifest['packages'].reject { |p| p['inherited'] } == [mathlib]
  abort 'Expected a single direct dependency on Mathlib'
end

packages = {}
sources = {}
begin
  support.each do |pkg|
    project = Pinned.new(pkg)
    packages[project.name] = project
    license = project.read('LICENSE')
    unless license.include?('Apache License') && license.include?('Version 2.0, January 2004')
      abort "Review the changed license of #{project.name} before exporting"
    end
    sources["Support/#{project.name}.LICENSE"] = license
  end
  sources['CheckStationary.lean'] = File.binread('CheckStationary.lean')
  sources.fetch('CheckStationary.lean').scan(HEADER) { |dep| collect(dep.first, sources, packages) }
ensure
  packages.each_value(&:close)
end

sources['lean-toolchain'] = File.binread('lean-toolchain')
sources['lake-manifest.json'] = JSON.pretty_generate(manifest) + "\n"
sources['lakefile.toml'] = <<~TOML
  name = "kpz"
  version = "0.1.0"
  defaultTargets = ["PhysicalAudit"]

  [[require]]
  name = "mathlib"
  git = "#{mathlib.fetch('url')}"
  rev = "#{mathlib.fetch('rev')}"

  [[lean_lib]]
  name = "Kpz"

  [[lean_lib]]
  name = "CheckStationary"

  [[lean_lib]]
  name = "PhysicalAudit"
TOML

SUPPORT.each_key do |lib|
  next unless sources.keys.any? { |p| p.start_with?("Support/#{lib}/") }
  sources['lakefile.toml'] << <<~TOML

    [[lean_lib]]
    name = "#{lib}"
    srcDir = "Support"
    globs = ["#{lib}.+"]
  TOML
end

sources['PhysicalAudit.lean'] = <<~'LEAN'
  import CheckStationary
  import Lean.Util.CollectAxioms

  /-! Check the physical comparison and its supporting libraries. -/

  #print axioms Kpz.Headline.exchange_not_kpz
  #print axioms Kpz.Headline.exchange_stationary_exclusion
  #print axioms Kpz.Headline.exchange_finite_height_gap
  #print axioms Kpz.Profile.Painleve.stationaryHeight_spec
  #print axioms Kpz.Profile.Painleve.ReferenceIntegral.unique
  #print axioms Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.scalar_variance
  #print axioms Kpz.Headline.exchange_timed_separation
  #print axioms Kpz.Headline.Static.Family.timed
  #print axioms Kpz.Profile.exchange_profile

  open Lean Elab Command

  set_option maxHeartbeats 0 in
  run_cmd do
    let env ← getEnv
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    for root in #[`Kpz, `TauCeti, `Physlib, `PhyslibAlpha] do
      let mut modules : Nat := 0
      let mut theorems : Nat := 0
      for (name, data) in env.header.moduleNames.zip env.header.moduleData do
        if name.getRoot != root then continue
        modules := modules + 1
        for decl in data.constants do
          if let .thmInfo _ := decl then theorems := theorems + 1
          for ax in ← collectAxioms decl.name do
            unless allowed.contains ax do
              throwError "{decl.name} depends on unexpected axiom {ax}"
      if theorems == 0 then throwError "Missing theorems from {root}"
      logInfo m!"Checked {theorems} theorems in {modules} modules of {root}."
LEAN

sources['Support/README.md'] = <<~'GUIDE'
  # Sources of the supporting results

  Each Lean file in this directory is an unchanged copy from one of the revisions below. Its path relative to this directory is its path in the upstream repository. The copies retain their original authorship and copyright notices. The two projects distribute these files under the Apache License, Version 2.0.

GUIDE
packages.each_value do |pkg|
  dirs = SUPPORT.select { |_, name| name == pkg.name }.keys.map { |n| "`#{n}`" }
  sources['Support/README.md'] << <<~GUIDE
    * Files in #{dirs.join(' and ')} come from [#{pkg.name} at `#{pkg.rev}`](#{pkg.url}/tree/#{pkg.rev}). See the [license](#{pkg.name}.LICENSE).

  GUIDE
end

sources['README.md'] = <<~'GUIDE'
  # Comparing a permutation chain with stationary KPZ

  To check the proof, run `lake build` in this directory with the Lean version specified in [lean-toolchain](lean-toolchain). Mathlib is the only direct package dependency. The proof also uses results from TauCeti and Physlib. Their required source files are [included here](Support/README.md) with the original names and licenses. The [audit](PhysicalAudit.lean) checks the axioms of the imported declarations from all three projects.

  Start with [CheckStationary.lean](CheckStationary.lean), where you can read the result in terms of the finite spin correlations. At infinite temperature, take an open permutation chain of radius $n$, with $d\ge 10^{250}$ fixed and any nonzero traceless Hermitian one-site charge. At time $N^3$, let $H(x)$ be the sum of the normalized correlations at sites $j$ weighted by $|x-j/N^2|$. For every sufficiently large $N$, every $n\ge 128N^3$ and every width $b>0$, the proof gives

  $$|H(0)-bB(0)|+|H(bp)-bB(p)|>0.0001465,\qquad p=0.805276134781629.$$

  Here $B$ is the [unique stationary height](Kpz/Profile/WavePainleveStationary.lean) defined by the Painlevé II integral in the Prähofer–Spohn normalization. The comparison uses that formula directly. Its identification with the stationary stochastic KPZ equation is a separate result in the literature. You can find the limiting height and the statements for late times in [TraceStationary.lean](Kpz/Headline/TraceStationary.lean). In particular, `exchange_not_kpz` rules out convergence to $bB(x/b)$ for every fixed width.

  There is also a [Fourier comparison](Kpz/Headline/TraceSeparation.lean) with any continuous, integrable, even, nonnegative density of mass one whose absolute first moment about $x$ agrees with $B(x)$ on $[0,2.31]$. For any width, the error in the transform exceeds $10^{-7}$ somewhere in the rescaled frequency band $[10^{-12},10^5]$. The frequency may depend on the width. This holds for the limiting transform and for all sufficiently late open chains of the sizes above. See [Distinct.lean](Kpz/Headline/Distinct.lean) for the quantifiers.

  To verify the file contents before building, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.
GUIDE

sources['SHA256SUMS'] = sources.keys.sort.map do |path|
  "#{Digest::SHA256.hexdigest(sources.fetch(path))}  #{path}\n"
end.join

# Check the previously exported contents before refreshing. Local edits,
# removed dependencies and a changed toolchain require a new destination.
# A refresh never writes to .lake.
changed = sources
if refresh
  previous = File.readlines(File.join(destination, 'SHA256SUMS'), chomp: true).to_h do |line|
    digest, path = line.split('  ', 2)
    abort 'The module list shrank. Export to a new directory.' unless sources.key?(path)
    target = File.join(destination, path)
    unless File.file?(target) && File.realpath(target) == File.join(File.realpath(destination), path) &&
           Digest::SHA256.file(target).hexdigest == digest
      abort "Previously exported file changed: #{path}"
    end
    [path, digest]
  end
  sources.each_key do |path|
    next if path == 'SHA256SUMS' || previous.key?(path)
    target = File.join(destination, path)
    abort "File already exists: #{path}" if File.exist?(target) || File.symlink?(target)
  end
  changed = sources.reject { |path, data| previous[path] == Digest::SHA256.hexdigest(data) }
  unless (changed.keys & %w[lean-toolchain lake-manifest.json]).empty?
    abort 'The dependency pins changed. Export to a new directory.'
  end
  if changed.keys == ['SHA256SUMS']
    puts 'The export is up to date.'
    exit
  end
end

Dir.mktmpdir('.physical-export-', File.dirname(destination)) do |dir|
  project = File.join(dir, 'kpz')
  changed.each do |path, data|
    target = File.join(project, path)
    FileUtils.mkdir_p(File.dirname(target))
    File.binwrite(target, data)
  end
  if refresh
    changed.each_key do |path|
      target = File.join(destination, path)
      FileUtils.mkdir_p(File.dirname(target))
      File.rename(File.join(project, path), target)
    end
  else
    File.rename(project, destination)
  end
end
puts "Run lake build in #{destination}"
