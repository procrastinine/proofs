# Lean 4 project for the SU(d) permutation chain manuscript

This Lean 4 project accompanies [*Superdiffusion with $z=3/2$ in rational SU($d$) chains*](../manuscript/su3-kpz.pdf) ([LaTeX](../manuscript/su3-kpz.tex)). For the fundamental SU($d$) permutation chain at infinite temperature, the [scaling theorem](Kpz/Headline/Scaling.lean) starts with normalized traces of finite open chains. For each $d\ge2$ all nonzero traceless Hermitian one-site charges have the same limiting correlation. On the scale $x\sim t^{2/3}$ its Fourier transform converges with a power error. Each spatial moment of order $0<\ell\le2$, divided by $t^{2\ell/3}$, tends to a strictly positive finite coefficient determined by this curve. You can read the [proof](Kpz/Headline/Profile.lean) alongside the [statement guide](STATEMENT.md).

For a measurement across one bond the theorem gives the asymptotic variance including its coefficient. At every momentum the current mass at frequencies of magnitude at most $v$ is bounded by $Cv^{2/3}$. There is a matching lower bound for $0<v\le1$ and $|1-e^{ik}|\le\delta v^{2/3}$. Both estimates, the probability limit of the rescaled frequency and the optical coefficient follow in [SharpPhysical.lean](Kpz/Profile/SharpPhysical.lean). For the joint momentum and frequency limit and the current at a single bond, see [ScatterOpticalExchange.lean](Kpz/Profile/ScatterOpticalExchange.lean).

Other results checked here include the SU(d) mixture structure of the transferred charge at infinite temperature, the diffusive transfer variance of the singlet-projector chain and the diffusion constant $r+J^2/r$ of coherent exchange with random swaps. The formal argument for the infinite-temperature transport exponents also applies to chains with a two-eigenvalue Lax family, including the SU(d) chains on exterior powers of $\mathbb C^d$.

## What is checked

For each numbered statement [formalization.yaml](formalization.yaml) gives its status, the Lean declarations and any restrictions. You can look up a printed statement by number in the appendix on formal verification or search the [LaTeX source](../manuscript/su3-kpz.tex) for its label. Where a result has several independent parts, the file may assign a separate entry to each part. The [repository README](../../../README.md#status-of-a-statement) explains the status categories.

For the permutation Hamiltonian at infinite temperature, the proof of `pl:thm:profile` starts from the swap bond with no extra phase or localization hypotheses. Some intermediate estimates on rectangular rows use additional logarithms. The current bounds have no logarithmic losses and the curvature estimate has the explicit constants of `pl:eq:positive`. The same frequency law determines all moments below order $4/3$. Lean also proves the expansion with its finite part at $4/3$, the leading term above $4/3$ and the tests of `pf:cor:constraint`.

For every fixed $d\ge10^{250}$, [`exchange_not_kpz`](Kpz/Headline/TraceStationary.lean) rules out every positive dilation of the stationary KPZ height defined by the Painlevé II formula. In [CheckStationary.lean](CheckStationary.lean) you can read the comparison as a pair of sums of finite spin correlations. The sum of the absolute errors exceeds $0.0001465$ on all sufficiently late open chains of radius at least $128$ times the physical time. The fitted width may depend on both time and radius. The [statement guide](STATEMENT.md#distinguishing-the-stationary-kpz-curve) gives the observable and the exact quantifiers.

The proof uses two height integrals that differ by one weight. Their boundary conditions [determine unique values](Kpz/Profile/WavePainleveStationary.lean), and [certified evaluations](Kpz/Profile/WavePainleveSamples.lean) distinguish the two heights. To pass from the limiting colour integral to a fixed number of colours, the proof controls the change from the Hamiltonian derivative to a [small step in rapidity](Kpz/Headline/TraceFirstStep.lean) and then to [three finite rectangles](Kpz/Headline/TraceSeparation.lean). The [variance estimate](Kpz/Profile/WaveSegmentVariance.lean) follows by replacing short intervals by independent copies. Together with stability of the matrix evolution, this controls the error of the [finite rectangle](Kpz/Headline/TraceRectangle.lean).

A second [comparison at fixed positions](Kpz/Headline/StationaryMixtures.lean) allows a random width of finite mean, independent of a common displacement law. The law need only match the stationary height at the two specified reference points. The comparison applies at sufficiently late times on open chains, uniformly in the distribution of widths. The [statement](STATEMENT.md#mixtures-of-widths) gives the exact hypotheses and constants.

The manuscript lowers the threshold to $d\ge10^{200}$ by comparing spin correlations between two adjacent blocks of equal length. For this test an independent width can have any probability law, even one with infinite mean. Lean [evaluates the limiting colour ratio](Kpz/Profile/WaveAdjacentSpinReference.lean) and proves a [finite-chain gap](Kpz/Profile/WaveAdjacentSpinFinite.lean) greater than $0.000173$ under the [hypotheses in the statement guide](STATEMENT.md#adjacent-intervals). The paired rectangle bounds at three offsets and the calibration of the stationary height on a finite grid remain inputs to this comparison. The proof starting from the spin Hamiltonian above uses $d\ge10^{250}$.

One ingredient of the sharper rectangle estimates is a bound on the norm of a [sum of random projections](Kpz/Profile/WaveProjectionSum.lean). The [moment theorem](STATEMENT.md#random-projections) uses conditional expectations and a commutation condition. The library proves the required [trace concavity](Kpz/Profile/WaveProjectionSumLieb.lean) in finite dimensions.

For the many-colour calculation, [one Schur solution](Kpz/Profile/WavePainleveEvolution.lean) gives a mean-zero density and a family of KP-II solutions for all positive times. Lean proves the dispersive equation for the distribution function and the [integrated derivative](Kpz/Profile/WavePainleveEvolutionVariation.lean) that produces the spin integral. The [statement](STATEMENT.md#evolution-of-the-many-colour-reference-law) distinguishes these identities from the remaining steps of the physical interpretation.

The [Fourier theorem](Kpz/Headline/TraceSeparation.lean) compares with any continuous, even, nonnegative probability density whose mean absolute distance agrees with the stationary integral on $[0,2.31]$. For every width the error exceeds $10^{-7}$ somewhere in the band $[10^{-12},10^5]$. This conclusion holds in the limit, at all sufficiently late times and on open chains of the sizes above. The correspondence between the integral and stationary stochastic growth is a published input in the manuscript.

With a joint measure identity for momentum and frequency, [WaveUniformFinite.lean](Kpz/Profile/WaveUniformFinite.lean) gives the stronger Fourier estimate at $d\ge10^{400}$ and the normalized covariance interval at $d\ge10^{768}$. The question of equality with stationary KPZ remains open at small colour numbers, including $2,3,4$.

At fixed colour number, a different way to compare shapes is to look near zero momentum. Given estimates on successive resolutions of the spin frequency, [a series for each of the first two coefficients](Kpz/Profile/WaveQuarticResponse.lean) gives $F(k)=1-Ak^2+Bk^4+O(|k|^{4+c})$ for some $c>0$. Any spatial probability law with this transform [must have kurtosis](Kpz/Profile/WaveQuarticMoments.lean) $6B/A^2$ when $A>0$. Since this number is unchanged by dilation, a comparison would work at any width. Its value for the spin chain is still unknown.

The same coefficients describe the [first two terms of a smoothly truncated frequency variance](Kpz/Profile/WaveQuartic.lean). Lean proves these deductions. The estimates on successive resolutions for the exchange chain are proved in the manuscript and are hypotheses of the [formal statement](STATEMENT.md#the-first-two-coefficients-at-fixed-colour-number).

The construction of the time evolution on white noise, the lower tail bound for the limiting one-bond measurement, the results at nonzero inverse temperature and the extension to general conserved flows are outside the formal proof. The formal version of `cor:no-BR` uses the two bounds in `lem:BR-tails` as hypotheses.

For the analytical inputs to the transport proof, the library constructs dynamics on a Hilbert space from the exponential series on local operators and treats the unitary groups of its translation fibres. In [Kpz/Inputs](Kpz/Inputs) the representation-theoretic inputs used for symmetric powers are proved in the form of identities for Casimir operators. The proofs of the spectral results use Bochner's theorem for finite measures from [TauCeti](https://github.com/TauCetiProject/TauCeti) and the Stone reconstruction from [Physlib](https://github.com/leanprover/physlib). TauCeti also supplies the highest-weight theory used to prove the mixture structure of the transferred charge.

The appendix table and the margin marks in the manuscript are generated from `formalization.yaml` by `ruby manuscript_table.rb`. To check that they agree without changing the source, use `ruby manuscript_table.rb --check`.

## Checking

You need [elan](https://github.com/leanprover/elan), Git and curl. The version of Lean is pinned in `lean-toolchain` and the revisions of Mathlib, TauCeti and Physlib are pinned in [lake-manifest.json](lake-manifest.json). With these dependencies installed, run the following command in this directory.

```sh
./verify.sh
```

The script builds the library and the challenge statements, then runs [Audit.lean](Audit.lean) to check that `Kpz.lean` imports every file under `Kpz/`. The audit also checks all declarations, including private ones, for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. [CheckStationary.lean](CheckStationary.lean) checks the two-height result written directly in finite sums. Finally, [CheckChallenges.lean](CheckChallenges.lean) compares the Mathlib-only statements in [ComparatorChallenges](ComparatorChallenges/) with the corresponding theorems. The Comparator format uses `sorry` in those statement files, which are outside the audited library. See [VERIFICATION.txt](VERIFICATION.txt) for the output.

You can also use [Comparator](https://github.com/leanprover/comparator) on Linux with the JSON configurations in [ComparatorChallenges](ComparatorChallenges/). This is separate from `verify.sh`. The configurations set `enable_nanoda` to `false`.

### Standalone proofs

To check the full comparison independently of the rest of this project, choose a new directory and run

```sh
ruby physical_profile.rb /tmp/exchange-height
cd /tmp/exchange-height
lake build
```

Mathlib is the only direct package dependency of this export. The [export script](physical_profile.rb) copies the required source files from the pinned revisions of TauCeti and Physlib, with attribution and licenses in `Support/`. It includes a checksum file and an audit of the imported declarations from all three projects. To verify the sources before building, run `shasum -a 256 -c SHA256SUMS` in the exported directory.

If you want the part proved using Mathlib alone, run `ruby mathlib_profile.rb /tmp/height-estimates` here and `lake build` in that new directory. [ProfileAudit.lean](ProfileAudit.lean) checks that export. It includes the stationary height, the matrix variance estimate and [the comparison given the scaling and approximation bounds](Kpz/Headline/StationaryResponse.lean). The full deduction of those bounds for the spin Hamiltonian uses the supporting results in the first export.

For a comparison based on only two limiting observations, see [TwoMeasurements.lean](Kpz/Headline/TwoMeasurements.lean). An [alternative proof](Kpz/Headline/OpenSeparation.lean) uses the translates of one averaged observation. Each statement makes its additional hypotheses explicit.

For a separate polynomial evaluation, [WaveReferenceValues.lean](Kpz/Profile/WaveReferenceValues.lean) contains integer coefficients. To reproduce them, build [stationary_kpz.cpp](../manuscript/stationary_kpz.cpp) with the command in its header and run `./stationary_kpz --lean coefficients.txt`. The proofs of the [reference heights](Kpz/Profile/WavePainleveSamples.lean) and the [additional colour samples](Kpz/Profile/WaveAdjacentSpinReference.lean) from boundary conditions are independent of this evaluation.

There is a separate way of checking the reference integrals directly from the differential equations. [WavePainleveEnclosure.lean](Kpz/Profile/WavePainleveEnclosure.lean) proves a uniform error of $10^{-70}$ on $[-52,48]$ for an explicit approximation to any positive decreasing solution of Painlevé II on the whole real line. The data are integers in [WavePainleveGrouped.lean](Kpz/Profile/WavePainleveGrouped.lean). For the integrals specified by the Baik–Rains equations and their normalizations, [WavePainleveTruncate.lean](Kpz/Profile/WavePainleveTruncate.lean) bounds the error of restricting the integral to $[-52,36]$ by $10^{-21}$ for $0\le y\le2.31$.

## Directory map

| Directory | Content |
| --- | --- |
| `Kpz/` (root files) | Explicit constants (`Defs`), elementary estimates (`Asymp`, `Estimates`) and the main Part I theorems for the permutation chain (`Main`). |
| `Kpz/Inputs` | The inputs from representation theory and analysis, proved: endomorphisms of a symmetric power, Pieri's rule, Bochner's and Lévy's theorems, the spectral resolution. |
| `Kpz/Lax` | Lax operators with auxiliary space `Sym^s ℂ^d`, the one- and two-site formulas, coherent states and the reflection channel (sec:lax). |
| `Kpz/Setting` | The space `ℓ²(words)`, the infinite-volume dynamics of every Hermitian nearest-neighbour bond, its correlations and finite-volume dynamics (unchanged when a constant is added to the bond), and the permutation chain as the swap bond (sec:setting). |
| `Kpz/Fibre` | Translation fibres, the fibre dynamics, the spectral measures `I_k` and `S_k`, and the Ward identity. |
| `Kpz/Rows` | Transfer rows of a gate, the rows of the permutation chain, charge rows, absorption and localization (sec:rows). |
| `Kpz/Rows/Finite` | Finite channels with arbitrary gate subsets: interchange, Pieri sectors, hitting times. |
| `Kpz/CurrentBound` | The frame algebra, the block estimate, fresh registers and the one-row bound behind thm:current (sec:current). |
| `Kpz/LaxChain` | The abstract argument of Part I on the chain interface: current bound, floor, spreading, frequency and spatial moments; regular chains (bounded current moments, weakly continuous `I_k`). |
| `Kpz/ZeroMomentum` | The zero-wavevector inputs and the second moment from below (kz:sec). |
| `Kpz/Transport` | The transport theorems of the permutation chain (sec:spreading) and the relaxation clocks (sec:clocks), as instances of statements for every regular chain: spatial, frequency and current moments, logarithmic averages, cuts, time windows, clocks, the joint theorem. |
| `Kpz/Experiment` | Finite open chains, the two-measurement experiment (also for a general bond), domain walls, the law of the transferred charge, brickwork circuits of two-qubit fSim gates (sec:transfer-law, prop:fsim). |
| `Kpz/Mixture` | The SU(d) mixture structure of the transfer law, through the characters of the irreducible constituents (thm:mixture). |
| `Kpz/Rep` | Fixed vectors of a group acting by isometries, used instead of Haar averages: the projection onto the fixed vectors lies in the closed convex hull of every orbit and commutes with equivariant maps; a class function of a unitary representation as a positive combination of irreducible characters (proof of thm:mixture); every unitary matrix as exp(iH) with H Hermitian. |
| `Kpz/Headline` | Statements in terms of finite open chains and their proofs. `Defs` and `Main` give the exponents. `Scaling` and `Profile` give the limiting curve and moment coefficients. |
| `Kpz/Profile` | The proof for exchange from the joint row spectrum, phase estimates and classical scattering through to the current bounds and limiting laws. |
| `Kpz/Singlet` | The singlet-projector chain (sec:singlet): the transfer variance (thm:singlet-bond), the hidden conserved density, the anchored generator and the Euler limit (sec:hidden), the height function, the tree geometry of the colour chain and the moments of its depth (sec:singlet-gauss). |
| `Kpz/Singlet/Gauss` | Steps towards thm:singlet-gauss: moments of every order of the depth (lem:walk (i)), the projection onto the endpoint geodesic (lem:projection), twists at one or two bonds (lem:twist), factorization of distant twists (lem:factorize), the central limit theorem for the colour chain (lem:markov-clt), the rate in lem:height (iii), and a Lieb–Robinson bound with the size of the core as a prefactor. |
| `Kpz/TraceState` | The normalized trace of a finite chain as a state on its matrix algebra: local operators, operator and Hilbert–Schmidt norms, characteristic-function estimates (lem:chf) and the block central limit theorem (lem:block-clt). |
| `Kpz/Noise` | Coherent exchange with random swaps and the other dissipative and classical dynamics (sec:noise). |
| `Kpz/LaxFamily` | Two-eigenvalue Lax families, the permutation and exterior-power families, their settings and rows, with absorption, reality, localization, the one-row bound and the bound for the localized vector for every family, the symmetries, charge independence, Ward identity and domain-wall response for every setting, the conclusions of Part I for every family and for the exterior-power chains with every nonzero charge, and the case a = d - 1 as the permutation chain (sec:groups-axioms, sec:wedge). |
| `ComparatorChallenges` | The three Mathlib-only statements with configurations for `leanprover/comparator`. |
