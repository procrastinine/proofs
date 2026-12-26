# Lean 4 proofs for spin transport

This Lean 4 project accompanies [*Superdiffusion with $z=3/2$ in rational spin chains*](../manuscript/su3-kpz.pdf) ([LaTeX](../manuscript/su3-kpz.tex)). For an invariant nearest-neighbour chain, [the general Yangian theorem](Kpz/ThermalRegister/TestTransport.lean) gives $z=3/2$ for every nonzero spin direction at every finite real inverse temperature, provided the two-site equation of Theorem 1.1 holds in one nonzero direction with a nonzero coefficient. Lean proves the spatial, current and spin frequency exponents and the growth of the variance transferred through a bond.

The [one-page overview](../manuscript/papers/00-overview.pdf) links the main physical results to their Lean declarations. For the scope of each proof, see the [core theorem checklist](CORE.md). You can also look up a statement by number in [Appendix F](../manuscript/su3-kpz.pdf#page=1407) or the separate [reference volume](../manuscript/papers/reference.pdf#page=128).

For a [finite-range interaction](Kpz/ThermalFlow/MagnonTransport.lean), conservation of the ordered spin pairs in the bulk gives a common possible exception at a single inverse temperature. This criterion applies to a nontrivial invariant interaction at zero field. The test vanishes at infinite temperature precisely when the [one-magnon dispersion](Kpz/ThermalFlow/MagnonPhysical.lean) has vanishing curvature at zero momentum. At nonzero inverse temperature the test uses a [static covariance](Kpz/YangianBoundary/MicroscopicOverlap.lean). For a passing nearest-neighbour bond the [susceptibility formula](Kpz/ThermalState/BulkOverlap.lean) rules it out.

For a regular rational square, Lean computes this covariance from the [variance at one end of the chain](Kpz/ThermalPressure/CutVariance.lean). The [perturbation theorem](Kpz/ThermalPressure/WeakExchange.lean) then gives the leading change in the exceptional inverse temperature when a small exchange term is added to a flat flow.

For the fundamental SU($d$) permutation chain at infinite temperature, a [separate scaling theorem](Kpz/Headline/Scaling.lean) starts with normalized traces of finite open chains and determines the limiting profile. For each $d\ge2$ all nonzero traceless Hermitian one-site charges have the same limiting correlation on the scale $x\sim t^{2/3}$. Its Fourier transform converges with a power error. Each spatial moment of order $0<\ell\le2$, divided by $t^{2\ell/3}$, tends to a strictly positive finite coefficient determined by this curve. You can read the [proof](Kpz/Headline/Profile.lean) alongside the [statement guide](STATEMENT.md).

At infinite temperature the scaling theorem for permutation exchange also gives the asymptotic variance across one bond including its coefficient. At every momentum the current mass at frequencies of magnitude at most $v$ is bounded by $Cv^{2/3}$. There is a matching lower bound for $0<v\le1$ and $|1-e^{ik}|\le\delta v^{2/3}$. Both estimates, the probability limit of the rescaled frequency and the optical coefficient follow in [SharpPhysical.lean](Kpz/Profile/SharpPhysical.lean). For the joint momentum and frequency limit and the current at a single bond, see [ScatterOpticalExchange.lean](Kpz/Profile/ScatterOpticalExchange.lean).

Other results checked here include the SU(d) mixture structure of the transferred charge at infinite temperature, the diffusive transfer variance of the singlet-projector chain and the diffusion constant $r+J^2/r$ of coherent exchange with random swaps.

## What is checked

For each numbered statement [formalization.yaml](formalization.yaml) gives its status, the Lean declarations and any restrictions. You can look up a printed statement by number in the appendix on formal verification or search the [LaTeX source](../manuscript/su3-kpz.tex) for its label. Where a result has several independent parts, the file may assign a separate entry to each part. The [repository README](../../../README.md#status-of-a-statement) explains the status categories.

For the permutation Hamiltonian at infinite temperature, the proof of `pl:thm:profile` starts from the swap bond with no extra phase or localization hypotheses. Some intermediate estimates on rectangular rows use additional logarithms. The current bounds have no logarithmic losses and the curvature estimate has the explicit constants of `pl:eq:positive`. The same frequency law determines all moments below order $4/3$. Lean also proves the expansion with its finite part at $4/3$, the leading term above $4/3$ and the tests of `pf:cor:constraint`.

For every $d\ge2$, two block measurements in the tracial permutation chain distinguish exchange from any square-summable combination of independent stationary KPZ slopes. The [difference of the readings](Kpz/Fluctuation/BlockLaw.lean) converges in law to a difference of charges in the limiting field. A [positive fourth-cumulant bound](Kpz/Fluctuation/FieldExclusion.lean) rules out the proposed sum even with an additional independent Gaussian field. The [statement guide](STATEMENT.md#testing-the-full-field) describes the measurements and the external inputs on the KPZ process.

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

A [test on open intervals](Kpz/Yangian/OpenCriterion.lean) gives another way to recognize a passing bond. The proof of transport splits according to the [available auxiliary spins](Kpz/ThermalRegister/TestSite.lean). The [graded construction](Kpz/ThermalFlow/GradedHierarchy.lean) includes permutation exchange and exterior powers, while the [quadratic construction](Kpz/ThermalFlow/QuadraticHierarchy.lean) treats the highest short-root sites of $G_2$ and $F_4$. The estimates from both constructions imply the same [laws in site coordinates](Kpz/ThermalFlow/HierarchyUpper.lean).

For a finite combination of flows from a regular rational square, Lean constructs the [commuting hierarchy](Kpz/YangianEnergy/Hierarchy.lean), proves its [boost relation](Kpz/YangianEnergy/HierarchyBoost.lean) and identifies the [current overlap on the original sites](Kpz/YangianBoundary/MicroscopicOverlap.lean). Its possible zero is unique, with a [sharp velocity criterion](Kpz/YangianBoundary/PhysicalTest.lean). Even at a zero the [second moment grows at least linearly](Kpz/YangianBoundary/UniformSpreading.lean).

The [finite-range criterion](Kpz/YangianRange/InteractionClassification.lean) starts from an arbitrary centered Hermitian interaction. One passing spin direction determines a unique uniform field commuting with that spin. Any remaining interaction is a combination of local rational charges, and in this case [the original spin necessarily admits a rational square](Kpz/YangianRange/Original.lean). Lean proves [which sites qualify](Kpz/Yangian/NumberedSites.lean) and [how fast the commutator grows](Kpz/YangianRange/OrderedQuadratic.lean) in a direction that fails the test.

The Hubbard interaction requires a [local correction to the conserved spin pairs](Kpz/Hubbard/PhysicalCharge.lean). For every nonzero interaction, the [spin current has positive overlap](Kpz/Hubbard/SpinResponse.lean) with this corrected charge at every finite inverse temperature. This gives [the exponent $3/2$](Kpz/Hubbard/FieldTransport.lean) for spin at zero magnetic field and, after a particle-hole transformation, for charge at half filling. Both results allow the field parameter in the Gibbs weight to vary independently of the inverse temperature, including at infinite temperature. The [limits of the free intervals](Kpz/Hubbard/FreeLimits.lean) identify the spin correlation and the variance transferred across the cut with the quantities in the transport laws.

At the product trace, the [initial Gaussian field](Kpz/Fluctuation/GaussianLaw.lean) determines the [time evolution](Kpz/Fluctuation/RandomAction.lean). Although the field at any one time is Gaussian, [some two-time differences](Kpz/Fluctuation/NonGaussian.lean) are non-Gaussian. The manuscript also gives a lower tail bound for the transfer through a single bond. The formal version of `cor:no-BR` uses the two bounds in `lem:BR-tails` as hypotheses.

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
| `Kpz/Fluctuation` | The Gaussian field, its time evolution, integrated currents and limits of block measurements. |
| `Kpz/ModeExclusion` | Fourth cumulants of measured charges and comparison with independent stationary KPZ slopes. |
| `Kpz/Yangian` | The local and open-chain tests, restrictions on spin representations, the tensor-product graph and the Yang--Baxter equation. |
| `Kpz/YangianEnergy` | The periodic transfer matrix, local conserved charges, the boost recurrence and finite-ring thermodynamics. |
| `Kpz/YangianBoundary` | Boundary pressures, the static overlap, the speed threshold and uniform lower bounds for spreading. |
| `Kpz/YangianRange` | Classification at arbitrary finite range, including the commuting field, the original symmetry and exact coefficients. |
| `Kpz/YangianCorrected` | Finite tests for local corrections to the ordered pairs and the construction of the auxiliary spins. |
| `Kpz/ThermalCorrected` | Thermal transport bounds for corrected charges and the relation between the current overlap and the end susceptibility. |
| `Kpz/Hubbard` | The spin and charge laws, positivity of the overlap and the free Gibbs state of the Hubbard chain. |
| `Kpz/ThermalOrder` | Transport from conservation of ordered pairs, residual spin symmetries in a field and the response at one end. |
| `Kpz/Ballistic` | A test for a positive current weight at zero frequency and the number of independent ballistic directions. |
| `Kpz/WeakField` | Uniform lower bounds on the response to a weak field and on the second spatial moment. |
| `Kpz/Graded` | The spin and population currents of graded exchange, including the ballistic population at infinite temperature. |
| `Kpz/EasyAxis` | Finite-time bounds near the isotropic point of the spin-half XXZ chain. |
| `Kpz/ThermalDefect` | Thermal scattering estimates for a local change in a transfer row. |
| `Kpz/ThermalFlow` | Finite-range Gibbs estimates, spin currents of the commuting flows and their transport exponents. |
| `Kpz/ThermalPressure` | Temperature dependence of the spin profile, the overlap with the current and the time scale of each flow. |
| `Kpz/ThermalCells` | Grouping sites, comparing currents and lifting row identities from one site to two cells. |
| `Kpz/ThermalState` | Finite Gibbs traces, clustering, the interval expansion and the static susceptibility identities. |
| `Kpz/ThermalTransport` | The thermal Hilbert space, spin dynamics, momentum fibres and spatial, spectral and transfer exponents. |
| `Kpz/ThermalCurrent` | Estimates on the current from averages of scattering operators and their response to a spin at a cut. |
| `Kpz/ThermalRegister` | Graded balance on intervals and bounds on the time for the auxiliary spin to lose its initial information. |
| `Kpz/ThermalVertex` | The spin change at one crossing, contraction at zero rapidity and the response at large rapidity. |
| `Kpz/ThermalHierarchy` | The temperature of a possible cancellation, the speed criterion, the drift of the next flow and the second moment bound from finite rings. |
| `Kpz/` (root files) | Explicit constants (`Defs`), elementary estimates (`Asymp`, `Estimates`) and the main spreading theorems for the permutation chain (`Main`). |
| `Kpz/Inputs` | The inputs from representation theory and analysis, proved: endomorphisms of a symmetric power, Pieri's rule, Bochner's and Lévy's theorems, the spectral resolution. |
| `Kpz/Lax` | Lax operators with auxiliary space `Sym^s ℂ^d`, the one- and two-site formulas, coherent states and the reflection channel (sec:lax). |
| `Kpz/Setting` | The space `ℓ²(words)`, the infinite-volume dynamics of every Hermitian nearest-neighbour bond, its correlations and finite-volume dynamics (unchanged when a constant is added to the bond), and the permutation chain as the swap bond (sec:setting). |
| `Kpz/Fibre` | Translation fibres, the fibre dynamics, the spectral measures `I_k` and `S_k`, and the Ward identity. |
| `Kpz/Rows` | Transfer rows of a gate, the rows of the permutation chain, charge rows, absorption and localization (sec:rows). |
| `Kpz/Rows/Finite` | Finite channels with arbitrary gate subsets: interchange, Pieri sectors, hitting times. |
| `Kpz/CurrentBound` | The frame algebra, the block estimate, fresh registers and the one-row bound behind thm:current (sec:current). |
| `Kpz/LaxChain` | Current bounds and the resulting estimates on frequency and spatial moments, with regularity stated in terms of bounded current moments and weak continuity in momentum. |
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
| `Kpz/LaxFamily` | Two-eigenvalue Lax families, the permutation and exterior-power families, their settings and rows, with absorption, reality, localization, the one-row bound and the bound for the localized vector for every family, the symmetries, charge independence, Ward identity and domain-wall response for every setting, the spreading exponents for every family and for the exterior-power chains with every nonzero charge, and the case a = d - 1 as the permutation chain (sec:groups-axioms, sec:wedge). |
| `ComparatorChallenges` | The three Mathlib-only statements with configurations for `leanprover/comparator`. |
