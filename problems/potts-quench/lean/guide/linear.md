# Spectra and linear response

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

A spectral criterion asks when the support, growth and calibration of a measured spectrum force the same signal in two systems. At zero temperature, the propagation front and the edge of the excitation spectrum play separate roles.

## Spectra and quench curves

Work in the moving frame and set the common speed to one. The two nonnegative null energies are
\(a=(h+p)/2\) and \(b=(h-p)/2\). In Lean the spectrum is a positive measure on
\(\mathbb R_{\ge0}^2\), which incorporates the excitation threshold. It need not have a density or
finite total mass. The condition `Integrable weight μ` requires
\(\int (1+a)^{-2}(1+b)^{-2}\,d\mu<\infty\).

### Coincident speeds

* `Quench.Reflection`, `Quench.Integral` and `Quench.Cone` prove the analytic continuation
  argument for the double resolvent. The theorem `boost_reading` gives equality on the curves of
  constant product. The hypothesis `Front μ` compares opposite imaginary boundary values.
* `Quench.Moments` and `Quench.Resolvent` prove uniqueness of the spectral measure from the real
  positive resolvents. Repeated differentiation gives the mixed moments of two bounded separating
  functions. The positive weight can be removed after applying Stone–Weierstrass.
* `Quench.Boost` and `Quench.Laplace` prove `front_iff_boostInvariant` and `front_iff_radial`.
  Thus the resolvent condition, invariance of the whole measure under
  \((a,b)\mapsto(ca,b/c)\), and collapse of its two-variable heat transform to a function of the
  product are equivalent.
* `Quench.Filter`, `Quench.Spacelike` and `Quench.Rotation` relate those conditions to the
  physical commutator. The condition `Spacelike μ` tests it against every product of real
  smooth compactly supported functions in \(U=X-T>0\) and \(V=X+T>0\). Positive approximate
  identities and exponential filters give `Spacelike.front`. The converse rotates the packet
  transforms along inverse complex rays. Two integrations by parts control the boundary values.
  The results are `spacelike_iff_front` and `spacelike_iff_boostInvariant`. No assertion about a
  pointwise value on the two fronts is needed.

### Calibration

* `Quench.Calibration` proves `calibrated_spectrum`. For two spectra with the front condition, a
  common ratio of the heat readings \(L(ct,t/c)\) on \(t=a+kd\), \(a,d>0\), \(k=0,1,\ldots\),
  fixes that same ratio for the full measures. The clocks \(c>0\) can differ. The identity
  `drift_clock` accounts for the change of time unit by \(\sqrt{1-\gamma^2}\).
* `Quench.Euclidean` proves the hyperbolic-angle identity throughout \(-\pi<\Im z<0\)
  (`Front.angle`) and the imaginary-time formula (`Front.euclidean`). At nonzero separation
  there is an equal-time boundary value (`Front.equal_time`). The theorem
  `spatial_calibration` uses just those values on a spatial arithmetic progression.
* `Quench.Power` computes the transform of
  \( (ab)^{x-1}\,da\,db/\Gamma(x)^2\) and establishes its weight condition and front for
  \(0<x<2\). The theorem `power_law_spectrum` identifies the full spectral measure from
  discrete autocorrelation readings \(At^{-2x}\) for \(A\ge0\).

### Real time

* `Quench.RealTime` computes the regularized Fourier integral. Under the power-law calibration and
  spacelike test, `response_universality` proves the limit of minus twice its imaginary part
  away from \(T=\pm X\) for \(0<x<2\). For \(T>0\) it vanishes outside the front and equals
  \(2A\sin(\pi x)(T^2-X^2)^{-x}\) inside it.
* For \(0<x<1\), `Quench.Detector` proves convergence in local \(L^1\) across both fronts
  (`response_L1`) and uniform convergence against all measurable complex probes of modulus at
  most one on a bounded square (`detector_universality`).
* `Quench.Uniform` and `Quench.Pulse` integrate the response over signed times and take its
  spatial Fourier transform. The theorem `quench_curve` proves convergence simultaneously at
  every momentum and drift for \(|s|\le R\) with the spatial cutoff \(|X|<R\) in moving
  coordinates. The limit is independent of the cutoff. The theorem `uniform_quench` gives
  \(A D_x |s|^{2-2x}\), where \(D_x=\pi A_x/(\Gamma(3-2x)\sin(\pi x))\) and
  \(A_x=\pi4^{1-x}/\Gamma(x)^2\).

The regularization in the last group is multiplication of the continuum spectrum by
\(e^{-\sigma(a+b)}\) followed by \(\sigma\downarrow0\). These results alone do not provide
lattice convergence, establish the support conditions for a particular Hamiltonian, or justify
nonlinear response at a fixed preparation field.

### Energy representation

* `Quench.TimeLaplace` and `Quench.Mellin` establish uniqueness of positive-time Laplace
  transforms by Fourier inversion, the transform of a time primitive, and the required
  half-line power integrals.
* `Quench.Slice` and `Quench.EnergyIntegral` identify the time transform of the spatial
  Fourier integral by factoring it on the positive null quadrant. The theorem
  `stationary_energy` proves equality with the energy formula at zero drift.
* `Quench.Drift` and `Quench.EnergyCurve` restore the drift by a finite-interval integral
  identity. The theorem `curve_eq_energy` gives the formula
  \[
     2A_x\int_{|\kappa|}^\infty (w^2-\kappa^2)^{x-1}
       \left(\int_0^s e^{-i\gamma\kappa t}\sin(wt)\,dt\right)\,dw
  \]
  for the normalized curve and `spectralMode_integrable` verifies absolute integrability
  of the outer integral even at \(\kappa=0\). The theorem `spectral_quench` gives the
  same uniform continuum convergence as `quench_curve` in this representation.

### Scaling limits of positive spectra

In laboratory coordinates a spectral point is a pair of real numbers \((p,E)\). The map
`laboratory` takes the null energies to \(p=a-b\), \(E=a+b+\gamma p\). For a strictly
positive continuous weight \(w\), the convergence condition `WeightedLimit` means weak
convergence of the finite measures \(w\,d\Pi_n\) to \(w\,d\Pi\).

* `Quench.Spatial` allows spatial calibration in distributions on \(X>0\). Given the
  spacelike commutator condition and integrable weight \((1+|a-b|)^{-2}\), `spatial_law`
  recovers the Laplace readings from the equal-time test, even for a singular momentum
  marginal. In particular `spatial_power_spectrum` identifies the full measure when the
  equal-time law is \(A X^{-2x}\).
* `Quench.Tilt` uses compactness of tight families of finite measures to reduce weak
  convergence to uniqueness of subsequential limits. In `Quench.Laboratory`, `cone_limit`
  proves that a vanishing mass below the threshold on compact sets and an asymptotic
  commutator test imply a limiting spectrum on the cone satisfying `Spacelike`.
* `Quench.Scaling` identifies that limit under either spatial calibration or discrete
  imaginary-time sampling. Theorems `spatial_scaling` and `temporal_scaling` also allow
  non-power-law reference spectra. The commutator and spatial tests here use Fourier
  integrals of the continuously interpolated correlation.
* `Quench.Tails` and `Quench.Temporal` derive tightness with weight \((1+|E|)^{-2}\)
  from total mass and heat bounds with growth exponent \(b<2\) and a threshold test
  at bounded energy over the entire momentum range. For finite spectra, the theorem
  `temporal_spectral_limit` uses these inputs, the asymptotic commutator test and the
  sampled power law to obtain weighted convergence.
* `Quench.Bands` sums the dyadic and terminal high-frequency bounds on translated
  unit momentum intervals. The theorem `spatial_spectral_limit` obtains weighted
  convergence with \((1+|p|)^{-2}\) from the band and marginal bounds with \(b<1\),
  the local threshold, the commutator and the spatial test. `Quench.EndpointWeight`
  strengthens the temporal result with the same band bounds for \(b<2\). The larger
  weight in `temporal_endpoint_limit` also controls the time integral of the response
  up to a sharp endpoint.

### Spatial windows and time endpoints

* `Quench.WeakUniform` proves uniform convergence on compact parameter sets for families
  of jointly continuous probes bounded by a common multiple of the weight.
  `Quench.Sharp` applies this to a smooth compact spatial window and a signed time
  interval. The required weight is \((1+|p|)^{-2}(1+|E|)^{-1}\).
* `Quench.LaboratoryResponse` identifies the resulting probe with a spacetime integral
  of the commutator of any finite spectrum. In `Quench.Damping` and `Quench.EndpointLimit`
  an imaginary-time cutoff relates this integral to the continuum formula.
  For \(0<x<1\), `WeightedLimit.quench` gives uniform convergence to the signed-time
  curve on any compact set of momenta and times where the laboratory window equals
  one for \(|X|\le(1+|\gamma|)|s|\).


### Sampling on an infinite lattice

* `Quench.Sampling` applies Poisson summation at real scale \(n>0\). With a quadratic
  Fourier bound, `sample_bound` gives an error of order \(n^{-2}\) throughout
  \(|p|\le\pi n\). In `Quench.LatticeSamples`, `Quench.Spacetime` and
  `Quench.FrontSamples`, the condition `SamplingScale` requires this momentum support
  and total mass \(o(n^2)\). Then `SpatialSamples.spatialTests` and
  `FrontSamples.limitingFront` transfer lattice observations to the two Fourier tests.
  The latter result uses a factorization of the spacetime transform, which makes the
  sampling estimate uniform in energy.
* `Quench.LatticeEndpoint` gives a quantitative error bound between the lattice and
  continuum Fourier probes at a sharp time endpoint. `Quench.Propagation` removes
  the window under a Lieb–Robinson estimate with any finite velocity and polynomial
  prefactor. In `Quench.LatticeLimit`, `WeightedLimit.quenchLimit` gives convergence
  of the full lattice sum on compact sets of signed times and momenta. For a uniform
  field `QuenchLimit.uniform` yields \(A D_x|s|^{2-2x}\).


### Obtaining the band bounds and the lattice criterion

* `Quench.FourierBlock` and `Quench.Row` use positive squared sums of plane waves.
  An upper bound \(D(n/(1+|j|))^b\) on the equal-time correlation for
  \(|j|\le n\), \(0\le b<1\), gives total mass at most \(D n^b\) and
  mass at most \(8D M^b/(1-b)\) on any translated momentum interval of radius
  \(M\ge1\) (`RowBound.marginal`).
* `Quench.SeparatedBlocks` and `Quench.BlockBand` prove `BlockEstimates.unit`.
  For any finite positive momentum measure, a bound on a block of \(m=\lceil n/M\rceil\)
  consecutive sites and exponential decay of Fourier coefficients beyond a fixed
  multiple of \(m\) imply a unit-interval estimate of order \(M^{b-1}\). The proof
  uses a squared sum over separated blocks.
* `Quench.Balance` deduces the required order on forward and reversed positive-energy
  spectra from either nonnegative energies or detailed balance with scaled inverse
  temperature at least one. `Quench.OddFilter` turns this order into a positive
  filtered momentum measure that dominates the frequency band.
* `Quench.ClockFilter`, `Quench.TimeAverage` and `Quench.FilteredBands` use the odd
  filter \(\sin(u)\operatorname{sinc}(u)^3\), where \(u=E/(4M)\). Three averages of
  time translates and an odd difference show that only \(|T|\le1/M\) contributes.
  The exponential propagation estimate then bounds the Fourier coefficients between
  distinct blocks. Either calibration supplies the bound on a single block.
* `Quench.HighFrequency` sums the bands above \(R\). It suffices to bound the
  response at the origin by \(D n^b(R|T|)^a\) for \(|T|\le1/R\), with any
  \(a>0\). At frequency \(2^rR\) this bounds the entire filtered mass by
  \(D n^b2^{-ar}\). Combining it with exponential decay yields a summable
  factor \(2^{-ar/2}\) in the unit-interval bound.
* `Quench.LatticeCriterion` proves the two sufficient criteria
  `LatticeExperiment.spatial` and `LatticeExperiment.temporal`. For a sequence
  of finite positive spectra these give weighted joint spectral convergence
  and the full lattice response `QuenchLimit`, with the band estimates and
  compactness derived in the proof. A common set of hypotheses records
  \(R_i\ge1\), \(R_i\to\infty\), \(n_i=vR_i\) for \(v>0\), Brillouin-zone
  support, the order `Passive` on positive energies, an exponential exterior
  bound with polynomial prefactor, and the Hölder estimate just described.
  The spatial case uses the row bound and measurements at positive spatial
  separations. The temporal case uses heat and total mass bounds with \(b<2\)
  and samples on a positive arithmetic progression. Both require the lattice
  propagation front and the corresponding threshold test. These results
  start at the spectral representation of the lattice correlations. They
  do not construct an equilibrium state or derive an operator locality bound
  for a spin Hamiltonian.


### Necessity of the support tests for spectral convergence

* `Quench.CompactLimit` identifies compact-test limits after weighting and proves that
  one saturated positive integral controls every smaller nonnegative continuous probe.
  In `Quench.ThresholdConverse` this recovers the threshold at bounded momentum and,
  given one matching positive heat reading, at all momenta.
* `Quench.SpacetimeDecay` and `Quench.FrontConverse` handle arbitrary compact smooth
  spacetime tests. A product Fourier bound gives convergence of the sampled commutator,
  and the limiting commutator vanishes on every test supported strictly outside the cone.
* `Quench.SpectralEquivalence` combines the two implications. Theorems
  `LatticeExperiment.spatial_equivalence` and `LatticeExperiment.temporal_equivalence`
  identify convergence on continuous compact tests with the pair of support conditions
  under the respective equilibrium calibrations.


### What the quench determines

Under the calibration hypotheses it suffices to have convergence of the
signed-time readings at a dense set of momentum and time pairs. In particular,
the locally uniform convergence used in the direct criterion is also enough.

* `Quench.WindowPower` and `Quench.Pointwise` prove that every subsequential
  weighted spectrum gives the same sufficiently wide window readings as the
  target. The target has strictly positive energy almost everywhere and
  integrates the sharp endpoint weight for \(0<x<1\), even at \(|\gamma|=1\).
* `Quench.WindowReading`, `Quench.WindowInversion`, `Quench.PacketDensity`
  and `Quench.OddSpectrum` prove `SameWindows.odd`. Integration by parts in
  the observation time and Fourier inversion in the momentum recover all
  compact product tests. Translating and reflecting these tests gives the
  characteristic functions of finite measures weighted by squared packets.
  Narrowing the tests to the origin then recovers the whole odd spectrum.
* `Quench.SpectralResidual` proves that each possible weighted spectral limit
  contains the positive-energy target. Negative frequencies in the cluster
  measure are allowed. An upper bound on the limiting value of any one
  strictly positive continuous reading, integrable at all scales and for the
  target, rules out the excess if this bound equals the target reading.
* `Quench.HeatConverse` proves tightness for the sharp window even before the
  soft threshold is known. With one positive heat sample matching the target,
  `LatticeExperiment.dense_temporal` recovers convergence for the stronger
  endpoint weight. With the positive arithmetic progression of samples,
  `LatticeExperiment.temporal_quench_iff` proves the equivalence of locally
  uniform quench convergence and the two support conditions.
* `Quench.Contact` and `Quench.Sublinear` establish the missing uniqueness
  at zero separation. If a positive residual gives zero on the open
  half-line, its row after averaging at radius \(1/n\) vanishes outside
  \([-1/n,1/n]\). A sublinear bound on the smoothed momentum mass makes its
  integral tend to zero. Hence it vanishes on every smooth compact test,
  and positivity gives zero residual. The spatial growth estimate supplies
  the required bound of order \(n^b\), \(b<1\).
* `Quench.SpatialConverse` combines these results in
  `LatticeExperiment.dense_spatial` and `LatticeExperiment.spatial_quench_iff`.
  No pointwise convergence at zero separation or separate bound at large
  separation is needed.


### General curves and the explicit power law

* `Quench.ResponseCluster` and `Quench.DenseReadings` make no assumption on the
  shape of the response. Given the sampling and exponential propagation bounds,
  with a tight family of tilted measures whose weight dominates the window
  weight, the following are equivalent. The lattice response converges to some
  continuous function locally uniformly, it converges pointwise on a dense set,
  or all cluster spectra have the same odd part (`dense_response_iff`,
  `odd_response_iff`). No equilibrium calibration, homogeneity, or support test
  is used in these equivalences.
* `Quench.FrameDensity` computes the change of variables for any joint density.
  In particular `continuum_density` proves the explicit formula \(A A_x/(2\pi)\)
  times \(((E-\gamma p)^2-p^2)^{x-1}\) on \(E-\gamma p>|p|\), and zero elsewhere.
* `Quench.SignedData` proves the exact reflection laws of the signed-time
  lattice measurements and the energy integral. Positive momenta and positive
  times alone determine the other quadrants.
* `Quench.UniversalCriterion` collects the calibrated results as two five-way
  equivalences, `LatticeExperiment.spatial_criterion` and
  `LatticeExperiment.temporal_criterion`. In each, both support tests together,
  compact-test convergence to the explicit density, locally uniform convergence
  to the energy integral, pointwise convergence on a dense subset of the positive
  quadrant, and the corresponding weighted spectral convergence are equivalent.


### Accumulation of momenta

For a fixed time, sufficiently wide compact windows give an entire function
of momentum. `Quench.EntirePacket` proves quadratic decay for complex shifts on
each compact set, and `Quench.EntireReadout` supplies the analytic continuation.
In `Quench.SparseReadings`, `sparse_response_iff` characterizes convergence to
some continuous function using only a set of momenta with a finite accumulation
point at each of a dense set of positive times. The momenta can vary with time.
`sparse_quench_iff` gives the corresponding criterion for the prescribed
energy integral. As one explicit choice, `Quench.ReciprocalGrid` proves that
\(\kappa=1/(n+1)\), \(n=0,1,\ldots\), and positive rational times suffice.
Under the respective calibration assumptions this gives
`LatticeExperiment.spatial_grid_criterion` and
`LatticeExperiment.temporal_grid_criterion`. These are uniqueness and
convergence results, with no claim about stability under errors in the data.

## Other comparisons

The files [Response.Mass](../Quench/Response/Mass.lean), [Response.Stieltjes](../Quench/Response/Stieltjes.lean) and [Response.Wavelengths](../Quench/Response/Wavelengths.lean) treat the reconstruction from wavelength data. [Response.Entropy](../Quench/Response/Entropy.lean) and [Response.Preparation](../Quench/Response/Preparation.lean) prove finite relative-entropy estimates for a change of preparing laws and a corresponding convergence result. Neither calculation assumes any particular value for a Potts exponent.
