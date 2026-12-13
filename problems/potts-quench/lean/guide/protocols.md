# Finite fields and pulses

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

A finite preparation is sensitive to equilibrium correlations of more than two operators. These results specify the convergence and growth hypotheses needed to reconstruct driven signals, and the converse tests that recover the equilibrium data.

## Thermal protocols and fixed pulse strengths

The analytic criterion in [Theorem 1.1 on thermal protocols](../../manuscript/quenches.pdf#nameddest=study.thermal-protocols) uses the namespace
`Quench.Protocol`. A hierarchy `W` assigns a complex reading to a label
list and its strictly increasing times in \((0,1)\). Outside this open
simplex the reading is set to zero. The label set is finite, as it can
be for each experiment. The statement accepts any nontrivial countably
generated filter for the system limit.

* `Dominated W U` asks for measurable readings with a common integrable
  upper bound \(U_n\) on their absolute values at each order, with
  \(\sum_n R^n\int U_n<\infty\) for every \(R\ge0\).
  `StableWords` asks for a common local modulus at each separated
  configuration, eventually along the filter. The ordered Dyson series
  `partition` integrates each labelled reading against the product of
  source values at its marks. The source includes the expansion sign.
  `WordLimits.partition` gives convergence for every fixed bounded
  measurable source.
* In `PulseRays` one complex parameter dilates all the intervals of a
  labelled pulse pattern together. Along each ray the amplitude is
  entire and uniformly bounded in a closed strip reaching strictly
  beyond \(-i\). At imaginary dilation \(-is\) in that strip, the
  amplitude is `partition` for the profile dilated by \(s\). The source
  of each mark can only be on or off. A fixed nonzero physical strength
  and its sign are absorbed in that mark.
* `PulseRays.limits_iff` proves equivalence between existence of limits
  for all separated words and for the short real pulses.
  `PulseRays.comparison` proves the same equivalence for differences
  tending to zero without requiring individual limits. Both theorems
  assume the bounds above and `StableRays`, a common local modulus for
  real dilations. For the reverse implication `PulseRays.word` only
  requires the prescribed chronological list of \(m\) labels, with
  omissions and free gaps allowed. Each pattern may have its own open
  observation interval starting at zero. Real stability is unnecessary
  in this direction.
* `real_interval_strip` passes from the real interval to its strip by
  taking a primitive, applying a half-disc maximum principle and then
  recovering the derivative. At imaginary time `PulseTests.integral`
  recovers a single box integral by subdividing the arcs and using
  inclusion and exclusion over at most \(m\) active intervals.
  `grid_eq` gives the cancellation and the bound of one on the
  resulting kernel. `Dominated.test_pairing` keeps the approximation
  uniform over systems. `PulseTests.word` then shrinks the box.
* For general pulse lists `Tube.window_iff_slice` and `Tube.short_pulses`
  compare the short positive window with the whole imaginary
  simplex and all signed real durations, assuming a uniform bound on
  the complex tube, analyticity on complex lines and stability at real
  times. `Approximated.real` allows the tube width to tend to zero as
  the real amplitudes are approximated.

These are implications from the stated analytic hypotheses. The
finite-matrix construction of the ordered expansion, its estimates
from the equally spaced Schatten bound, and the quantitative error
in the finite subdivision belong to the mathematical proof.

### Changing the preparation, observing the detector and varying a drive

This criterion also has consequences for a changed initial Gibbs
state. In `Quench.Protocol` the parameter space of an `Experiment`
can include the strengths of both preparing and driving fields. The
signed durations are independent real coordinates. For each fixed
setting, `Prepared` asks for a positive lower bound on the initial
partition ratio, a duration tube with a normalized imaginary-time
expansion for each preparation fraction \(0<e<1/2\), and a real
replacement error with square at most \(2eD\).

* `GibbsPair.change_sq` proves the last bound from the two positive
  spectra, the row and column sums of the squared basis overlaps,
  and the squared row bounds for the test matrix. The constant \(D\)
  is the relative entropy written in those eigenbases.
  `replaceable_of_overlap` applies it with a uniform entropy bound.
  `Pressure.normalized` treats the initial partition ratio in the
  denominator. `Prepared.approximate` proves that the real traces
  have approximants of arbitrarily small error on tubes with
  imaginary-time agreement.
* With real stability, `PulseWindow.experiment` takes just the short
  fixed-strength tests to locally uniform agreement of prepared echoes.
  `PulseLimits.experiment` gives a continuous locally uniform limit
  for a single sequence. `Words.sources` and `WordLimits.sources` give
  the analogous uniformity for partition ratios, including complex
  strengths through `regular_static`.
* `PulseWindow.detectors` and `PulseLimits.detectors` give the same
  conclusions for a detector obtained by inserting extra signed pulses.
  The hypothesis `Probe` asks for real stability at fixed test duration
  and a common local derivative modulus at zero. `quotient_error`
  proves the uniform recovery estimate. A sufficient vector criterion
  is `probe_of_vectors`. It uses a linear bound for the squared state
  displacement, a positive power for the free detector increments
  and a diagonal estimate with degree \(1+q\), \(q>0\), on coherent
  combinations. `Coherent.cross` proves the mixed bound of degree
  \(q\) by polarization. `VectorProbe.rate` gives the resulting
  powers \(q/2\) and \(\nu\) in the derivative error.
* `driveDistance_sampled` proves the error in integrated norm is at
  most the mesh width times the variation. `sampled_variation` shows
  that left sampling preserves the given variation bound.
  `DriveStable.compare` and `DriveStable.limits` then extend the
  conclusions for fixed meshes to uniformity over the entire class
  of forward drives with bounded strength and variation. They assume
  a common modulus in integrated drive distance on that class and
  compactness of closed balls in the space of strengths.

### Integrated words and finite-system entropy estimates

A pointwise gap estimate suffices for the common domination hypothesis.
For a word of length \(n\), write \(\delta_1,\ldots,\delta_n\) for the
successive gaps starting at zero. Then `AngleBound W C b` asks for
measurability, the simplex support and a bound
\(C^n\prod_j\min(\delta_j,\delta_{\tau j})^{-b}\), where
\(0\le b<1/2\). The permutation \(\tau\) may depend on the whole
configuration. A cyclic gap across the cut can be shortened to the
first ordinary gap by `paired_gap_shortening`.

* `AngleBound.dominated` and `AngleBound.integrated` prove common
  domination and the integrated estimate
  \([e C (1+\Gamma(1-2b))]^n(n!)^{b-1}\) by exponential tilting.
  Changing the tilt gives `AngleBound.entire` and `AngleBound.pressure`
  with the growth exponent \(1/(1-b)\).
* A `State` is specified by a probability vector and an orthonormal
  eigenbasis. `State.Supported.relative_nonneg` includes singular
  states. If \(p\omega\le\tau\) as quadratic forms, \(p>0\),
  `State.Dominates.relative_le` proves \(D(\omega\Vert\tau)\le-\log p\)
  by testing on inverse-weighted vectors in the support of \(\tau\).
  `State.Mixture.identity` and `State.Mixture.component` give the
  binary mixing bounds. The spectral theorem gives existence of
  the required mixtures in `State.mixture_exists`.
* For a purification with finitely many columns, `columnReduction`
  constructs its left state. `Reduction.cost_add` and
  `Reduction.cost_sub` control the norm squared times relative
  entropy of a sum or difference by applying the mixing bounds to
  two decompositions of the same state. Then `EntropyEstimate.coherent`
  derives the estimate used by `Coherent.cross` with \(q=1-2b\).
* A `GibbsShift` specifies the change of log density by a field and
  a scalar normalization. A `FieldSeries` supplies such shifts for
  all real multiples of a field with the corresponding partition
  ratios given by ordered expansions. The source bound scales
  linearly with the multiplier. Given the pointwise gap estimate,
  `GibbsShift.variational` and `FieldSeries.reading` yield a field
  expectation bound proportional to \((1+D)^b\), where \(D\) is the
  relative entropy with respect to the faithful reference state.
  `FieldSeries.estimate` gives this estimate in the purification.
* `FieldSeries.prepared` bounds the relative entropy of the changed
  Gibbs state. In `State.mixedEcho_change_sq` the overlap estimate
  uses any unitary test on the Hilbert space. `replaceable_of_gibbs`
  and `pressure_of_gibbs` thus give the two preparation estimates
  required for `Prepared`, allowing the dimension to vary.
* `AngleBound.sources` combines the field estimates for a finite
  list of controls. `State.conservation` uses commutation of the
  step unitary with its generator. With these inputs
  `SourceBound.driven` bounds the relative entropy throughout any
  finite sequence of real pulses starting from a Gibbs shift. The
  bound depends on the initial and driving strengths, total
  variation, and field constants. There is no dependence on
  signed durations, switch count or dimension.

### Signed pulses and the endpoint detector estimate

For a faithful reference density the free generator is taken to be
minus its logarithm. This absorbs a scalar that cancels from the
echo. `complexEvolution_deriv` and `evolve_overlap_deriv` give the
differential equations for the finite spectral propagator and for
two real propagators in an inner product. `State.purify_echo`
identifies the overlap with the original thermal trace.

* `ReadingBound` asks for a symmetric field with the expectation
  estimate of degree \(b<1/2\). `ReadingBound.distance_sq` bounds
  the increase in squared distance over one signed step by its
  absolute duration times the constant for the field difference.
  `SourceBound.prepared_train` gives the entropy bound on a full
  switched trajectory, and `trajectory_distance` adds the distance
  estimate through all its steps. The two incoming vectors may
  differ. `ReadingBound.detector_error` gives a power \(1/2-b\)
  of the squared displacement bound.
* `GibbsShift.stationary` proves that evolution by the preparing
  generator only multiplies columns of the initial purification
  by phases. `insertion_distance` moves this extra pulse from the
  beginning of the trajectory to the end and changes its generator
  at each switch. The price in squared distance is its absolute
  duration times the total variation, with a final switch to the free
  field. `prepared_displacement` thus controls the free displacement
  up to column phases, which leave the left state unchanged.
* `ReadingBound.free_increment` gives the free detector increment
  of order \(|s|^{1/2-b}\). `ReadingBound.vectorProbe` supplies the
  vector criterion above. For both signs of \(s\), `prepared_endpoint`
  bounds the error in the first-order detector echo by a constant
  times \(|s|^{3/2-b}\). It allows any finite sequence of signed
  pulses. The constant depends on the reference field estimates,
  strength and variation bounds, independently of all durations,
  the step count and the Hilbert space dimension.

These estimates use actual finite Hamiltonian evolutions under the
stated expectation bounds. The ordered expansions, the pointwise gap
estimate and the complex tube bounds are inputs at this stage.

### Timing, preparation and the signed detector schedule

For two signed schedules \(c,t\) and \(d,u\), let
\(\delta_j=\sum_{i=1}^j(u_i-t_i)\) and append \(c_{m+1}=0\).
The cost in `scheduleCost` is
\[
 \sum_{j=1}^m\left(
 |u_j|\,\|c_j-d_j\|+|\delta_j|\,\|c_{j+1}-c_j\|\right).
\]
`trainEcho_comparison` bounds the amplitude difference by a
constant times this cost, uniformly under the same strength,
entropy and variation bounds. In particular, timing enters
through the maximum error in cumulative duration times the total
variation including the final switch. For a changed preparation
`prepared_comparison` adds a square root of the change in initial
field strengths. Its proof uses `State.echo_change`, which pairs
the two half-prepared echoes by taking adjoints.

`stable_echo` supplies the real stability hypothesis for
continuously parametrized schedules of any fixed finite length,
with the estimates `SourceBound` and the initial `GibbsShift`.
`detector_schedule` realizes the detector echo by appending its
pulse, the negative free duration and the reversed original drive.
The resulting schedule has total duration zero. With these fields
and preparations, `finite_probe` supplies the `Probe` hypothesis
for a detector given by any fixed linear combination of marks.
The finite Hilbert spaces can vary along the filter.

### From the equally spaced thermal cap to separated words

For a faithful finite-dimensional reference state, `ThermalCap`
uses the even trace moments of
\(\rho^{1/(2p)}X\rho^{1/(2p)}\).
`trace_even` identifies the moment with the power sum of absolute
eigenvalues, while `evenly_spaced` writes it as the ordinary
equally spaced trace. `ThermalFields` assumes a common positive
constant \(C\) for the labels and \(0\le b<1/2\).

* `simplex_interpolation` uses the three-lines theorem to reduce a
  bound on the exponent simplex to its vertices. For spectral
  powers of subprobability weights, including arbitrary phases,
  `PowerFactor.trace_holder` gives the trace bound of one when
  the real exponents are nonnegative and sum to one. Zeros in the
  weights are allowed. `symmetric_power_bound` converts the even
  moment estimate to one such factor with a scalar prefactor.
* `ThermalCap.block` allocates part of each adjacent gap to a mark.
  Under the trace `wordTrace_split` proves the equivalence with
  the unsplit chronological word. `wordTrace_bound` allows different
  constants for the labels, and complex gaps retaining half the
  original lower bound on their real parts. For the actual ordered
  traces `records`, `angleBound_of_thermal` gives the pointwise
  majorant above with constant \(4^b C\). By a Cauchy estimate
  `stableWords_of_thermal` supplies the local modulus on separated
  words, allowing the finite Hilbert spaces to vary.
* `gibbs_shift` constructs the normalized changed Gibbs state by
  the spectral theorem. `heatedEvolution_eq` and
  `heatedEvolution_trace` relate its powers to the propagator
  and its partition ratio. `fractionalTrace_real` identifies the
  real boundary with the mixed thermal echo on the actual train.
  `fractional_tube` proves the tube hypothesis for this fractional
  trace from uniform upper pressure bounds on the pulse fields.

### Exact expansion in a finite system

In `Volterra.expansion` the trace of an incoming path at time
one is the sum of the ordered source terms. The path is continuous
on each vector and satisfies the scalar Duhamel equation against
all test matrices. The reference state is faithful, the list of
marks is finite and the source can be any bounded measurable
complex profile. No uniform moment assumption is used for this
identity. `marked_trace` joins the two end gaps under the trace.
The change of variables `integral_cons` inserts the earliest mark
with product measure, while `BoundedField.residual_summable`
controls the resulting unfinished integrals at every order.

For a finite succession of self-adjoint fields the Duhamel
equation itself follows from `heat_variation` and `Program.path`.
The identity `Program.partition` allows arbitrary signed field
strengths and nonnegative imaginary durations. It only specifies
the source on open intervals between the switches.
`ratio_of_constant` applies it to a static source. The sign of
this source is opposite to that of the perturbation in the
Hamiltonian. In particular `series_of_field` proves `FieldSeries`
for every real linear combination of the marks, so the moment
cap gives `ThermalFields.sources` and `ThermalFields.pressure`
without an extra expansion hypothesis.

### Finite-strength universality

A `Family` assigns to every index its own finite-dimensional
complex Hilbert space, reference state and fields on a common
finite label set. Its only analytic assumption is `ThermalFields`
with one constant and exponent across the family. The data
`Family.data` are the circular ordered traces. Index zero in a
control list sets the Gibbs preparation and indices one through
\(n\) give the perturbations for \(n\) consecutive steps.

* `fractional_expansion` proves the normalized imaginary-time
  identity for the controlled intervals, a free gap and the
  remaining preparation fraction. Applying this formula and the
  spectral and entropy bounds gives `Family.prepared` and
  `Family.experiment` for the actual operator evolution.
* `Family.echo_limits` and `Family.echoes_compare` prove convergence
  to a continuous function, respectively agreement between two
  families, locally uniformly in the preparing field, all the
  pulse fields and all signed durations. The inputs are convergence,
  respectively agreement, of all separated circular traces.
* `Family.echo_detector` identifies an insertion and a reversal
  of the train with the actual detector echo. `Family.probe`
  controls the extraction error at the endpoint. In
  `Family.readout_limits` and `Family.readout_compare` the same
  conclusions as for the echo hold for the evolved expectation,
  with local uniformity also in every real detector coefficient.

To recover the inputs from real measurements, `Arcs.plan`
implements an ordered list of \(m\) marked intervals using \(m\)
free gaps and at most \(m\) active intervals. Empty intervals and
arbitrary endpoint conventions are allowed. The on setting puts
coefficient \(-1\) on a single mark in the Hamiltonian, or any
fixed nonzero strength absorbed into that mark. `Family.physical_ray`
proves that the real ray is the original thermal interference
amplitude, while `arcs_expansion` identifies the imaginary ray
with the dilated partition series. As a result
`Family.window_iff` and `Family.limits_iff` prove both equivalences
for these finite systems on any nonempty short dilation window.
`Family.word_from_arcs` and `Family.word_limit_from_arcs` need
only one order and label list at a time, and allow a separate
window size for each pulse pattern.

### One total time and a finite sum of squared discrepancies

Fix any \(T>0\). For a list of \(m\) labels, use \(2m\) slots
alternating free and active intervals, each drawn from the same
\(K\) positive ticks up to \(T/(2m+1)\). A final free interval,
also an integer number of ticks, takes the total time to \(T\).
`padded_total` and `padded_ticks` check these identities.
`Family.clock_eq` proves that the free tail cancels against the
reference path. `Family.countable_iff` and
`Family.countable_limits_iff` require only the individual settings
from any prescribed sequence of refining meshes.

The resolution may instead vary with the systems. At each index
take the mean square discrepancy between the two complex
amplitudes over the uniform time grid. By `Family.mean_square_iff`
convergence of these errors to zero for each list is equivalent
to agreement of the full hierarchy. In `Menu.pointwise_of_mean`
the general condition is that the sampled weight of each fixed
neighborhood stays bounded away from zero. `timeGrid_samples`
checks it by counting mesh points even near the boundary.

For \(q>0\) labels, `Family.clockError` averages further over the
\(q^m\) label lists and sums with weight \(2^{-m-1}\) over orders
\(0\le m<M\). `Family.clockError_iff` proves that this one
nonnegative scalar tends to zero exactly when all separated
traces agree. The order cutoff \(M\) and the number \(K=N+1\)
of tick times both tend to infinity at arbitrary rates.
`Family.clockError_limits_iff` is the Cauchy version on pairs of
indices of one family.

For nonempty finite label sets the discrepancy also has a sampling
interpretation. Choose the order with geometric weights and return
zero above the cutoff. Conditional on the list and time grid
setting, choose the real or imaginary quadrature uniformly and
make two independent pairs of sign measurements. Each sign has
mean equal to that quadrature of the corresponding system's
amplitude. Twice the product of the two within-pair differences
is bounded by eight. `Family.trial_mean` identifies its expectation
with the exact truncated discrepancy and `Family.trial_error`
bounds the mean squared estimation error after \(r>0\) independent
trials by \(64/r\). Consequently `Family.sign_test_iff` proves that
convergence of the sample average to zero in probability is
equivalent to agreement of all separated equilibrium words,
as the resolution, order cutoff and trial count grow at arbitrary
rates. The law uses ideal quadrature sign probabilities. No rate
of analytic continuation from finite data is asserted.

Finally `Family.ratio_limits` and `Family.ratios_compare` give
local uniformity of the static partition ratios, including strict
positivity of each finite-strength limit.
