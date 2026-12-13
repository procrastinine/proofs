# From a spin transition to a response

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

A spin measurement weights each level by a transition matrix element. Determining the size of the resulting response requires estimates on these weights even when they tend to zero. The first section states the result in the variables of the experiment.

## From the three-state Hamiltonian to the spin release curve

On a periodic chain of \(L\) sites write \(H_L=2L-\sum_j(P_j+J_j)\), where \(P_j\) is three times the projector onto equal neighbouring colours and \(J_j\) is the one-site matrix of ones. Take a real spin \(f\) on three colours of uniform mean zero and variance one. To measure its response at momentum \(p\), put \(D_p=\sum_j\cos(pj) f_j\), prepare the Gibbs state of \(H_L-hD_p\) at inverse temperature \(\beta\), and measure \(f_0\) after time \(t\) under \(H_L\). In [Kubo.Release](../Quench/Kubo/Release.lean), `Kubo.release β p t f L` is this reading as a function of the physical field \(h\). Denote its derivative at zero by \(R_{\beta,L}(p,t)\).

The theorem `Potts.Three.Magnetic.joint_quench` in [Three.Response.Limit](../Quench/Three/Response/Limit.lean) starts with these finite matrices. Put \(v=3\sqrt3/2\) and \(x=2/15\). Along **any** sequence with \(\beta\to\infty\), \(L/(v\beta)\to\infty\), \(pL\in2\pi\mathbb Z\) eventually, \(pv\beta\to2\pi\kappa\) and \(2\pi t/\beta\to T\), it gives
\[
 \frac{R_{\beta,L}(p,t)}{R_{\beta,L}(0,0)}
 \longrightarrow
 F_x(\kappa,T)
 =\mathbb E\!\left[
   \mathbf1_{\{Y_1+Y_2>2|T|\}}
   \cos\!\left(\frac{\kappa(Y_1-Y_2)}2\right)
 \right].
\]
Here \(Y_1,Y_2\) are independent with density
\[
 \frac{(2\sinh(y/2))^{-x}}{\mathrm B(x/2,1-x)}
 \quad (y>0).
\]
See `Thermal.profile` in [Thermal.Beta](../Quench/Thermal/Beta.lean). The speed is evaluated in [Three.Energy](../Quench/Three/Energy.lean). The theorem assumes neither critical exponents nor information about planar crossings. The zero-field derivative is taken before passing to the limit.

For an experiment on the infinite line, [Kubo.Line](../Quench/Kubo/Line.lean) first takes the thermodynamic limit of this derivative at fixed temperature. The result is independent of the approximating allowed momenta. The theorem `line_quench` gives the same low-temperature limit in this order. Convergence is uniform on compact sets of \((\kappa,T)\) on the line and also on finite rings if each desired momentum is rounded down to the grid, by `line_compact` in [Three.Response.Curve](../Quench/Three/Response/Curve.lean) and `grid_curve` in [Three.Response.Grid](../Quench/Three/Response/Grid.lean).

### The normalization and the time scales

A separate measurement on a shorter ring fixes the absolute linear response. For \(M=\lfloor v\beta\rfloor\) at large \(\beta\), let \(W_M\) be the sum of squares of the matrix elements of the one-site spin from the ground state to the first excited space on that ring. The definition `doubletWeight` in [Three.Spin.Doublet](../Quench/Three/Spin/Doublet.lean) uses the exact energies. With \(B_x=\mathrm B(x/2,1-x)\), `finite_static` and `susceptibility_limit` in [Three.Response.Limit](../Quench/Three/Response/Limit.lean) give, in the respective limits,
\[
 R_{\beta,L}(0,0)\sim R_{\beta,\infty}(0,0)
 \sim \beta M W_M\,\frac{\sin(\pi x)B_x^2}{(2\pi)^2}.
\]
Theorems `joint_scale` and `line_scale` allow this last expression in the denominator directly. This calibration does not assert a constant-amplitude power law for \(W_M\).

For each fixed \(\kappa\), `initial_loss` and `uniform_tail` in [Three.Response.Curve](../Quench/Three/Response/Curve.lean) give
\[
 F_x(\kappa,0)-F_x(\kappa,T)
 \sim \frac{2\mathrm B(1/2,1-x)}{B_x^2(2-2x)}\,T^{26/15}
 \quad(T\downarrow0),\qquad
 F_x(0,T)\sim \frac{4}{xB_x^2}T e^{-2T/15}\quad(T\to\infty).
\]
Both coefficients are strictly positive. These are asymptotics of the scaling function. The uniform signal therefore has exponential rate \(4\pi/(15\beta)\) in physical time, with a linear prefactor. It decreases strictly from one to zero. For any lost fraction \(0<d<1\), [Three.Response.Passage](../Quench/Three/Response/Passage.lean) proves that the first passage of the measured uniform response through \(1-d\) times its initial value exists eventually and converges in scaled time to the unique root of \(F_x(0,T)=1-d\). Neither finite-size monotonicity nor long-time decay on a fixed ring is needed.

### What makes the limit a microscopic statement

The gap and the trace bound by themselves do not identify a spin correlation. In [Three.Spin.SampleLimit](../Quench/Three/Spin/SampleLimit.lean), `sample_primary` identifies the vacuum contribution at every fixed thermal harmonic, with the normalization determined by the first doublet. In the passage to a thermal state one has to control excited states while the overall size of the spin pair tends to zero. [Three.Line.Finite](../Quench/Three/Line/Finite.lean) compares their contribution to the mean pair on a square. This relative estimate is what allows \(L/(v\beta)\) to diverge arbitrarily slowly. [Three.Line.Aspect](../Quench/Three/Line/Aspect.lean) combines it with a bound on the error in replacing continuous imaginary time by rows of the lattice.

Finally [Kubo.Ring](../Quench/Kubo/Ring.lean) identifies the equilibrium harmonics and the derivative of the released state as measurements of the same positive spectrum. In this last step the comparison is general. For finite positive spectra with arbitrary positive normalizations and a continuous bounded even target, [Thermal.ScaleCriterion](../Quench/Thermal/ScaleCriterion.lean) gives a necessary and sufficient condition for convergence on compact intervals of scaled time. All the normalized equilibrium harmonics, including the static one, must converge to those of the target. This separates a general implication of spectral positivity from the specific Potts calculation.

## Local and extended spin preparations

A local experiment measures a spin function $f$ at the origin after the
field on a different site is removed. For a ring of $L$ sites, choose any
real colour function $g_j$ at each site and prepare the Gibbs state of
$H-h\sum_j g_j$. Here $g_j$ acts diagonally on site $j$. Write $D(g,T)$
for the derivative of the reading at $h=0$, evaluated at physical time
$\beta T/(2\pi)$. The normalization $D_0$ is measured on the same ring
with $g_j=f$ and $T=0$. In `Kubo.SpatialField` the experiment is
`Kubo.spatial`. For a single source at site $j$ it is
`Kubo.localized`. The detector is centred with unit variance under the
uniform colour law. The preparations can have arbitrary means and
amplitudes.

For any number of colours, simultaneous permutations preserve the
Hamiltonian and the released reading. The resulting table of derivatives
for colour indicators is constant on the diagonal and constant off it.
Thus at every finite size, temperature and time only the projections
$w_j=q^{-1}\sum_a f(a)g_j(a)$ matter. The proofs are in `Kubo.Colour`,
`Kubo.SpinTable`, `Kubo.Polarization` and `Kubo.SpinSymmetry`.
In particular orthogonal components of a field have identically zero
linear response.

For the critical three-state chain put $s=v\beta/(2\pi)$ and let
$r_j$ be the representative of $j$ in $[-L/2,L/2)$ divided by $s$.
The function `Thermal.pointProfile` is defined by
\[
 P_x(r,T)=\frac{2}{\mathrm{mass}(x)^2}
 \int_{\max(|r|,|T|)}^\infty[2(\cosh u-\cosh r)]^{-x}\,du .
\]
Here $\mathrm{mass}(x)=B(x/2,1-x)$. For $0<x<1/2$ the function is
continuous, positive, and constant in time up to arrival at $|T|=|r|$,
then strictly decreasing in $|T|$. Its spatial integral at $T=0$ is one.
The proofs are in `Thermal.Point`, `Thermal.PointDelay`,
`Thermal.PointBounds` and `Thermal.PointMode`.

Let $\beta\to\infty$, $L/(v\beta)\to\infty$ and $T_\beta\to T$ with
no additional rate restrictions. Then `Magnetic.spatial_uniform` in
`Three.Spin.Spatial` gives, for every $\epsilon>0$, eventually
\[
 \left| s\,\frac{D(g,T_\beta)}{D_0}
             - \sum_j w_j P_{2/15}(r_j,T)\right|
       \le \epsilon\sum_j |w_j|
\]
simultaneously for every detector direction and all choices of $g_j$.
This includes sources supported anywhere on the ring. A point source
with $r_j\to r$ has limit $w_j P_{2/15}(r,T)$ for fixed orientation.
For a fixed spatial profile $g_j=g(r_j)$, `Magnetic.profile_quench`
in `Three.Spin.SpatialProfile` gives
$D(g,T_\beta)/D_0\to\int w(r)P_{2/15}(r,T)\,dr$ whenever the scalar
projection $w$ is continuous and bounded by $A/(1+|r|)^2$. This includes
smooth compactly supported and Schwartz profiles. `Kubo.FieldGrid`
proves the required convergence of the lattice sums.

To justify inversion over all momenta, `Three.Short.Point` through
`Three.Short.Contact` transfer the short-distance square bound
`Magnetic.short_square` to a modulus of continuity of the static
time average at zero separation. The finite discrete inversion in
`Kubo.SiteSignal` uses the reflection in `Kubo.Mirror`. Averaging
$1-\cos(pd)$ over short displacements then controls the total weight
of the high momenta, uniformly in observation time. `Kubo.WaveTail`,
`Kubo.WaveCells`, `Kubo.WaveSlice` and `Three.Point.Tight` make this
estimate in the same units as the momentum experiment.
`Thermal.TightIntegral` and `Thermal.TightDistance` turn compact
convergence and this tail estimate into integral-norm convergence.
This gives `Magnetic.spot_norm` in `Three.Point.Uniform`. A separate
Fourier inversion in `Thermal.PointInverse` identifies the limit.

A cell of width $v\beta/L$ in momentum space has a sinc factor in its
Fourier transform. It stays above $2/\pi$ for all the signed lattice
displacements, even halfway around the ring. `Kubo.CellFourier`,
`Kubo.CellReconstruction` and `Thermal.PointCorrection` retain this
factor explicitly. In units fixed by the vacuum matrix element, the
error for the normalized point response is bounded by one quarter of
the sum of the integral-norm error and $\pi v\beta/L$. This gives
uniformity in space before summing against the applied field.

These statements concern the derivative at zero field. Convergence
for a nonzero field going to zero requires an additional estimate
on the nonlinear terms.

## Magnetic matrix elements

### Bounds for a small block of spins

`Potts.Torus.SpinContactKernel` writes the squared spatial average as a real
Fejér sum. It has weight between zero and one and retains at least
one quarter of every mode with phase variation at most one half.
`Potts.Marks.ContactSlice` then bounds the averaged correlation by its
absolute spatial sum, so the exponent at the time contact drops by
one. `Potts.Torus.SpinContactAverage` and `Potts.Torus.SpinContactEnvelope` show generally
that, given any integrable power bound and a stronger bound at each
fixed positive time, the stronger exponent holds for the block
average at every fixed block fraction. This works for different
powers and amplitudes. `Three.Contact.Square` applies the estimates to
the vacuum part of the three-state block moment.

The converse bound in `Three.Contact.Profile` and `Three.Contact.Modes`
uses the positive-time law at zero angle. The decay exponent of each
vacuum term exceeds its absolute angular frequency by at least
\(2/15\). A difference of the Laplace sums at two nearby scales can
therefore be positive only at low frequencies. In `Control.low_modes`
these modes contribute at least a constant times the amplitude times
\(z^{-4/15}\) when the block fraction is \(z\). This intermediate
statement assumes the two-orientation estimates in `Control`.

The lattice comparison in `Three.Contact.Weights` and `Three.Contact.Window`
preserves the low modes of each finite set of labels. `Three.Contact.Limit`
uses the integrable contact estimate for the upper bound. For an
unrestricted sequence the extracted weights satisfy the required
orientation law by `Three.Contact.Extract` and `Three.Spin.Control`. In
`Three.Contact.Thin` and `Three.Contact.Aspect` the excited part of a
thin torus is exponentially small in its aspect, which compensates
for comparing the running normalizations at two different lengths.

For any centred variance-one real spin on three colours,
`SpinContactUpper.upper_contact` (in `Three.Magnetic`) bounds the
square block moment by \(C z^{-4/15} U_N\) at every fixed
\(0<z\le 1\). Here \(U_N=\max_{1\le j\le N}(j/N)^{26/25}A_j\)
uses the full-square means \(A_j\). The constant is uniform, while
the size threshold can depend on the fraction and sequence.
`Three.Contact.Anchor` and `Three.Contact.Start` give a matching lower
bound when \(A_N\ge c_0 U_N\), for rectangles with one shorter side
\(L/N\to p_0\), any other side \(M\ge L\), and \(J/N\to\delta\)
with \(0<\delta<p_0/2\). The constants \(p_0,c\) depend on the
chosen \(c_0>0\), with the lower bound \(c\delta^{-4/15}U_N\).

A further consequence in `Three.Contact.Primary` is that
\(U_N\le K A_N\) eventually implies a uniform positive lower bound
on the vacuum-to-first-charged spin weight divided by \(U_N\) for
every orthonormal row spectrum. The comparison is a hypothesis of
`primary_lower` and `HasTable.primary_pos`. The proof chooses a
larger square for each circumference, so intermediate and odd
lengths need no separate selection argument.

For a finite quantum ring, `Kubo.Duhamel` proves the derivative of a
Gibbs exponential for every real Banach algebra. In `Kubo.Evolution`,
`Kubo.Detection` and `Kubo.Release` the finite-ring preparation is
\(\exp[-\beta(H-hD)]\), with the same scalar shift in both traces,
\(D=\sum_j\cos(pj)f_j\), and the detector is \(f_0\) evolved under
\(H\). Colour invariance removes the derivative of the denominator
for a centred spin. The projection in `Kubo.Channels` gives positive
weights even at zero momentum and the zone boundary. In
`Kubo.Laplace` an antiderivative with equal endpoints gives the exact
harmonic of a single transition, including degenerate levels.

`Kubo.Probe` and `Kubo.Pairs` identify the equilibrium and response
coefficients. For any nonempty colour set, positive ring size,
and compatible momentum \(pN\in2\pi\mathbb Z\), `Kubo.Ring` gives a
finite positive spectrum at frequencies \(\beta(E_i-E_j)/(2\pi)\)
whose thermal readings are the spatial cosine sum of the exact
quantum-chain time harmonics. At physical time \(\beta T/(2\pi)\),
`Kubo.derivative` gives \(\beta\) times its cosine transform for
a centred spin. `Kubo.mixed` includes both real time and a thermal
harmonic in one identity and allows any orthonormal row basis.
Thermodynamic limits and normalization of the response are separate.

For the thermal profile at a general spin dimension \(0<x<1\),
`Thermal.ConeWeight` computes the angular integral
\(\mathrm B(1/2,1-x)\). `Thermal.ConeScale` and
`Thermal.ConeTransform` control both limits in the cone up to
its edges, and `Thermal.AgeSection` proves strict decrease of the
zero-momentum profile. In `Thermal.AgeShort` the loss divided by
\(T^{2-2x}\) has a sharp positive limit at every fixed momentum.
More generally `profile_onset` gives the coefficient whenever
\(\kappa T\to b\) at zero. In `Thermal.AgeLong` the late signal
divided by \(T e^{-xT}\) tends to
\(4\operatorname{sinc}(b)/(x\,\mathrm{mass}(x)^2)\) whenever
\(\kappa T\to b\) at infinity. These limits concern the scaling
function, so taking the thermal limit precedes sending the age to
either endpoint.

`Thermal.Passage` treats first passage at a moving level under
local uniform convergence without monotonicity of the approximants.
`Thermal.Ages` gives strict positivity of the uniform profile at
every finite age, the unique age of each fractional loss, and
convergence of the first such ages for locally uniformly convergent
signals. For continuous approximating curves the first passage
actually attains the prescribed fraction for all large indices.

The nonconstant-field case needs no separate positivity hypothesis.
`Kubo.Transition` uses a single recolouring to show that the source
matrix fails to commute with the physical Hamiltonian. In
`Kubo.Positive` a transition at nonzero frequency then contributes
positive weight, making every thermal reading strictly positive and
strictly decreasing with harmonic number. In particular
`initial_deriv_pos` holds for every nonzero centred real spin,
every positive inverse temperature and every compatible momentum.

At nonzero momentum a second term is needed even to describe
the leading oscillation. `Thermal.EdgeTail`, `Thermal.EdgeWave` and
`Thermal.EdgeSection` estimate the two edge contributions. Integrating
them in `Thermal.LateWave` and `Thermal.LateUniform` gives
`profile_late_uniform`, whose error after rescaling by \(e^{xT}\)
is at most \((2\,\mathrm{mass}(x)+2)e^{-T}/(x+1)\) simultaneously
over all real momenta. `Thermal.SineSign` and `Thermal.Oscillation`
show that the leading sinusoid has nonzero amplitude at every fixed
nonzero momentum. The exact profile has opposite signs at successive
half-periods for all sufficiently large ages, hence arbitrarily late
zeros. These estimates apply for \(0<x<1\) and correspond to
\(\texttt{prop:thermalwaves}\).

For the point response in \(\texttt{eq:point}\), `Thermal.Point`
uses the product of the two delay densities at a moving endpoint.
For \(0<x<1/2\) it gives a continuous positive profile even at
arrival and at the coincident point. `Thermal.PointMode` gives the
spatial Fourier identity and `Thermal.PointDelay` the constant
plateau and strict decrease after arrival.

To control the high lattice momenta, `Three.Short.Point` defines the
required bound on squares of all sizes. `Three.Short.Rectangle` and
`Three.Short.Patch` extend it to a point modulus by deleting rows
from both time intervals in `Potts.Torus.SpinAxisDifference`.
`Three.Short.Row` sums this bound over the other period.
`Three.Short.Gap` pairs states in opposite orders, so the spatial
difference of the static coefficient gives a bound on the
corresponding difference in the vacuum. `Three.Short.Vacuum` carries
this estimate to cylinders of larger length.

To compare a single-site preparation with a sinusoidal one, `Kubo.Field`
differentiates the Gibbs reading at an arbitrary matrix source direction.
Reflection of the ring in `Kubo.Mirror` and discrete orthogonality in
`Kubo.CosineGrid` give exact inversion in `Kubo.SiteSignal`. At zero age,
`site_static` identifies this derivative with the time-averaged
two-point function. `Three.Short.Window` and `Three.Short.Contact` transfer
the static modulus on the auxiliary square to the finite-temperature
quantum coefficient, uniformly at small displacements, including zero.

For an experiment concentrated at one site the momentum integral extends
to arbitrarily high frequencies. `Kubo.Brillouin` chooses signed
representatives of the allowed momenta. `KuboWaveTail.tail_weight`
controls their high-frequency mass by averaging the loss of a cosine
over a short interval. The exact finite sum becomes an ordinary integral
in `Kubo.WaveCells`, `Kubo.WaveSlice` and `Kubo.WaveGrid`. The same
static estimate bounds the absolute tails at every observation time.
`Thermal.TightIntegral` passes a locally uniform limit with such a tail
bound through the integral, and `Thermal.PointInverse` inverts the cosine
transform at each point when twice the dimension is less than one.
These ingredients give `spot_quench` in `Three.Point.Scaling`,
the finite Gibbs derivative at a moving local source divided by the
initial uniform derivative and multiplied by the thermal length in
scaled coordinates. The derivation uses the short-square moment bound
and permits arbitrary rates of joint thermal and thermodynamic limits.

To remove the block average, [Potts.Marks.Spectrum](../Quench/Potts/Marks/Spectrum.lean)
expands a spin trace in an orthonormal choice of the same simultaneous
row basis. [Potts.Torus.SquareChords](../Quench/Potts/Torus/SquareChords.lean) and
[Potts.Marks.Translation](../Quench/Potts/Marks/Translation.lean) relate the spatial error
of the average to the losses of the two row eigenvalues.
[Matrices.GramMonotone](../Quench/Matrices/GramMonotone.lean) proves time monotonicity up
to half the period, while [Potts.Marks.Damping](../Quench/Potts/Marks/Damping.lean)
absorbs the spatial error into a shorter trace. In
[Potts.Torus.SpinAxis](../Quench/Potts/Torus/SpinAxis.lean) and
[Potts.Torus.SpinIteration](../Quench/Potts/Torus/SpinIteration.lean), each step decreases both
time arcs by the same amount. The remainder has coefficient one
eighth, which permits spin exponents up to two.
[Potts.Torus.SpinPoint](../Quench/Potts/Torus/SpinPoint.lean) and
[Potts.Torus.SpinRectangle](../Quench/Potts/Torus/SpinRectangle.lean) turn this argument into
a pointwise bound at arbitrary circular displacements. The
three-colour specialization [Three.Spin.ThreePoint](../Quench/Three/Spin/ThreePoint.lean)
applies to every real centred unit spin. For any exponent in the
range above, `Magnetic.point_frequent` gives an unbounded set of
even normalizing lengths on which all such point bounds hold,
including the contact and thin rectangles. The proof uses the
microscopic speed bound and the cubic converse at small losses.


For an arbitrary calibrated colour set,
[Potts.Rectangles.ThinHeat](../Quench/Potts/Rectangles/ThinHeat.lean) deduces an upper bound exponential
in the inverse aspect ratio from the bound at a single aspect
ratio. The argument compares free energy densities on the two
circumferences. [Potts.Rectangles.ThinRanks](../Quench/Potts/Rectangles/ThinRanks.lean) then gives a bound
on the number of states below any scaled gap, exponential in the
square root of that gap and uniform in the system size.

[Potts.Marks.Projection](../Quench/Potts/Marks/Projection.lean) identifies a spatial
Fourier coefficient with the positive sum over joint eigenvectors
at the prescribed momentum difference.
[Potts.Torus.SpinPowerSum](../Quench/Potts/Torus/SpinPowerSum.lean) and
[Potts.Marks.Weights](../Quench/Potts/Marks/Weights.lean) save a power in this estimate
by summing over space. The lower transfer weights in
[Potts.Marks.BaseWindow](../Quench/Potts/Marks/BaseWindow.lean) hold throughout a fixed
interval of microscopic energies and include zero-length arcs.

To bound microscopic spin matrix elements between two energy
windows, [Potts.Marks.Matrix](../Quench/Potts/Marks/Matrix.lean) combines Parseval with
positivity of the squared matrix elements. The time separations in
[Potts.Marks.Times](../Quench/Potts/Marks/Times.lean) control both thermal weights. For
incoming scaled energy at most K and outgoing energy at most H,
[Potts.Marks.Compressed](../Quench/Potts/Marks/Compressed.lean) converts decay on one
rectangle to a bound proportional to
`exp(T/δ+δK)(1+min(H,n))^u`. At a fixed momentum difference the
exponent u improves to u−1. If a separation is too short or a cutoff
exceeds the applicable lattice range, [Potts.Marks.Incoming](../Quench/Potts/Marks/Incoming.lean)
uses a rank bound instead. [Potts.Marks.Outgoing](../Quench/Potts/Marks/Outgoing.lean)
joins these estimates, and [Three.Spin.ThreeMatrix](../Quench/Three/Spin/ThreeMatrix.lean)
proves them for the three-state chain for every pair of energy
cutoffs and all `0<δ≤1`. The scale is the mean square spin on a
reference square of comparable circumference, along an unbounded
sequence of reference sizes. The exponent can be any u strictly
between `1+4π/15` and 2.

[Three.Spin.Ceiling](../Quench/Three/Spin/Ceiling.lean) extends the matrix and
two-point bounds to every reference size N by replacing its mean
square spin A(N) with the maximum of `(j/N)^γ A(j)` over j from
one to N. This positive normalization equals A(N) at a record size.
For rectangles with sides between cN and BN, `ceiling_point`
includes the factor `exp(4B+4B/c)`. Two exact finite identities
underlie comparisons across aspect ratios. [Potts.Marks.Moment](../Quench/Potts/Marks/Moment.lean)
expresses each block moment as a positive sum of transfer powers on
the same joint eigenlines as the Hamiltonian, with exponent equal to
the excess time beyond the block side. [Potts.Marks.Sample](../Quench/Potts/Marks/Sample.lean)
identifies the spatial factor as a squared geometric sum.

The normalization also controls the joint energy and momentum windows
of [Three.Spin.Tables](../Quench/Three/Spin/Tables.lean). For the limiting table
defined in [Three.Spin.Limits](../Quench/Three/Spin/Limits.lean), [Three.Spin.TableLimit](../Quench/Three/Spin/TableLimit.lean)
proves compactness, symmetry, vanishing between neutral labels, and
a polynomial bound on the vacuum row. [Potts.Marks.Bare](../Quench/Potts/Marks/Bare.lean)
and [Three.Spin.WindowPower](../Quench/Three/Spin/WindowPower.lean) identify the
limiting transfer powers and translation phases on a fixed window.
Convergence on the full spectrum requires a bound on the omitted
terms. [Potts.Marks.Tails](../Quench/Potts/Marks/Tails.lean) supplies it by shortening
one or the other time interval, while [Potts.Marks.Packing](../Quench/Potts/Marks/Packing.lean)
and [Potts.Marks.Residual](../Quench/Potts/Marks/Residual.lean) give limit theorems for
moving windows of arbitrary multiplicities.

For a sequence of comparable reference sizes and circumferences,
[Three.Spin.AxisBound](../Quench/Three/Spin/AxisBound.lean) gives the required bound on
vertical correlations. [Three.Spin.PairCells](../Quench/Three/Spin/PairCells.lean) and
[Three.Spin.TraceLimit](../Quench/Three/Spin/TraceLimit.lean) then prove absolute
summability and convergence of the full angled spectral trace whenever
the two propagation lengths remain macroscopic. The result applies to
the positive trace as well as to complex angular phases. Keeping one
index in the ground-state window, [Three.Vacuum.Limit](../Quench/Three/Vacuum/Limit.lean)
gives the Laplace transform of the vacuum row. For a moving pair of
lattice marks [Three.Spin.FourierLimit](../Quench/Three/Spin/FourierLimit.lean)
identifies the physical two-point limit for either sign of the angle.

[Three.Spin.Stretch](../Quench/Three/Spin/Stretch.lean) and [Three.Spin.Exchange](../Quench/Three/Spin/Exchange.lean)
implement a change of circumference and transpose the actual pair of
lattice marks. This yields both orientations of the exchange identity,
with the ratio of vacuum factors from the two periods.
[Three.Spin.DampedTables](../Quench/Three/Spin/DampedTables.lean) bounds the entire
damped table at aspect j+1 by a constant times an exponential in j.
Together these estimates prove `Reference.control` in
[Three.Spin.Control](../Quench/Three/Spin/Control.lean). For a physical table obtained
from an unbounded sequence of circumferences, this theorem gives all
the tables needed for angular selection without a spectral ansatz.
When the vacuum profile is known, [Three.Spin.Primary](../Quench/Three/Spin/Primary.lean)
identifies its amplitude with the squared mass of the lowest charged
window and proves a uniform upper bound at the reference size.

### Comparing the quantum chain with the square thermal cylinder

For a real colour mark, [Potts.Marks.Harmonic](../Quench/Potts/Marks/Harmonic.lean)
defines both the imaginary-time harmonic on the quantum ring and its
discrete counterpart on the isotropic square lattice.
[Potts.Marks.HarmonicVacuum](../Quench/Potts/Marks/HarmonicVacuum.lean) and
[Potts.Marks.SquareModes](../Quench/Potts/Marks/SquareModes.lean) identify the exact
momentum difference selected after rotating the torus. Both traces
use the same negative Fourier sign.

The two propagation times need not be comparable. To handle a short
arc, [Potts.ArcPowers](../Quench/Potts/ArcPowers.lean) and
[Potts.ArcWeights](../Quench/Potts/ArcWeights.lean) compare the transfer and heat
powers while keeping a fixed fraction of the damping. In
[Potts.ArcProduct](../Quench/Potts/ArcProduct.lean) and
[Potts.Marks.ArcTraces](../Quench/Potts/Marks/ArcTraces.lean) the larger of four scalar roots
bounds the leftover product, so one can sum the resulting error with
just two shorter trace estimates. [Potts.ArcRead](../Quench/Potts/ArcRead.lean),
[Potts.Marks.ArcMarked](../Quench/Potts/Marks/ArcMarked.lean) and
[Potts.Marks.ArcNormalized](../Quench/Potts/Marks/ArcNormalized.lean) apply this argument to
marked and unmarked expectations in the common eigenbasis.

The cell estimates in [Potts.ArcGrid](../Quench/Potts/ArcGrid.lean),
[Potts.ArcIntegral](../Quench/Potts/ArcIntegral.lean) and
[Potts.Marks.ArcQuadrature](../Quench/Potts/Marks/ArcQuadrature.lean) allow a logarithm in the
integrated cost of the two short arcs. For each fixed harmonic and
every positive δ, [Three.TimeMode](../Quench/Three/TimeMode.lean) proves
an absolute error at most M^(δ−1) when the thermal length differs
from M by at most one and the spatial period is between M and
K M log M. This estimate is uniform over spatial separations and
variance-one real colour marks, with both periods unrestricted in
parity.

The infinite spatial period projects one incoming state onto the
vacuum. At every positive scaled separation
[Three.Vacuum.Wave](../Quench/Three/Vacuum/Wave.lean) computes the resulting
two-point function along any convergent table of squared matrix
elements. Its coefficient is precisely the leading charged weight.
[Potts.ArcGridLimit](../Quench/Potts/ArcGridLimit.lean) and
[Three.Vacuum.Coefficient](../Quench/Three/Vacuum/Coefficient.lean) pass the
exact discrete Fourier projection to the continuous angular integral,
also for negative harmonics.

After projection, the singularity is integrable because angular
averaging saves one power of separation.
[Three.Vacuum.Envelope](../Quench/Three/Vacuum/Envelope.lean) combines this
gain with the finite spectral gap to control the contact and both
spatial tails on one common scale. Using exact lattice cells,
[Three.Vacuum.Integral](../Quench/Three/Vacuum/Integral.lean) identifies the
limit of the full bilateral spatial sum.
[Three.Spin.SampleLimit](../Quench/Three/Spin/SampleLimit.lean) proves that division
by the squared spin mass between the vacuum and the first charged
window gives the absolute cylinder sample divided by (2π)².
Equivalently, division by the static sample at zero momentum gives
the normalized thermal sample. Both statements allow every sequence
of circumferences tending to infinity and every sequence of momenta
with convergent scaled momentum.

## Comparing the same spin at different circumferences

A short separation probes which power of the circumference the spin normalization contains. [Three.Dilation.Rectangle](../Quench/Three/Dilation/Rectangle.lean), [Three.Dilation.Contact](../Quench/Three/Dilation/Contact.lean), [Three.Dilation.Step](../Quench/Three/Dilation/Step.lean) and [Three.Dilation.Sharp](../Quench/Three/Dilation/Sharp.lean) bound any subsequential two-arc trace at one fixed positive exterior arc and a shorter arc $y$ by $C y^{-4/15}$. The bound is uniform in the microscopic sequence. It follows by iteration of a finite shortening estimate, with the rough contact bound controlling the last term. [Three.Dilation.Broad](../Quench/Three/Dilation/Broad.lean), [Three.Dilation.Scale](../Quench/Three/Dilation/Scale.lean) and [Three.Dilation.Select](../Quench/Three/Dilation/Select.lean) choose simultaneous limiting spin tables at arbitrary circumference ratios. For a logarithmic change $r$ the ratio of the spin normalizations multiplied by $e^{4r/15}$ is bounded by a constant times $e^{-3r/4}+e^{9r/10}$.

[Three.Dilation.Slice](../Quench/Three/Dilation/Slice.lean) uses complex lines to recover
the full identity from conjugate temperatures. In [Three.Dilation.Kernel](../Quench/Three/Dilation/Kernel.lean)
Gaussian convolution extends a real logarithmic increment to the required complex one.
[Three.Dilation.Leading](../Quench/Three/Dilation/Leading.lean) proves that the leading vacuum
coefficient is constant for a kernel with this exchange law, the specified
exponential bounds and a dominating first charged coefficient.

[Three.Dilation.Modes](../Quench/Three/Dilation/Modes.lean) and [Three.Dilation.Series](../Quench/Three/Dilation/Series.lean)
allow subexponential coefficients on the actual three-state labels.
[Three.Dilation.Coefficients](../Quench/Three/Dilation/Coefficients.lean) derives continuity
in circumference from radial inversion by varying the aspect ratio in tandem
and then separating the labels with a generic tilt. [Three.Dilation.Annuli](../Quench/Three/Dilation/Annuli.lean)
and [Three.Dilation.First](../Quench/Three/Dilation/First.lean) give the corresponding
constancy theorem for an annular spectrum. Its physical hypotheses are
the pointwise coefficient envelope, radial inversion on conjugate
temperatures and comparison of the lowest vacuum and charged amplitudes.

To compare those tables, [Potts.Marks.TiltSquare](../Quench/Potts/Marks/TiltSquare.lean) and [Potts.Rectangles.TiltMarks](../Quench/Potts/Rectangles/TiltMarks.lean) first expand the two marked tilted transfer powers in the common eigenbasis. At each small real tilt, the Schwarz–Pick estimate bounds a tilted power by a shorter square power and an exponentially small error. [Three.Spin.TiltCell](../Quench/Three/Spin/TiltCell.lean), [Three.Spin.TiltResidual](../Quench/Three/Spin/TiltResidual.lean), [Three.Dilation.TiltError](../Quench/Three/Dilation/TiltError.lean) and [Three.Dilation.TiltLimit](../Quench/Three/Dilation/TiltLimit.lean) sum the errors with Parseval and the unmarked trace bounds to pass the exact rotation to the same spin tables. [Three.Dilation.TiltPair](../Quench/Three/Dilation/TiltPair.lean), [Three.Dilation.TiltComplex](../Quench/Three/Dilation/TiltComplex.lean) and [Three.Dilation.TiltExchange](../Quench/Three/Dilation/TiltExchange.lean) then continue the displacement formula through $|\Im u|<\pi/2$, for both signs of the spatial displacement. The positive temporal gaps on the two sides are needed here.

Reflection of the tilted torus follows from conjugating the physical transfer in [Potts.Rectangles.TiltMirror](../Quench/Potts/Rectangles/TiltMirror.lean). [Three.Dilation.TiltAngles](../Quench/Three/Dilation/TiltAngles.lean) and [Three.Dilation.AngularMeasure](../Quench/Three/Dilation/AngularMeasure.lean) identify the resulting transformation of the displacement angle, including its change of branch when a temporal separation vanishes in the exchanged geometry. The remaining angles are integrated over a half-circle. [Three.Dilation.AngularSector](../Quench/Three/Dilation/AngularSector.lean), [Three.Dilation.AngularTrace](../Quench/Three/Dilation/AngularTrace.lean) and [Three.Dilation.AngularExchange](../Quench/Three/Dilation/AngularExchange.lean) control the resulting angular integral by $(\cos\phi)^{-4/15}$ and prove exact inversion of the two integrated traces. [Three.Dilation.AngularBounds](../Quench/Three/Dilation/AngularBounds.lean) and [Three.Dilation.AngularAnnuli](../Quench/Three/Dilation/AngularAnnuli.lean) take a common limit as the radius decreases to zero, giving an annular family with the growth bound required for the algebraic classification. [Three.Dilation.AngularVacuum](../Quench/Three/Dilation/AngularVacuum.lean) evaluates the vacuum coefficient using the infinite-cylinder two-point function.

On a finite ferromagnetic graph, [FK.Regular](../Quench/FK/Regular.lean) treats permutation seams for which every loop transport that fixes any colour is the identity. Survival of a colouring is decreasing under edge addition, so positive association bounds the twisted two-mark sum by the twisted partition function times the ordinary spin correlation. This comparison requires no homogeneity or planarity.

To compare the magnetic amplitudes on different circumferences, [Potts.Torus.SquareSeam](../Quench/Potts/Torus/SquareSeam.lean) applies the finite graph estimate to a cyclic colour seam in the time direction. For three colours [Three.Charge.Mark](../Quench/Three/Charge/Mark.lean), [Three.Charge.Trace](../Quench/Three/Charge/Trace.lean), [Three.Charge.Limit](../Quench/Three/Charge/Limit.lean) and [Three.Charge.Bound](../Quench/Three/Charge/Bound.lean) deduce a lower bound on the projected spin trace, first at finite size and then in the limiting torus at every positive pair of arc lengths. Taking the longer arc to infinity in [Three.Charge.Leading](../Quench/Three/Charge/Leading.lean) isolates the first charged doublet. [Three.Dilation.AngularCharge](../Quench/Three/Dilation/AngularCharge.lean) integrates the resulting inequality and [Three.Spin.Dilation](../Quench/Three/Spin/Dilation.lean) applies the radial classification. At all circumference ratios tending to any fixed positive number `p`, `Magnetic.doublet_regular` proves the ratio of the squared one-site spin transition weights between the exact lowest two energy levels tends to `p^(-4/15)`. The proof permits a slowly varying factor in the absolute weights.
