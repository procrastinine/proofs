# Linear response at thermal times

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

In the low-temperature experiment, time is measured in units of the inverse temperature. These results give criteria for reconstructing the limiting curve, including tests on harmonics and on the spectrum at the midpoint of the imaginary-time circle.

## Thermal ages and equilibrium harmonics

In `Quench.Thermal`, `Trace` means a bounded continuous even function of
real time. For an arbitrary finite positive frequency measure the zero
harmonic is its total mass, while the m-th positive harmonic integrates
\(E^2/(E^2+m^2)\). In `Quench.ThermalTrace` and `Quench.ThermalHarmonic`
these values determine the trace through its Laplace transform at positive
integers. Twice the m-th harmonic bounds the mass on \(|E|\ge m\).

`Quench.ThermalCompact` and `Quench.ThermalLimit` use these facts to prove
`mode_limit_iff`. Given any nonempty first-countable space of modes, allow
a finite positive measure at each scale and mode. A continuous target
whose time sections are traces is the locally uniform limit of the
cosine readings exactly when every harmonic converges to the corresponding
target value along each convergent sequence of modes. The hypotheses
allow the dependence of the measures on the mode to be discontinuous at
every finite scale. `Quench.ThermalKubo` computes the circle coefficients
of the imaginary-time Kubo kernel including the value at zero energy.
This gives `equilibrium_criterion` for spectra common to the real and
imaginary time readings.

`Quench.ThermalSurvival` allows any joint law of a positive atomless delay
and a displacement. Weighting the survival event by the cosine of momentum
times displacement gives a trace whose harmonics are mixed Laplace and
cosine transforms of the law. In `Quench.ThermalPair` the mean and half
difference of independent identically distributed positive variables give
a squared-modulus formula. `Quench.ThermalBeta` specializes to the probability
density proportional to \((2\sinh(y/2))^{-x}\) on \(y>0\) for \(0<x<1\).
`Quench.ThermalProfile` gives `profile_criterion`, with explicit values
\[
 \left|\mathrm B((x+m+i\kappa)/2,1-x)\right|^2/
              \mathrm B(x/2,1-x)^2 .
\]
`Quench.ThermalDensity` and `Quench.ThermalIntegral` verify the change of
variables to displacement and delay. The profile is the cosine integral
over \(u>|T|,\ |r|<u\), with denominator \([2(\cosh u-\cosh r)]^x\)
and prefactor \(2/\mathrm B(x/2,1-x)^2\).

To identify the equilibrium kernel, `Quench.ThermalStrip` through
`Quench.ThermalContour` prove the contour deformation on the half-strip
from a positive angle to \(\pi\). The limit at the slit follows by
dominated convergence using a translate of the single-delay density.
`Quench.ThermalCylinder` then proves absolute integrability of
\(G_x(r,\theta)=[2(\cosh r-\cos\theta)]^{-x}\), its integral
\(I_x=\sin(\pi x)\mathrm B(x/2,1-x)^2\), and all its normalized
harmonics. In particular `cylinder_criterion` gives the two-way
convergence test directly with these equilibrium data.

The reverse identification uses `Quench.ThermalFourier` and
`Quench.ThermalUniqueness`. A `RegularCylinder` is absolutely integrable
on the cylinder, continuous away from \(r=0\) and invariant under both
reflections there. `sample_iff` recovers its values for \(r\ne0\) and
\(0<\theta\le2\pi\) from all cosine samples. `Quench.ThermalCluster`
allows equilibrium convergence along further subsequences.
Under this compactness hypothesis, `cluster_criterion` proves that
locally uniform convergence to the thermal profile is equivalent to
every regular equilibrium limit agreeing with \(G_x/I_x\) off the
zero-separation line. The compactness hypothesis concerns convergence
of the equilibrium harmonics along all converging sequences of momenta.

## Rigidity on the thermal cylinder

At each exceptional point \(c\) on the imaginary axis the transfer
bound gives \(|F(z)||\Re z|^b\le C|z-c|^x\) off the axis.
`Quench.ThermalRemoval` and `Quench.ThermalPowerBound` prove removability
for \(b\le2\) and \(b<1+x\). On a circle of radius \(r\) about \(z\)
the polynomial \((w-z)^2+2\Re(z)(w-z)+r^2\) has modulus
\(2r|\Re w|\). Applying the maximum principle to the function times
the square of this polynomial gives the required bound even for
centers on the axis. `Quench.ThermalContinuation` and
`Quench.ThermalRigidity` then continue a periodic amplitude through
both exceptional points and apply Liouville's theorem.

`Quench.ThermalBranch` through `Quench.ThermalFixed` apply this
argument to the ratio of a transfer amplitude to the reference
cylinder. The half-turn relation supplies the adjacent continuation
interval, and the remaining angular dependence is constant by a
second contour deformation and Fourier uniqueness. `TransferData.fixed`
identifies the normalized profile when the spatial transfer has the
stated phase, decay and growth bounds, the central continuation strip
is available and the time dependence at one spatial separation is
analytic on the angular strip and bounded on its central half.

`Quench.ThermalTransfer` and `Quench.ThermalPhase` establish the transfer
bounds for a positive measure on nonnegative rates and integer frequencies.
A single exponentially weighted nonnegative integral vanishes precisely
when \(h-x-l\in2\mathbb Z\) almost everywhere. This condition implies
\(h\ge x\) when \(x<1\). `Quench.ThermalMidpoint` obtains both
analytic continuations from separate exponential moments in energy
and momentum of all orders strictly below \(\pi\).

The converse uses positivity twice. In `Quench.ThermalPhaseConverse`,
the reference cylinder attains equality in a triangle inequality for
the spatial transfer at a half-turn. The resulting vanishing squared
error enforces the phase condition. `Quench.ThermalGaussian` and
`Quench.ThermalMoments` show that a characteristic function with
analytic continuation to a strip, bounded on closed substrips, has
all exponential moments of orders below its width. Gaussian smoothing
on the real line multiplies the spectral measure by a Gaussian of
increasing width. Continuing each smoothed identity and applying Fatou's
lemma proves the assertion. `Quench.ThermalMomentumConverse` applies it
at the opposite angular position \(\theta=\pi\).

`Quench.ThermalCriterion` combines the two directions. Here a
`CylinderSpectrum` requires a regular normalized cylinder with positive
spatial and midpoint representations, transfer growth of order at most
\(s^{-b}\) as \(s\downarrow0\), and exponential moments of all orders
below \(\pi\) for the midpoint energy. Under \(0<x<1\) and \(b<1+x\),
`CylinderSpectrum.thermal_iff` proves that on such an equilibrium limit,
locally uniform convergence to the thermal response is equivalent to
the phase condition and the midpoint momentum condition.
`SpectralLimits.criterion` gives the equivalence for arbitrary families
of such limits when every sequence admits a further represented limit
and each specified pair represents an equilibrium limit.


## A sharp signature in the midpoint spectrum

`Quench.ThermalDiamond` determines the whole domain of exponential
moments, including all its boundary points. At a represented limit
attaining the thermal profile, \(\int e^{ap+sE}\,d\nu\) is finite
exactly when \(|a|+|s|<\pi\). There it equals
\([2(\cos a+\cos s)]^{-x}/I_x\). The formula follows by continuation.
If the transform were finite at any point on or beyond that boundary,
it would be bounded on the segment back to the origin, contradicting
the formula.

`Quench.ThermalCharacteristic` and `Quench.ThermalProduct` give a
second characterization, for which a positive spatial transfer is
unnecessary. Assume a regular equilibrium limit with a midpoint
representation and all energy exponential moments below \(\pi\).
Then `CylinderLimit.product_iff` proves that locally uniform convergence
to the thermal response is equivalent to the following law. Push
\(4^x I_x\,\nu\) forward by \((p,E)\mapsto(E+p,E-p)\). The result is
the product of two copies of a probability measure with characteristic
function \(\cosh(t)^{-x}\). In particular the midpoint measure itself
is unique.


## From thermal lattice data to the criterion

The formal lattice assumptions of the thermal section are in
`Quench.ThermalChain`. For \(n_i\ge1\) tending to infinity, `Chain`
assumes positive midpoint measures supported on \(|p|\le\pi n_i\),
separate reflections in energy and momentum, integrability at each
interior imaginary time, and the lattice envelope with \(0\le b<2\).
It also assumes the Kubo identity for the scaled spatial cosine sum
and a finite positive mode spectrum. The real reading is its cosine
transform. The construction of these spectra and the equilibrium
bounds from a specific Hamiltonian are separate physical inputs.

`Quench.TightSequences` and `Quench.VagueSequence` derive extraction
on continuous compact tests from a uniform integral bound against any
positive continuous weight on a proper metric space. They also pass
eventual positive integral bounds to the limit. `Quench.LatticeCells`
and `Quench.ThermalEnvelope` turn the spatial sum into an integral and
split the power at coincident sites equally between the two coordinates.

`Quench.ThermalReflections` through `Quench.ThermalSites` use the
energy bound at zero separation and Poisson summation at every
interior angle. Fourier aliasing is uniformly small on the whole
Brillouin zone. The error vanishes for each smooth compact spatial
test. `Quench.ThermalCellBound` through `Quench.ThermalHarmonicLimit`
pass the envelope to the limit, remove the compact spatial cutoff
and take angular harmonics. `Chain.cylinder_limit` works along arbitrary
converging sequences of momenta. `Quench.ThermalInterior` and
`Quench.ThermalIdentification` identify the interior midpoint pair by
the measurements, without imposing continuity across the angular
seam.

Thus `Quench.ThermalMidpointCriterion` gives a lattice characterization
for every \(0<x<1\) without assuming a positive spatial transfer.
`Chain.midpoint_criterion` says that locally uniform convergence of
the response to the explicit thermal profile is equivalent to convergence
of the midpoint spectra on compact tests to a finite measure with the
product law above. It is equivalent to the same law on every limit
(`Chain.midpoint_clusters_criterion`). In this case `Chain.joint_domain`
gives the sharp domain and transform on every such limit.

To include a positive spatial transfer, `Quench.ThermalExpansion`
adds the representation of the pair at every positive lattice site
for angles in \([0,2\pi]\), with decay rates \(h\ge0\) and angular
momenta \(l\in\mathbb Z\). The zero mode has unit mass at each scale.
`Quench.ThermalTransferPacket` and `Quench.ThermalAngleLimit` recover
the interior values of every limiting transfer. Equicontinuity away
from the spatial origin then gives pointwise agreement
(`Expansion.point_value` and `Expansion.agreement`). In
`Quench.ThermalLatticeSpectrum` and `Quench.ThermalLatticeCriterion`,
`Expansion.criterion` proves the equivalence in Section 7 for
\(0<x<1,\ b<1+x\). Every spatial limit must obey the phase congruence
and every midpoint limit must have all absolute momentum exponential
moments of order below \(\pi\). The two families of limits can be
tested separately.

`Quench.ThermalScalar` and `Quench.ThermalResolution` give tests on
the original spectra (`Expansion.readings_criterion`). The integral of
the squared phase error damped by \(\exp(-h-|l|)\) must tend to zero.
For each \(j\ge0\), measure the exponential moment of order
\(\pi-1/(j+1)\) with a momentum cutoff equal to one through \(M\)
and linear down to zero at \(M+1\). There must be a common eventual
bound over all integer \(M\ge0\), although the starting scale may
depend on \(M\). These two requirements together are necessary and
sufficient for the same locally uniform thermal response limit. This
proof uses the momentum criterion directly and does not address its
spacelike reformulation or the large-time asymptotics.


## Which thermal towers can occur?

Section 11 concerns two possible offsets for the spatial transfer.
Let \(0<\alpha,\ \alpha+1/2<\beta<1-\alpha\), with \(p=2\beta-1\)
and \(B=\alpha+\beta\). Give the levels
\((h,l)=(i+j+2\lambda,i-j)\), \(i,j\ge0\), separate nonnegative
symmetric weight matrices \(\nu,\mu\) for \(\lambda=\alpha,\beta\).
Assume their combined mass through \(i+j\le n\) is bounded by
\(C(1+n)^u\), where \(u<\min(2p,B)\).

In `Quench.TowerLocality` the condition `Locality` requires the
imaginary part of the transfer series to vanish in the open spacelike
square. This is a distributional condition, tested against products
of smooth real functions supported strictly inside \((-\pi,\pi)\)
in each centered angular variable. The sums are cut at \(i+j\le n\).
Under these hypotheses `Quench.Tower.locality_rigidity` proves
\[
  \mu_{ij}=0,\qquad
  \nu_{ij}=A\,\frac{\Gamma(i+2\alpha)}{i!}
              \frac{\Gamma(j+2\alpha)}{j!},\qquad A\ge0 .
\]
Consequently the mass on \(i<M,\ j<N\) is \(O((MN)^{2\alpha})\)
(`ProductLaw.rectangle`). For the magnetic offsets \(1/15,2/3\),
`magnetic_rigidity` requires just \(u<2/3\) in the count.

* `Quench.TowerGamma` through `Quench.TowerExclusion` evaluate the
  gamma sums and the signed and stochastic transition weights.
  `Quench.TowerStationary` through `Quench.TowerRecovery` prove
  convergence of the Markov iterates and recover the lower family
  once the upper family is zero.
* `Quench.TowerRatios` through `Quench.TowerBootstrap` improve mixed
  moments of the upper family in finitely many steps. The resulting
  exclusion and the lower product law follow from two entrywise
  matrix identities in `Quench.TowerRigidity` (`matrix_rigidity`).
* `Quench.TowerTrial` through `Quench.TowerHarmonics` derive the
  identities from trigonometric tests by absolutely convergent
  binomial series. `Quench.TowerWindow` through `Quench.TowerLocality`
  recover those tests by smooth interior cutoffs. The theorem takes
  the allowed levels and their growth as hypotheses.


## When the lattice can approach either of two offsets

There is also a full transfer criterion at every \(0<x<1\) under the
thermal chain and expansion hypotheses with \(b<2\).
`Quench.ThermalTransferCriterion` proves
`Expansion.transfer_criterion`. The limit of the response is the thermal
profile if and only if the transfer measures converge on compact tests to
the following measure, with \(I_x\) the integral of the cylinder kernel.
\[
  (h,l)=(x+i+j,i-j),\qquad
  w_{ij}=\frac{\Gamma(i+x)\Gamma(j+x)}
               {I_x\,\Gamma(x)^2\,i!\,j!},\qquad i,j\ge0.
\]
The forward implication forces \(h\ge |l|+x\) in every limit. In
`Quench.ThermalTransferUniqueness` uniqueness follows from the
characteristic function after damping by \(\exp(-h)\). The modules
`Quench.ThermalChiralSeries` through `Quench.ThermalExactTransfer`
derive the formula by an absolutely convergent binomial expansion and
prove the count bound with exponent \(2x\).

For the two offsets of Section 11 set \(x=2\alpha\). Suppose every
transfer limit satisfies
\[
 h>|l|-2(1-\beta),\qquad h-l\in\{2\alpha,2\beta\}+2\mathbb Z
\]
almost everywhere and has mass \(O(M^u)\) through height \(M\ge1\)
for some \(u<\min(2p,B)\). These are the conditions `SparseOffsets`.
In `Quench.ThermalOffsetConverse`, each of the following tests is
necessary and sufficient for the thermal profile under the chain and
expansion hypotheses with normalized modes and \(b<2\).

* `Expansion.sparse_readings_criterion` requires `SparseOffsets` on each
  transfer limit and the midpoint momentum readings above.
* `Expansion.sparse_front_criterion` requires `SparseOffsets` and
  `AngularFront` on each transfer limit. The latter tests the vanishing
  imaginary part on the open spacelike square with smooth compact
  products. In `Quench.ThermalSpacelike` through
  `Quench.ThermalAngularLevels`, the midpoint momentum moments imply
  an \(O(r)\) estimate on every smaller square at real separation \(r\).
  Removing the damping on packet integrals then gives `AngularFront`
  for arbitrary transfer spectra. In the two towers this implies
  `Locality`. The reverse argument uses the exact lower product law
  and the unit normalization.

If \(b<\min(2p,B)\), the separate count estimate follows from the chain
envelope. The theorem `Expansion.offset_scalar_criterion` in
`Quench.ThermalOffsetScalar` gives an equivalent pair of measurements on
the original spectra. Keep `MomentumReadings`. For any fixed
\(-2\alpha\le\epsilon<2(1-\beta)\), require the integral of
\[
 e^{-h-|l|}
 \left[
   \min(1,\max(0,|l|-\epsilon-h))
   +\prod_{a\in\{\alpha,\beta\}}
      \left|e^{i\pi(h-l-2a)}-1\right|^2
 \right]
\]
to tend to zero. Thus frequencies can approach either phase before the
limit. `Expansion.magnetic_scalar_criterion` specializes to \(b<2/3\)
and \(-2/15\le\epsilon<2/3\). No assertion that either measured test
holds for the interacting Potts spin is made here. The general
distributional propagation test with a single phase and no threshold
is separate from the two-tower result.
