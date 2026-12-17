# What Lean proves about spin memory

[Paper](../manuscript/mbl.pdf) · [Statement index](formalization.yaml) · [Further results and special cases](SUPPLEMENT.md) · [Build instructions](README.md#checking-the-proofs)

Suppose one spin is polarized in a chain at infinite temperature. In [equation (1.2)](../manuscript/mbl.pdf#page=4) the memory of this polarization is
\[
 M(T)=\mathbb E\left\|T^{-1}\int_0^T Z_0(t)\,dt\right\|_2^2 .
\]
Here \(\tau\) is normalized trace, \(\|F\|_2^2=\tau(F^*F)\), and \(\mathbb E\) averages the disorder. The question concerns the limit of this quantity on the infinite line. In a finite system, [Plateau.lean](Mbl/Memory/Plateau.lean) identifies the persistent part of an observable with its projection onto the commutant, including all matrix elements inside degenerate energy levels.

## Theorem 1.1 in the Heisenberg chain

For the open spin-\(1/2\) chain with unit exchange and independent uniform longitudinal fields on \([-W,W]\), [Theorem 1.1](../manuscript/mbl.pdf#page=4) is proved in [Theorem.lean](Mbl/Heisenberg/Theorem.lean) as `Mbl.Heisenberg.heisenberg_subdiffusion`. Its [statement](Mbl/Heisenberg/Statement.lean) uses only Mathlib. You can read the definitions there without opening any files from the proof.

Fix \(W\) before taking any volume or time limit. With \(\zeta=\exp(-c\log W\log\log W)\), the same absolute \(c>0\) works in all three experiments for every sufficiently large \(W\). An explicit sufficient choice in `heisenberg_explicit` is \(c=1/262144\) for \(W>1\) and \(\log\log W\ge1000\). This enormous threshold comes from bounds on the construction. It gives no estimate of a transition.

1. **Spreading.** The field average \(C(r,t)\) of the infinite-volume response to a spin polarized at zero sums to one. Although individual terms may have either sign, the absolutely convergent second moment satisfies
   \[
       0\le\sum_r r^2 C(r,t)\le C_W(1+|t|)^\zeta
   \]
   at every real time. The constant \(C_W\) is independent of time.
2. **Domain wall.** Start with spins up through a fixed site \(x\) and down to its right. In almost every sample, a single \(K\) works for all times, all open intervals through the cut and the infinite line. At time \(t\) the probability of observing at least \(K(1+|t|)^\zeta+u\) down spins on the left is at most \(2e^{-u}\) for every \(u\ge0\). The probability is over a single quantum measurement. The exponential moment of \(K\) is over the fields. The proof gives the stronger bound \(e^{-u}\) in [`WallControl.probabilities`](Mbl/Heisenberg/Interpretation/Limits.lean).
3. **Memory.** For each fixed finite inverse temperature \(\beta\), let \(f(t)\) be the real connected autocorrelation of the Pauli spin \(Z_0\) in the infinite-volume Gibbs state of the sample. Almost surely there is a \(B>0\) such that
   \[
      \frac{2}{T^2}\int_0^T (T-t) f(t)\,dt \ \ge\ B T^{-\zeta}
      \qquad(T\ge1).
   \]
   The exceptional set and \(B\) may depend on \(\beta\). A positive permanent memory would require a lower bound that stays positive as \(T\) grows.

[Corollaries.lean](Mbl/Heisenberg/Corollaries.lean) proves that the second moment divided by time tends to zero. More generally, for each \(a>0\) one can fix \(W\) large enough that \(m_2(t)=o(t^a)\) and, at each fixed \(\beta\), almost surely \(f(t)\) is neither absolutely integrable on any time tail nor \(O(t^{-a})\). For the wall, the probability of seeing at least \(\sqrt L\) down spins on the left is at most \(e^{-\sqrt L/2}\) at any chosen time up to \(L^4\), almost surely for all sufficiently large \(L\).

### What this says about permanent memory

At infinite temperature, [SpinMemory.lean](Mbl/Heisenberg/Interpretation/SpinMemory.lean) identifies \(M(T)\) in (1.2) with the disorder average of the triangular autocorrelation. For all \(S,T>0\) and every \(W\), it proves
\[
  M(T)\le M(S)+2S/T,\qquad
  \lim_{T\to\infty}M(T)=\inf_{S>0}M(S).
\]
This infimum equals the average of the sample infima. At the explicit disorder threshold above, \(M(T)\ge B_W T^{-\zeta}\) for \(T\ge1\) with a deterministic \(B_W>0\). The bound is compatible with a zero limit. [TimeLimit.lean](Mbl/Heisenberg/Interpretation/TimeLimit.lean) proves the limit formula for the connected triangular average in almost every sample at every finite inverse temperature.

### Transfer for other initial states

For a general initial state, measure the number of up spins on the left twice. Each measurement projects onto a whole count sector, so superpositions within that sector retain their relative phases. The [law of the difference](Mbl/Heisenberg/Transfer/Line.lean) converges on the infinite line even though the two individual counts may diverge. At every field strength the error is uniform over events, compatible states and times in any compact interval. For the wall the difference is minus the number of overturned spins.

Under the same strong-disorder assumptions as above, [`heisenberg_transfer`](Mbl/Heisenberg/Transfer/Theorem.lean) bounds the probability of an absolute count change of at least \(a+u\) by \(2e^{-u}\), where \(a=K_x(1+|t|)^\zeta\) and \(u\ge0\). At a fixed cut, one random \(K_x\) with a finite exponential moment works simultaneously for all times, all initial states and all open intervals through the cut, as well as the infinite line. Even without an initial measurement, in finite volume the [operator norm](Mbl/Heisenberg/Transfer/Coherent.lean) from counts at most \(r\) to counts at least \(r+a+u\) is at most \(e^{-u/2}\), with the same bound for a decrease. This proves the transfer tail in the Heisenberg setting of Theorem 1.1. The more general assumptions in Theorem 2.1 are discussed below.

### From the measurements to the infinite line

The statement starts from a basis of spin configurations on a finite subset of \(\mathbb Z\). On each included bond, the matrix is half a swap minus one quarter of the identity. [Exchange.lean](Mbl/Heisenberg/Interpretation/Exchange.lean) proves that it equals \((X_i X_{i+1}+Y_i Y_{i+1}+Z_i Z_{i+1})/4\). The field contribution is \(W h_i Z_i/2\). [Interpretation/Statement.lean](Mbl/Heisenberg/Interpretation/Statement.lean) checks the field law, the Born probabilities and the Gibbs centering against the definitions used in the proof.

Limits are taken over finite subsets ordered by inclusion, so they hold along every increasing exhaustion by open intervals. [`physical_limits`](Mbl/Heisenberg/Interpretation/Limits.lean) gives the convergence and normalization at every disorder strength. The spin profile is obtained by averaging after the volume limit. For the wall, the probabilities converge uniformly over all events at each fixed time. The [thermal correlation](Mbl/Heisenberg/Interpretation/ThermalLimits.lean) converges locally uniformly in time, and the [mean subtracted from the spin](Mbl/Heisenberg/Interpretation/Centering.lean) has its own Gibbs limit.

### Why long intervals suffice

To bound the current through a cut, it is enough to find a nearby interval of length \(\ell\) where a small change to the left charge makes it almost conserved. In [Interval.lean](Mbl/Heisenberg/Interval.lean) the correction is supported on the interval and has norm at most \(\ell\). For every sufficiently large \(\ell\) the construction works on an event determined by the fields there, with
\[
  \Pr(\text{success})\ge e^{-b\ell},\qquad
  \|[H,M_{\rm left}+D]\|\le (W+1)e^{-2\ell},\qquad
  3b<\zeta.
\]
The same event works for every surrounding volume. [Search.lean](Mbl/Heisenberg/Search.lean) bounds the distance to success by testing disjoint intervals. As the observation time grows one can use a longer interval, balancing its distance against the accumulated current.

To construct these intervals the Lean proof uses a weaker form of diagonalization than the exact spectral conclusion of [Theorem 4.1](../manuscript/mbl.pdf#page=78). Here is how it obtains the required accuracy.

* In units of \(W\), starting in the [spin basis](Mbl/Heisenberg/Preparation/Bare.lean) already gives the power \(W^{-c}\) in `heisenberg_power`. To gain the additional \(\log\log W\) in the exponent, the proof first [chooses cuts](Mbl/Heisenberg/Collar/Reduction.lean) and [diagonalizes the small regions between them](Mbl/Heisenberg/Preparation/Atlas.lean). It controls how the resulting levels vary with selected fields. [Strong.lean](Mbl/Heisenberg/Preparation/Strong.lean) combines these estimates at [scales fixed by \(W\)](Mbl/Heisenberg/Preparation/Parameters.lean).
* The [rotation expansion](Mbl/Heisenberg/Rotation/History.lean) processes intervals in order of length. [Tree estimates](Mbl/Heisenberg/Trees/Theorem.lean) control the products of small denominators. A [joint field estimate](Mbl/Intervals/Joint.lean) controls the cost of excluding resonances. The [unitary conjugations](Mbl/Heisenberg/Rotation/Evaluation.lean) are exact, with a controlled remainder from a finite Taylor expansion. This yields an [exponentially small off-diagonal error](Mbl/Heisenberg/Rotation/Diagonalization.lean).
* [Residual.lean](Mbl/Heisenberg/Rotation/Residual.lean) transports the charge of half the interval back through the change of basis and bounds its commutator with the full Hamiltonian, including the two boundary bonds. [Scales.lean](Mbl/Heisenberg/Preparation/Scales.lean) passes from whole cells to every sufficiently large physical length. The [interval estimate](Mbl/Heisenberg/Theorem.lean) now has no assumptions on the success of the construction.

[Control.lean](Mbl/Heisenberg/Control.lean) uses this estimate for all three experiments. For memory it needs a pair of intervals around the observed site and a nonzero overlap with the intervening charge. At nonzero \(\beta\), [AlmostSure.lean](Mbl/Heisenberg/Thermal/AlmostSure.lean) proves this by varying finitely many fields, using analyticity in each coordinate. At \(\beta=0\) the [product trace](Mbl/Heisenberg/Thermal/Trace.lean) gives the overlap directly. No assumption about level statistics, localized eigenstates or the existence of a permanent record enters Theorem 1.1.

## How transfer across one bond can force memory

At infinite temperature measure the charge to the left of the bond, wait for the absolute difference of two independent uniform times in \([0,T]\), then repeat the measurement. Divide the change by the standard deviation of the single-site charge. For an up-spin count this doubles the net number of spins transferred. Let \(p_T(R)\) be the probability that the absolute normalized change is at most \(R\), including the time and disorder averages.

**One spin.** For [Theorem 2.2](../manuscript/mbl.pdf#page=15)(i), [Spin.lean](Mbl/Retention/Spin.lean) specifies a joint measurement on an array of \(k\) adjacent blocks of length \(n\). The following hypotheses describe its use in the proof.

* Each time separately has independent centered site readings of unit variance. They have finite fourth moments with a common bound on the initial fourth moments. The two times can be dependent.
* Each cut has the same distribution of the absolute transfer. The change of the charge between two adjacent cuts equals the difference of their transfers.
* The two-time correlation of each site is at most \(M\). Each difference of two sites has nonnegative two-time correlation. Averaging over a triangular time window gives this positivity in the physical experiment.

Given such laws for all \(k,n\), `Mbl.Retention.spin_memory` proves, uniformly over the laws,
\[
   p_T(R)\ge \tfrac12+\epsilon \quad\Longrightarrow\quad
        M\ge c_\epsilon/(1+R)^2 .
\]
The constant also depends on the fourth moment bound. The [proof for product marginals](Mbl/Retention/Sites.lean) and the [choice of scale](Mbl/Counting/Retention.lean) use no moment of transfer. [Record.lean](Mbl/Counting/Record.lean) proves that if \(M\) has a limit, a fixed \(R\) and margin at arbitrarily late windows force that limit to be positive.

**A block of spins.** For part (ii), [BlockRetention.lean](Mbl/Counting/BlockRetention.lean) uses a finite alphabet and a normalized one-site distribution. It suffices that the finite measurements have the product marginal for each block at each time, that charge balance holds and that the individual transfer probabilities and connected block correlations have the specified stationary limits. From \(p_T(R)\ge\epsilon\) the result gives a length \(n\le C\epsilon^{-5}(1+R)^2\) and a frequency \(|\theta|\le1\) for which the sine or cosine of \(\theta\) times the block charge has connected memory at least \(\epsilon^2/16\). The proof averages over differences of a finite grid of angles. This also proves that if all such fixed observables lose their memory then \(p_T(R)\to0\) for every fixed \(R\).

[BlockTrace.lean](Mbl/Counting/BlockTrace.lean) identifies the measured connected correlation with the triangular average of the centered matrix autocorrelation. It specifies the sampling law by the probabilities of a joint projective measurement, with degeneracies allowed. Constructing a common measurement space for the chain and proving the required thermodynamic limits are separate steps in the paper.

## How to test for a bounded transfer range

Let \(M_L\) be the measured left charge and let \(d_L\) be its distance in normalized Hilbert–Schmidt norm to the matrices commuting with the finite Hamiltonian. [CorrectionCost.lean](Mbl/Counting/CorrectionCost.lean) proves the minimization statement. With \(X\) the unscaled transfer in the tracial experiment, [Correction.lean](Mbl/Counting/Correction.lean) proves [equation (2.35)](../manuscript/mbl.pdf#page=25) for any finite Hermitian Hamiltonian,
\[
 \mathbb E_{\tau,t}X^2=\|M_L(t)-M_L\|_2^2\le4d_L^2,\qquad
 \lim_{T\to\infty}\int_0^T\frac{2(T-t)}{T^2}
     \mathbb E_{\tau,t}X^2\,dt=2d_L^2 .
\]

For [Corollary 2.7](../manuscript/mbl.pdf#page=25), [OneCut.lean](Mbl/Counting/OneCut.lean) derives a spin conclusion when the finite cost bound holds on more than half the samples by a fixed margin. Under the rotation assumptions below, [TwistLaw.lean](Mbl/Counting/TwistLaw.lean) proves the result on **any fixed positive fraction** of samples along a subsequence. The correction cost hypothesis is open in the Heisenberg chain.

## Why the long-time test has no threshold

For [Theorem 2.3](../manuscript/mbl.pdf#page=17), [Twist.lean](Mbl/Counting/Twist.lean) and [TwistAngles.lean](Mbl/Counting/TwistAngles.lean) give uniform continuity at the identity from a positive measure of persistent angles, given the identities and spatial estimates for the translated rotations. [TwistLaw.lean](Mbl/Counting/TwistLaw.lean) relates this argument to the characteristic functions of the transfer. Its theorem `Rotation.permanent` uses the joint measurement windows and existence of the memory limit. [Quenched.lean](Mbl/Counting/Escape/Quenched.lean) and [SlidingReal.lean](Mbl/Counting/Escape/SlidingReal.lean) address almost every sample and uniformity in the starting time.

For [Corollary 2.4](../manuscript/mbl.pdf#page=20), [LocalRecord.lean](Mbl/Counting/LocalRecord.lean) proves the packing estimate for orthogonal local subspaces. With a vanishing relative loss for long blocks and the stated stationarity and integrability assumptions, it gives an invariant vector with the prescribed local projection and positive memory for observables overlapping it. The construction of the infinite spin system, verification of the spatial hypotheses and realization by bounded operators are in the paper.

## Tests using approximate eigenstates

The finite [forward](Mbl/Counting/QuasimodeForward.lean) and [reverse](Mbl/Counting/QuasimodeReverse.lean) estimates in [Theorem 2.5](../manuscript/mbl.pdf#page=21) relate the probability of a small transfer to the mass in a left-charge interval. [QuasimodeLimits.lean](Mbl/Counting/QuasimodeLimits.lean) treats the ordered limits. For separated readings [QuasimodeLattice.lean](Mbl/Counting/QuasimodeLattice.lean) gives the equivalence with a single count under the weak convergence and dichotomy hypotheses. [QuasimodeSchmidt.lean](Mbl/Counting/QuasimodeSchmidt.lean) treats vectors of definite total charge.

Without that symmetry, [EnergySchmidt.lean](Mbl/Counting/EnergySchmidt.lean) bounds one Schmidt weight using a strip of left and right energies. [EnergySchmidtLimit.lean](Mbl/Counting/EnergySchmidtLimit.lean) gives tightness from a frequent family under limiting hypotheses. [SchmidtFilter.lean](Mbl/Counting/SchmidtFilter.lean) and [SchmidtWitness.lean](Mbl/Counting/SchmidtWitness.lean) verify the resolvent argument of [Lemma 3.4](../manuscript/mbl.pdf#page=35) in the bases of the two halves, given a residual bound and the amplitude comparison with a positive observation. The formal bound uses a coarser constant depending on the fixed filter width.

[Sample.lean](Mbl/Counting/Round/Sample.lean) and [Harmonic.lean](Mbl/Counting/Round/Harmonic.lean) check the conditional averaging and the sum over decreasing ranks for [(3.11)](../manuscript/mbl.pdf#page=38). The projector identities, the random basis and the assignment of distinct product labels are outside Lean. The central-window comparison of [Proposition 3.7](../manuscript/mbl.pdf#page=42) and its extensions in [Appendix A](../manuscript/mbl.pdf#page=327) remain written proofs.

The low-frequency lower bounds at every wavelength for spin and energy currents, density waves and local memory in [Theorem 8.1](../manuscript/mbl.pdf#page=143) are proved in the manuscript only. Theorem 1.1 concerns a different set of inequalities.

[Chapter 9 on entanglement and quantum storage](../manuscript/mbl.pdf#page=190) also has written proofs only. The [bound for every late time window](../manuscript/mbl.pdf#page=223) concerns off-diagonal matrix elements. The [spin echo](../manuscript/mbl.pdf#page=226) relies on using the same exterior label across successive free evolutions. Neither conclusion is included in the Lean bounds on longitudinal spin measurements.

The arguments about [sums of paths](../manuscript/mbl.pdf#page=252), [influence of a distant region](../manuscript/mbl.pdf#page=276) and [permanent memory in one energy window](../manuscript/mbl.pdf#page=291) are in the paper only. In particular, the projection in Plateau.lean is for a finite system. [Theorem 12.1](../manuscript/mbl.pdf#page=291) concerns a shrinking window and the memory defined by taking the infinite line first.

## Transfer for more general chains and states

A successful interval in [Theorem 4.1](../manuscript/mbl.pdf#page=78) supplies a change of basis. In that basis the left charge can be replaced by a nearby charge \(Q\) commuting with a Hamiltonian \(H_0\), while \(H=H_0+E\). [Cut.lean](Mbl/Counting/Cut.lean) specifies the needed commutations and the decomposition of \(Q\) into a local part and a distant part commuting with the error. If \(\|M_L-Q\|\le d\) and \(e^{\|Q_{\rm loc}\|}\|E\|\le a\), the [propagator estimate](Mbl/Transport/Tilt.lean) and the [joint measurement formula](Mbl/Counting/Law.lean) yield
\[
 \mathbb P_{\sigma,t}(|X|\ge 2d+2|t|a+u)\le 2e^{-u}
\]
for every initial density matrix \(\sigma\).

How far away is an interval of length \(\ell\) with \(a\le C e^{-g\ell}\)? In [Search.lean](Mbl/Intervals/Search.lean) the input includes bounds on the preliminary exceptions and a covering of first failures by local tests. One must specify their supports and counts, admissible denominator lists and a cover on which changes of selected fields can be bounded by changes of the denominators. The [weighted inverse estimate](Mbl/Intervals/Inverse.lean) and [joint probability estimate](Mbl/Intervals/Joint.lean) turn the conditional one-site concentration law into bounds for the lists. The theorem `Pivots.System.success` gives a conditional success probability at least \(e^{-b\ell}\) with \(b=e^{-2pA}\) in the parameters of the paper.

[Intervals.lean](Mbl/Counting/Intervals.lean) combines these results for disjoint trials. Assuming each success provides the indicated charge approximation, `Mbl.Counting.transfer` gives the finite-volume tail in [Theorem 2.1](../manuscript/mbl.pdf#page=11) with any \(\alpha>b/(g+b)\). The same disorder prefactor has a finite exponential moment and works for every time, volume and state. [Uniform.lean](Mbl/Counting/Uniform.lean) also gives the implication directly from a bound on successive failures. For this general class of interactions the local tests, charge approximations and total variation limit for arbitrary initial states still require the written argument. For unit exchange and independent uniform fields the [Heisenberg proof](#transfer-for-other-initial-states) constructs the intervals and takes the limit for every compatible state.

## What the dynamics imply about transport

In [Theorem 3.9](../manuscript/mbl.pdf#page=47) the change in a density profile has squared norm at most \(C(1+t)^{2\delta}W_f\), where \(W_f\) is the sum of squared differences of its weights at neighboring sites. From this estimate [Transport.lean](Mbl/Transport/Transport.lean) bounds the exponentially regularized response by \(4C\eta^{1-2\delta}W_f\), the low-frequency current weight by \(8Cv^{2-2\delta}W_f\) and the density weight outside \([-v,v]\) by \(8Cv^{-2\delta}W_f\). For \(\delta<1/2\) the response vanishes at zero regulator, also after a volume limit if it exists at every positive regulator.

[Displacement.lean](Mbl/Transport/Displacement.lean) and [Bulk.lean](Mbl/Transport/Bulk.lean) identify the signed second spatial moment in [Theorem 3.17](../manuscript/mbl.pdf#page=57) with a squared norm in finite volume and bound it and the response per site. For the spin profile at infinite temperature in the Heisenberg chain, [SpatialBound.lean](Mbl/Heisenberg/SpatialBound.lean) proves the bound on the line. The full family of bulk limits and spectral estimates in Chapter 3 remains only partly formalized.

For [Theorem 3.14](../manuscript/mbl.pdf#page=53), [LocalSpectrumRandom.lean](Mbl/Limits/LocalSpectrumRandom.lean) starts with trial observables on both sides of a site, bounds on successive failures, a lower-tail estimate for their local overlap, and spectral laws with convergence of the local correlations. It proves simultaneous time and frequency window bounds with a random positive coefficient, nonintegrability of the autocorrelation on the line and divergence of the regularized local response. [LocalSpectrumProjection.lean](Mbl/Limits/LocalSpectrumProjection.lean) controls the loss on subtracting the component along the total energy. The proof of Theorem 1.1 obtains the time bound directly from the conserved spin. The quantitative lower tail and the general energy argument, which also covers chains without spin conservation, remain separate.

## The entanglement of a rare interval

In the proof of [Proposition 6.2](../manuscript/mbl.pdf#page=104), [BallisticExchange.lean](Mbl/Counting/BallisticExchange.lean) derives cancellation of the interior commutators from swap identities. [PowerDrop.lean](Mbl/Counting/PowerDrop.lean) gives the exact loss of squared norm on doubling the time. [PowerRealization.lean](Mbl/Counting/PowerRealization.lean), [PowerScale.lean](Mbl/Counting/PowerScale.lean) and [PowerGrowth.lean](Mbl/Counting/PowerGrowth.lean) derive the comparison of the two cuts and the growth bound for the two costs from finite-matrix estimates. [PowerCosts.lean](Mbl/Counting/PowerCosts.lean) and [PowerDecayUniform.lean](Mbl/Counting/PowerDecayUniform.lean) pass to a uniform power law and a finite-interval Schmidt bound. The remaining inputs include the local approximations to the infinite dynamics, estimates at the two ends, the initial trace overlap and uniform moment bounds.

[RarePattern.lean](Mbl/Counting/RarePattern.lean) proves the occurrence of many disjoint intervals for bounded independent fields of a common law. [MultipleCutsMoment.lean](Mbl/Counting/MultipleCutsMoment.lean) gives the exponential moment from joint probabilities dominated by a product law. [MultipleCuts.lean](Mbl/Counting/MultipleCuts.lean) gives the exception estimate of [Theorem 6.5](../manuscript/mbl.pdf#page=113) from this moment bound, the local estimates and the weight of the tested space. [MultipleCutsOverlap.lean](Mbl/Counting/MultipleCutsOverlap.lean) bounds the approximation fidelity. The finite-volume comparison with a prescribed sector or energy window is separate, as is the spectral-edge argument.

## A thermal region and a prescribed contact law

The boundary relaxation and readout results of [Theorem 6.11](../manuscript/mbl.pdf#page=133) and [Theorem 6.12](../manuscript/mbl.pdf#page=135) are in the written paper. The next chapter treats a finite quantum bath that couples directly to new spins. The distinction matters because the strength of each new coupling is an assumption in Quantum Sun.

For [Theorem 7.1](../manuscript/mbl.pdf#page=139), [AvalancheDraw.lean](Mbl/Sun/AvalancheDraw.lean) represents the field at a new spin by a conditional probability kernel of density bounded by \(\rho\). The previous Hamiltonian and the coupling are fixed by the past. The coupling is Hermitian, reverses the new sign and has mean squared normalized Hilbert–Schmidt norm at most \(g^2\alpha^{2r}\). In Lean the first spin has index \(j=0\), so \(r=1+\lfloor j/s\rfloor\) for \(s\) spins per shell. Write \(D\) for the initial bath dimension and \(q=2^{s/2}\alpha\).

* For \(q<1\), [`Controls.word`](Mbl/Sun/Avalanche.lean) bounds the disorder mean of the supremum over all finite volumes and real times of the probability of changing any spin beyond radius \(R\) by \(16\sqrt\pi\,\rho s^2g\sqrt D\,q^{R+1}/(1-\sqrt q)^2\). The supremum tends to zero almost surely as the radius increases.
* [`Controls.volume`](Mbl/Sun/AvalancheVolume.lean) first takes the volume limit on a fixed set of measured spins, locally uniformly in time, then enlarges the measured set. The bound on the supremum includes this limit.
* If the fields are almost surely bounded in each sample, [`Controls.atom`](Mbl/Sun/AvalancheAtom.lean) gives a common, strictly positive, sample-dependent lower bound for every added spin's time-averaged autocorrelation in every volume containing it and on the infinite system.

These results give no converse for \(q\ge1\). Whether a growing thermal region in a chain with fixed nearest-neighbor exchange has contacts that obey such a bound is open.
