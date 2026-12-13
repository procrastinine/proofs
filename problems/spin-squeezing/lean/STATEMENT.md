# Which statements have Lean proofs?

For $N$ qubits let $X,Y,Q$ be the three components of total spin with eigenvalues $\pm1/2$ on one spin, $P=X^2+Y^2$ and $\mathcal C=P+Q^2$. A state is a complex vector with one amplitude per spin configuration. Hamiltonian evolution acts on this full vector space. Gibbs expectations use the trace over the same space. A rotationally invariant $K$ commutes with all three components and is Hermitian.

In the quench, $\Omega=|+x\rangle^{\otimes N}$ and $\psi(t)=e^{-itH}\Omega$. A witness for cost $q$ requires nonzero mean spin and a real unit vector perpendicular to that mean with $N$ times the variance of its spin component at most $q$ times the squared mean length. This gives the upper bound $\xi_R^2\le q$ on the squared Wineland parameter. A lower bound for all witnesses applies to every allowed readout axis.

## Free evolution from a polarized product

Start with [WeakAxisFirst](Squeezing/WeakAxisFirst.lean). The theorem `WeakAxis.Periodic.dipolar_first` uses every periodic square of side $L\ge2$, $N=L^2$. In [WeakAxisPeriodic](Squeezing/WeakAxisPeriodic.lean), the distance is the shortest Euclidean distance on the torus. For $i\ne j$, $J_{ij}$ is proportional to $|i-j|^{-3}$ and each row sums to one. The Hamiltonian is
\[
  H=-\sum_{i<j}J_{ij}\big(s_i^x s_j^x+s_i^y s_j^y+(1-g)s_i^z s_j^z\big).
\]
The only free parameter of this theorem is an exponent $a>23/12$, with $g=N^{-a}$ constant throughout each run. [The ordering of the sites](Squeezing/WeakAxisAngularOrder.lean) and [the relation to XXZ exchange](Squeezing/WeakAxisAngularXXZ.lean) are proved for the microscopic matrices.

With $z=gt/2$, the conclusion [FirstMinimum](Squeezing/WeakAxisFirst.lean) applies through $0\le z\le N^{5/6}$. The infimum is attained by a physical spin measurement for all sufficiently large samples. At any sequence of times in this interval, witnesses tending to zero exist exactly when $z\to\infty$ and $z/\sqrt N\to0$. For $z/N^{1/3}\to\kappa>0$, the signal tends to full polarization and
\[
  N^{2/3}\xi_R^2\longrightarrow \kappa^{-2}+\kappa^4/6.
\]
The minimum multiplied by $N^{2/3}$ tends to $3^{2/3}/2$, and every minimizing time has $z/N^{1/3}\to3^{1/6}$. [WeakAxisMinimumCriterion](Squeezing/WeakAxisMinimumCriterion.lean) proves the time criterion. [WeakAxisMinimumOptimum](Squeezing/WeakAxisMinimumOptimum.lean) proves the sharp constants and gives the time criterion for asymptotically optimal cost.

The general version `WeakAxis.graph_first` uses $H=K+g\sum_{ij}W_{ij}s_i^z s_j^z$ with ordered pairs. Write $\gamma$ for the common row sum up to errors of bounded total absolute value. The shear is $z=\gamma gt$. The [graph assumptions](Squeezing/WeakAxisAngularGraph.lean) require a positive lower bound on $\gamma$, a rotationally invariant $K$ annihilating the product, bounded axial rows and a comparison of exchange forms along a path. The [uniform spin estimate](Squeezing/WeakAxisAngularComparison.lean) follows from these hypotheses. The [protocol](Squeezing/WeakAxisAngularProtocol.lean) takes $g>0$ and $(1+N^2g)/N^{1/12}\to0$. The same proof applies to [nearest-neighbor rings](Squeezing/WeakAxisAngularCycle.lean) and [all summable powers on periodic cubes](Squeezing/WeakAxisPeriodic.lean).

For the same graph comparison, [uniform_ellipse](Squeezing/WeakAxisMinimumEllipse.lean) proves that all transverse variances agree with those for the collective rotation up to a relative error tending to zero uniformly in time and direction. At $z/N^{1/3}\to\kappa>0$, [tilt_limit and corrected_axis](Squeezing/WeakAxisMinimumTilt.lean) give the leading cost for a misaligned detector and show that the unit direction of $Y-(z-z^3/(2N))Q$ attains the optimum to leading order.

For open and periodic dipolar squares the [spatial estimate](../manuscript/spin-squeezing.pdf#nameddest=spatial-exchange) gives the first minimum through $z=N^{5/6}$ for $a>7/12$. The [two-site correction](../manuscript/spin-squeezing.pdf#nameddest=dipolar) gives it through $z=N^{3/4}$ for $a>1/2$, and gives polynomial gain for $a>3/8$. These extensions, their random axial bonds and the arbitrarily large sample result of the [weak anisotropy chapter](../manuscript/spin-squeezing.pdf#nameddest=weak-axis) are analytic results beyond these Lean theorems.

### Another time range on a nearest-neighbor chain

For a nearest-neighbor periodic chain, [WeakAxis.generator](Squeezing/WeakAxisChain.lean) is the sum of the singlet projectors plus $g\sum_i z_i z_{i+1}$. No measurement or control is used between preparation and readout. [WeakAxis.Window.finite](Squeezing/WeakAxisFinite.lean) simultaneously estimates the signal and the standard deviation on every transverse axis. Its hypotheses only involve the lengths, coupling and time. The proof uses [interval bounds](Squeezing/GraphEnergyClippedPathCycleBounds.lean), [reversal moments](Squeezing/WeakAxisEvolution.lean) and a [resolvent decomposition of the input](Squeezing/WeakAxisInput.lean) to control the [integrated error in the spin reading](Squeezing/WeakAxisReadout.lean).

[WeakAxis.Run.law](Squeezing/WeakAxisLaw.lean) proves $(gt)^2\xi_R^2\to1$ as the shear diverges and the explicit error goes to zero. In particular [WeakAxis.Power.squeezing and WeakAxis.Power.polarized](Squeezing/WeakAxisPower.lean) apply to $N=k^{120}$, $g=k^{-220}$ and $t=k^{232}$ for $k$ an integer tending to infinity. They give $N^{1/5}\xi_R^2\to1$ and a signal tending to full polarization uniformly up to readout. The powers allow integer comparison lengths in the proof.

### Growing local spin and limits from charge conservation

For growing spin per site, [SpinWave.Modes](Squeezing/SpinWaveCriterion.lean) gives the spin measurement bound from the normal modes and error estimates, and [SpinWave.two_iff](Squeezing/SpinWaveResolved.lean) relates two times to the low frequencies. The passage from the microscopic spin evolution to these modes is formalized in part. It includes [spatial localization](Squeezing/WaveLocalizationGraph.lean), [commutator estimates](Squeezing/WaveQuantumCommutator.lean) and [propagation of moments](Squeezing/WaveQuantumMoments.lean). The [spin representation](Squeezing/WaveQuantumHPPhysical.lean) and [comparison of spin fluctuations](Squeezing/WaveQuantumHPComparison.lean) derive the spin estimates given an auxiliary oscillator trajectory and bounds on its moments and measured fields. Constructing that trajectory with the requisite uniform estimates and assembling the spin-size limit remain outside this formal result.

A spin reading can be limited by the initial distribution of the conserved spin even if the Hamiltonian is unknown. [ChargeLimit.quench](Squeezing/ChargeLimitUniversal.lean) and [ChargeLimit.universal](Squeezing/ChargeLimitUniversal.lean) give a lower bound for any fixed coefficient less than two in front of $\log(Np^2)/(Np^4)$ as $Np^2$ grows. Here $p$ is the polarization of each input spin. [ChargeLimit.necessity](Squeezing/ChargeLimitNecessity.lean) and [ChargeLimit.attainable_iff](Squeezing/ChargeLimitDecision.lean) show that $Np^4/\log N\to\infty$ is necessary and sufficient when the optimization allows every charge-preserving unitary. The subleading terms in the [analytic bound](../manuscript/spin-squeezing.pdf#nameddest=charge-limit) are outside these statements.

For a given magnet the question is what its own Hamiltonian can do. The formal results here leave the growth of the gain from the fully polarized product open for the spin-half XY Hamiltonian with fixed dipolar exchange on a square or fixed nearest-neighbor exchange on a cube.

## When the equilibrium spectrum predicts squeezing

For a Hamiltonian $H$ on a growing number of qubits with $[H,Q]=0$, write $M=(X+iY)/N$ and let $\rho$ be the Gibbs state. Assume the operators in the Hamiltonian each act on a bounded number of sites with uniformly bounded sum of norms incident to a site. In [SpectrumSystem](Squeezing/SpectrumSystem.lean), `RotationSpectrum.Spin.System.Order` adds two static hypotheses, $M^*M\to m^2>0$ in thermal mean square and $\beta\langle Q^2\rangle/N\to\chi\in(0,\infty)$. The latter is the raw moment unless the mean charge is zero. No relaxation or velocity estimate is assumed.

Set $q=Q/\sqrt N$. For $u$ fixed define the echo error as the thermal mean square of
\[
      M(u\chi\sqrt N)-M e^{iuq}.
\]
[System.two_all, two_iff and two_joint](Squeezing/SpectrumDecision.lean) show that vanishing at $u=2\pi,2\pi\sqrt2$ is equivalent to vanishing at every fixed $u$, to optimal normalized thermal displacement along some $1\ll t\ll\sqrt N$, and to a Gaussian limit of the joint charge and frequency law on a line. [Law.two_echo](Squeezing/SpectrumEcho.lean) proves the quantitative inequality with constant 128. [Magnet.local_speed](Squeezing/SpectrumLocalSpeed.lean) bounds the thermal speed by two equal-time commutators. [Velocity.iterated_gaussian](Squeezing/VelocityStationary.lean) controls every time derivative of a local fluctuation of positive order, uniformly in time. These results start from physical operators and Gibbs traces.

For the frequency law the formal variables are $r=\beta/\chi$, $\varepsilon=N^{-1/2}$, $z=\chi\sqrt N(E_j-E_i)$, $u=t/(\chi\sqrt N)$. The transition operator is $A=(M/m)(3/2-M^*M/(2m^2))$. The weights are $r p_i |A_{ji}|^2$ with Gibbs probabilities $p_i$. The probability law normalizes these weights, and in the limit $(q,z)$ has the law $(G,G)$ with $G$ Gaussian of variance $1/r$. [Ordered.every_iff](Squeezing/SpectrumGibbs.lean) characterizes the stronger statement with *all* such times by a bound on the spectral weight of low physical frequencies.

For an abstract transfer of the spin signal and covariance, [System.two_gain](Squeezing/SpectrumDecision.lean) uses [Entries](Squeezing/SpectrumReadout.lean), an explicit hypothesis transferring thermal motion to the prepared density matrices. It requires the limiting mean and three scaled covariance entries from the paper. [Entries.limit_cost](Squeezing/SpectrumReadout.lean) gives matching attainable and necessary costs for any positive limiting filtered power. [The analytic proof](../manuscript/spin-squeezing.pdf#nameddest=rotation-spectrum) derives the transfer for an orientation reading and also proves a comparison with well aligned full-rank angular averages.

For the direct preparation, [Velocity.Pointer.scalable](Squeezing/VelocityPointerDirect.lean) starts from the two thermal echoes and order. The initial Gibbs state undergoes two finite spin measurements, a rotation depending on the outcomes, and averaging over all of them. The theorem gives the final spin witness, including uniform contrast, for the output of this specified preparation. [Velocity.Pointer.initial_bounds](Squeezing/VelocityPointerFloor.lean) proves that the initial noise is at the independent-spin scale.

## Free evolution after removal of a field

Prepare a Gibbs state or ground state of $H-hX$ with $h>0$ and let it evolve under $H$. If $\|[X,[H,X]]\|\le C$, [gibbs_release and ground_release](Squeezing/FieldReleaseStates.lean) bound the loss of $\langle X\rangle$ between zero and $Cht^2/2$ at every time. More generally, [Passive.survival](Squeezing/FieldRelease.lean) allows a state whose energy for $H-hX$ can be lowered by at most $\delta$ under unitary transformations. The lower bound becomes $-\delta/h$ and the upper bound gains $\sqrt{2C\delta}\,|t|$.

For a Gibbs preparation with $[H,Q]=0$ and half-turn symmetry about $x$ of $H$, [gibbs_charge](Squeezing/FieldReleaseCharge.lean) proves a spin witness. When $\langle X\rangle_0>0$ and $Cht^2\le\langle X\rangle_0$, the signal stays at least half its initial value and the cost along $Q$ is at most four times its initial value. Here the subscript zero denotes the moment of release.

## Ground states selected by a field

Here the state is a ground vector of $H-hX$. No assertion about the time required to prepare it is implicit.

* [FieldGround.neutral_squeezing](Squeezing/FieldGroundNeutral.lean) gives a preparation from a neutral ordered ground vector by a linear filter in $X$, with axial variance $1/2$. [FieldGround.ordered_squeezing](Squeezing/FieldGroundSpin.lean) uses the response to a field. The [history estimate](Squeezing/FieldGroundHistory.lean) requires a representation by histories with the stated bounds and spectral hypotheses. The full time-dependent evolution of a field ramp is outside this formalization.

## Special cases

These proofs concern additional restrictions on the magnet, the input or the choice of measurement time.

### Power laws and general graphs

Let $P$ be the matrix obtained by normalizing the inverse power $r^{-\alpha}$ of the shortest Euclidean distance on a $d$-dimensional torus, with zero diagonal and row sum one. The Hamiltonian is the sum over unordered pairs of
\[
   -P_{ij}\big[J(s_i^xs_j^x+s_i^ys_j^y)+J_zs_i^zs_j^z\big],
        \qquad 0\le J_z<J.
\]
In [GraphEnergyTorusPower](Squeezing/GraphEnergyTorusPower.lean), the only size parameter is the side length $k+2$. Every dimension $d>0$ and every real exponent in the stated range is allowed. [Torus.scalable](Squeezing/GraphEnergyTorusPower.lean) gives a polarized quench with scalable gain for $0\le\alpha<3d/4$, while [Torus.cubic and minimum](Squeezing/GraphEnergyTorusPower.lean) give the $N^{-2/3}$ law for $\alpha\le7d/12$ and its sharp constant $3^{2/3}/2$ below the endpoint. For $\alpha<d$, [Torus.exact_matching and thermal_equivalences](Squeezing/GraphEnergyTorusThermal.lean) give exact matching at positive inverse temperatures tending to infinity. For any nonnegative inverse temperatures, convergence of the energy per site to that of the product, saturation of planar order in mean square, and vanishing entropy per site are each equivalent to cooling to zero temperature.

For the more general exchange matrices and rotational term with a bound on the loss of total spin, [Parameters.comparison](Squeezing/GraphDynamicsComparison.lean) bounds the spin action error by a constant times $tR$, where $R$ includes the squared Frobenius norms of the centered interactions. The argument uses a bound on nonuniform exchange in terms of loss of total spin, then estimates escape through a range of intermediate spin sectors. [Graphs.scalable, critical, minimum and optimizer](Squeezing/GraphDynamicsFamily.lean) turn this comparison into the quench results, including the optimal time. [dimer_minimum](Squeezing/GraphDynamicsDimer.lean) gives the dynamical result for arbitrary disjoint pairs within the stated bounds. The separate finite-temperature calculation for the example in §7 and the shorter-time result in §6 are analytic proofs.

### Resonant exchange and a continuum of frequencies

For a spin density with the same conserved charge variance as the polarized product, write $p=2\langle X\rangle/N$, $b=4\operatorname{Cov}(Q,Y)/N$, $v=4\operatorname{Var}(Y)/N$. The best linear prediction of $Y$ from $Q$ leaves a normalized variance $v-b^2$. Formal estimates compare the projected vectors, which can control the small difference even when its two terms are large.

* For resonant exchange, [ExchangeStar.uniform](Squeezing/ExchangeStarExpansion.lean) bounds the seventh-order remainder of the measured sine uniformly on compact time intervals. [Star.Limits](Squeezing/StarLimits.lean) computes the first five even moments of the normalized product charge and their limits. Given the spin-vector expansion for resonant exchange, [Star.Path.resolved_cost and sharp](Squeezing/StarCost.lean) imply the optimized cost for arbitrary convergent coefficient ratios, including bounded residual noise. The proof treats transitions into a second spin representation orthogonally and proves the numerical coefficients $6,120,2$ of the limiting variance. The identification of the full qubit evolution with that expansion and the matched thermal comparison are analytic proofs in the paper.
* For the pair frequencies, [Frequency.full_law](Squeezing/PairFrequencyGapped.lean) and [Frequency.uniform](Squeezing/PairFrequencyUniform.lean) evaluate the discrete sums, including the coefficient $\pi rg^2/(2W)$ for a flat density. [Comparison.of_vectors](Squeezing/PairComparison.lean) bounds the response and the residual variance from an error in the spin vector. [Approx.gain_iff](Squeezing/PairCost.lean) proves necessity and sufficiency of $s^2/(1+D)\to\infty$ and the sharp cost in that regime. [Approx.crossover](Squeezing/PairCrossover.lean) gives the limit $1/(1+L^2)$ when $D\to\infty$ and $s/\sqrt{1+D}\to L$. Here $s$ is the accumulated shear, $D$ the contribution from singlets. These results take the microscopic spin-action comparison and contrast as hypotheses. The paper derives them from the Hamiltonian.

### A second layer with a conserved spin

[Layer.Thermal.spectral_pair](Squeezing/LayerSpectralPair.lean) constructs two physical Hamiltonians with the same product energy, unique exact inverse temperatures converging to a common positive limit, and trace distance tending to zero on the measured layer. They have different limiting response and opposite answers to the line criterion. The proof uses the full spin multiplicities, finite Gibbs sums, and thermal estimates for the hidden dimers. [Layer.scalable_iff](Squeezing/LayerThreshold.lean) determines the product quench threshold for an arbitrary hidden population $M$ and $N$ measured spins. Gain is possible iff $M=o(N)$. [Layer.crossover](Squeezing/LayerCrossover.lean) describes the regime where $M$ is comparable to $N^{1/3}$.

### Thermal order and a polarized quench

For a sequence of finite systems growing without bound, $G(T)$ denotes the ability to achieve every positive target cost for all sufficiently large systems by a time between zero and $T_N$. The stronger version $G_*(T)$ also requires $(2\langle X\rangle/N)^2$ arbitrarily close to one at all earlier times. Thermal order at fixed inverse temperature $\beta>0$ means
\[
   \liminf \langle P\rangle_\beta/N^2>0,\qquad
   \langle Q^2\rangle_\beta/N^2\longrightarrow0.
\]
Matching the preparation energy is a separate assertion in the examples below.

* [Quadratic.gain_iff and Quadratic.polarized_correspondence](Squeezing/Correspondence.lean) apply to $H=K+a_NQ^2$, $a_N\ge0$. At arbitrary nonnegative horizons $G(T)\iff G_*(T)\iff a_N N T_N\to\infty$. Thermal order is equivalent to $\liminf\langle\mathcal C\rangle_\beta/N^2>0$ together with $G_*(N)$. These results use no relaxation assumption.
* [ProfileFamily.gain_iff](Squeezing/ProfileClock.lean) treats $H=K+F_N(Q)$ with $F_N$ even. Suppose the one-step difference of $F_N$ deviates from $b_N(2m+1)/N$ by at most $D_N(1+|m|^3)/N^3$ with nonnegative $b_N,D_N$. For $D_N T_N=O(N)$ the necessary and sufficient condition for either kind of gain is $b_NT_N\to\infty$. [RegularProfile.readout](Squeezing/ProfileQuench.lean) gives bounds on the fluctuations and the mean for the same evolving state.
* [BandFamily.correspondence and BandFamily.planar_test](Squeezing/ThermalClock.lean) compare this clock with a thermal observable. Suppose the error in the one-step energy is between zero and $B((m+1)^4-m^4)/N^3$ in the direction of increasing absolute charge, with $B$ uniform. At fixed positive $\beta$ with macroscopic $\mathcal C$, for $T_N\to\infty$ and $T_N=O(\sqrt N)$ the criterion is $\langle Q^2\rangle_\beta=o(NT_N)$. There is a version for a compact interval of positive temperatures with a planar lower bound. [ProfileRate](Squeezing/ProfileRate.lean) gives cost at most $1536 N^{-2/3}$ at $N^{1/3}/b_N$ for uniformly positive $b_N$ and bounded error coefficients.
* [ChargeWave.initial_test](Squeezing/OneState.lean) makes it possible to use a phase calculation for other Hamiltonians. It suffices that $H$ commute with $Q$ and that $H\Omega=(e+F(Q))\Omega$.

### Bounds at arbitrary times

The [binomial estimates](Squeezing/BinomialWindow.lean) transfer a small norm of the measured spin to simultaneous estimates of the phases at several separated charges. This step is important for lower bounds that allow revivals.

| Hamiltonian with rotational $K$ | Finite statement | Proof |
| --- | --- | --- |
| $K+a Q^2$ | $q>10^{-24}N^{-2/3}$ for all times | [ChargeWave.quadratic_floor](Squeezing/AllTime.lean) |
| $K+c Q^4$ | $q>10^{-24}$ for all times | [ChargeWave.quartic_floor](Squeezing/AllTime.lean) |
| $K+aQ^2+cQ^4$ | $q>10^{-24}N^{-4/5}$ for all times | [ChargeWave.mixed_floor](Squeezing/QuarticFloor.lean) |
| $K+Q^2/N+Q^4/N^3$ | At an explicit $t\in[N^{6/5}/48,N^{6/5}]$, cost at most $10^6N^{-4/5}$ and $\langle X\rangle\ge N/2-384N^{4/5}$ | [QuarticReadout.optimal_power](Squeezing/ThermalSeparation.lean) |

The floor estimates apply from $N=10^{10}$. The explicit late upper bound uses $N\ge1536^5$. The constants are sufficient bounds and can be very loose. The late readout allows loss of contrast earlier in the evolution. The sharp asymptotic constants, the inverse criterion for general polynomial phases and the degree law beyond fourth degree for charge phases have analytic proofs.

### Matching the energy

The following examples specify the graph, Hamiltonian, Gibbs energy and polarization. Conditions on the mass and cuts of a signed exchange graph are proved separately from the charge dynamics.

* [QuarticThermal.matched_rate](Squeezing/MatchedRate.lean) gives an ordered family with bounded $\langle Q^2\rangle/N$ and cost $O(N^{-2/3})$ before any fixed fractional loss of contrast. [QuarticThermal.soft_counterexample](Squeezing/SoftExample.lean) gives order and bounded $\langle Q^2\rangle/N$ together with a positive floor at every time. These fixed-temperature statements select a subsequence and allow a common energy multiplier tending to one.
* [QuarticReadout.separation](Squeezing/ThermalSeparation.lean) compares the expectations of every operator of norm at most one in two Gibbs states. Their difference is exponentially small, although one quench has a constant floor and the other reaches $O(N^{-4/5})$. This construction uses a projector involving all spins.
* [QuarticThermal.Spectator.Cell.thermal_separation](Squeezing/QuarticThermalSpectatorSeparation.lean) instead uses interactions on at most $4k+6$ spins for any fixed $k\ge1$. On $N=256n$ spins, both preparation energies agree. Each Gibbs energy equals that value at its own $\beta\in[1/68,64]$, with $\langle P\rangle\ge N^2/8$ and $\langle Q^2\rangle=O_k(N)$. Every norm-one observable agrees to $O_k(n^{-k})$. The two dynamical conclusions persist, including an earlier $O(N^{-2/3})$ readout in the positive example. The separate four-spin construction with asymptotically coincident temperatures for order and curvature uses a thermodynamic argument outside Lean.
* [Disordered.matched](Squeezing/DisorderedCrossing.lean) and [Disordered.readout](Squeezing/DisorderedReadout.lean) show that the dynamical gain alone need not imply planar order at the same energy. Signed dimers together with $Q^2/N+Q^4/N^3$ give only linear thermal second moments and achieve both quench rates.

### Ground states with additional energy bounds

* [FieldGround.crossover_floor and crossover_upper](Squeezing/FieldGroundScale.lean) apply to $H=K+aQ^2$, $a\ge0$. At contrast $\langle X\rangle\ge m N$ and $h>0$, the cost is comparable, up to constants depending on $m$, to $1/N+\sqrt{h/(h+aN)}$. [FieldGroundParity](Squeezing/FieldGroundParity.lean) distinguishes even and odd numbers of spins at small fields.
* [FieldGround.window_iff_selected](Squeezing/FieldGroundScaling.lean) and [FieldGround.robust_window_iff](Squeezing/FieldGroundRobust.lean) apply to a target $p_N\to0$ with $Np_N\ge1$. Suppose $a>0$ and $K+aQ^2-CaNp_N\le H\le K+CaQ^2+CaNp_N$ as quadratic forms for fixed $C$. The existence of a normalized vector with macroscopic $\mathcal C$ at energy $O(a(Np_N)^2)$ above the minimum of $K$ is equivalent to the existence of a positive field and a ground vector with macroscopic contrast and cost $O(p_N)$. A fixed multiple of $aNp_N^2$ works for every ground vector. The comparison does not require $H$ to commute with $K$ or $Q$.
