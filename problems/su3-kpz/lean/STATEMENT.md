# Transport theorems in terms of finite matrices

The first part explains the general Lie-algebra test, its consequences at finite temperature and the remaining assumptions in Lean. The rest of this guide gives the precise results for the permutation chain and for two diffusive models. For the status of each numbered statement see [formalization.yaml](formalization.yaml).

## Yangian symmetry and finite temperature

Let Hermitian matrices $D^a$ represent a compact simple Lie algebra on an irreducible nontrivial site. They correspond to an orthonormal basis in the invariant Lie form. Put $X=\sum_aD^a\otimes D^a$ and write $q$ for a nonzero real linear combination of the $D^a$. On a finite open chain with nearest-neighbour bond $h$, put

$$
 H_N=\sum_{j=1}^{N-1}h_{j,j+1},\qquad
 Y_N(q)=-i\sum_{x<y}[X_{xy},q_x].
$$

The [open-chain theorem](Kpz/Yangian/OpenTest.lean) takes any nonscalar Hermitian bond. With $\|A\|_2^2=\operatorname{Tr}(A^*A)/\dim\mathcal H_N$, it proves

$$
 \liminf_{N\to\infty}\frac{\|[H_N,Y_N(q)]\|_2^2}{N}=0
 \quad\Longleftrightarrow\quad
 \exists\,\sigma\in\mathbb R\setminus\{0\},\
 [h,[X,a\otimes 1]]=\sigma(a\otimes1-1\otimes a)
 \quad\text{for every Lie direction }a.
$$

A bond passing the test is invariant and $i[H_N,Y_N(a)]=\sigma(a_1-a_N)$ exactly. For a bond failing it, the root mean square is bounded below by a positive multiple of $\sqrt{N}$ for all sufficiently large $N$. These assertions require no initial classification of the site.

An irreducible spin admits a passing bond precisely when the highest weight obeys a [rule on the simple roots](Kpz/Yangian/SiteCriterion.lean). Only one Dynkin label can be positive. At a node whose coefficient in the highest root is one, this label is arbitrary. Otherwise the node must be short, the label must be one, and the node cannot be the inner short node of $F_4$. Lean obtains these data from the generators, [identifies the rule in Bourbaki numbering](Kpz/Yangian/NumberedSites.lean) using the normalized Cartan matrix and marks, and [constructs the rational square in the original metric](Kpz/Yangian/CartanSquare.lean). The test determines its bond up to the prescribed scale and a scalar shift. The [choice of auxiliary representations](Kpz/ThermalRegister/TestSite.lean) still matters for the upper transport estimate. The two highest short-root sites in $G_2$ and $F_4$ use [reducible auxiliary spins](Kpz/ThermalRegister/QuadraticSite.lean).

At any finite real inverse temperature $\beta$, the [bulk limit](Kpz/ThermalState/Window.lean) of finite open-chain Gibbs traces exists for a Hermitian nearest-neighbour bond. For a passing bond let $\omega_\beta$ be that limit at zero field, $\chi_\beta=\sum_x\omega_\beta(q_0q_x)$ and $j_0=i[h_{01},q_1]$. With $C_{\rm ad}$ the adjoint Casimir, the [static sum rule](Kpz/ThermalState/Ward.lean) and [current overlap](Kpz/ThermalState/BulkOverlap.lean) give

$$
 \sum_{r\ge1}r\,\omega_\beta(q_0q_r)
 =-\frac{\sigma}{C_{\rm ad}}\int_0^\beta \chi_b\,db,\qquad
 \lim_{L\to\infty}\omega_\beta\big(j_0Y_{[-L,L]}(q)\big)
 =\sigma\int_0^1\chi_{v\beta}\,dv .
$$

The susceptibility is strictly positive, so the sign of the overlap is fixed at all these temperatures. In the second identity the expectation is already in the infinite state when the interval grows. The fixed-time [spin correlation](Kpz/ThermalTransport/Canonical.lean) and [transfer variance](Kpz/ThermalTransport/TransferLimit.lean) also have thermodynamic limits.

For the dynamical implication, `Kpz.Yangian.Test.all_threeHalves` in [TestTransport](Kpz/ThermalRegister/TestTransport.lean) takes a Hermitian invariant bond, the displayed local equation in one nonzero spin direction and $\sigma\ne0$. Its conclusion is `ThreeHalves` for every nonzero direction and every real $\beta$. This includes convergence of the finite spin correlation and transfer variance at fixed time. In the limiting system, the spatial moment of order $0<p\le2$ has exponent $2p/3$, the zero-momentum current mass has exponent $2/3$ and the spin frequency moment of order $p>0$ has exponent $\min(3p/2,2)$. The variance transferred through a bond has exponent $2/3$. A [formulation on open intervals](Kpz/ThermalRegister/TestTransport.lean) derives invariance from the same subextensive norm test used above.

For [permutation exchange and exterior powers](Kpz/ThermalCurrent/Applications.lean) you can start with a nonzero traceless Hermitian matrix on $\mathbb C^d$. In the Lie basis normalized by $\operatorname{Tr}(t^at^b)=\delta_{ab}/2$ the endpoint coefficient is one. The convention with squared long root length two doubles both $Y$ and $\sigma$.

The [thermal scattering operators](Kpz/ThermalCurrent/LaxCut.lean) for these chains are strong limits of finite sweeps for every positive auxiliary width and real rapidity. The proof uses the fact that a long Gibbs interval contains many [runs of sites in the tracial state](Kpz/ThermalState/BlockDiscount.lean) in its exact [product decomposition](Kpz/ThermalState/BlockFinite.lean). This gives exponential convergence for a fixed gate. For the separate question of uniform bounds, [the renewal estimate](Kpz/ThermalCurrent/BlockSeries.lean) controls the sum of the norms of the response coefficients given a lower bound on the loss at a single site.

### Transport from a family of finite matrices

For [permutation exchange and all exterior powers](Kpz/ThermalCurrent/ExchangeTransport.lean), the statements `permutation_transport` and `exterior_transport` take an arbitrary finite real inverse temperature $\beta$. For the permutation chain the inputs are $d\ge2$, a nonzero traceless Hermitian matrix and $\beta$. In the exterior case one also specifies $1\le a<d$ and an enumeration of the basis of $\wedge^a\mathbb C^d$. In each case [the conclusion](Kpz/ThermalCurrent/Applications.lean) includes the thermodynamic limits of the open-chain correlation and transfer variance at each fixed time. In those limits the spatial moment of order $0<\ell\le 2$ has exponent $2\ell/3$, the transfer variance and the low-frequency current mass have exponent $2/3$, and the spin frequency moment of order $p>0$ has momentum exponent $\min(3p/2,2)$.

Both proofs apply [Theorem C.9](Kpz/ThermalCurrent/LaxWindows.lean). A family of auxiliary spins with two scattering eigenvalues must obey the square, interchange, absorption, reality and growth conditions of the paper. The [additional sector condition](Kpz/ThermalRegister/LaxBuffer.lean) controls the propagation through a correlated interval by a weighted adjoint identity. For these families, the local Yangian test gives the bond relation and a [single-spin calculation](Kpz/ThermalCurrent/SparseGap.lean) replaces a coherent-state assumption. The result allows either sign of the coupling and the test and measurement directions can be different.

To see why the result extends to other spins, separate the current response from the upper estimate. The [response at a cut](Kpz/ThermalRegister/TestSite.lean) uses the overlap fixed by susceptibility. For the upper estimate, [classification of the physical site](Kpz/Yangian/NumberedSites.lean) gives two possible constructions. In both, the [Sutherland identity](Kpz/Yangian/DirectSutherland.lean) follows for a differentiable auxiliary intertwiner. The [unique spin copy](Kpz/ThermalVertex/AutomaticSpin.lean) follows on the physical site from the local test in one nonzero direction.

[Theorem C.15](Kpz/ThermalCurrent/GradedTransport.lean) supplies both current estimates for irreducible registers with a bounded number of physical scattering grades. Its [hypotheses](Kpz/ThermalCurrent/VertexGradeFamily.lean) include polynomial dimension growth, quadratic spin variance, the separation of the grades, compatible conjugations and exchanges, and the sector graph of the dual product. The bound on the mean time to reach the scalar sector is only needed in the trace state at zero rapidity. Lean derives this [absorption estimate](Kpz/ThermalRegister/PowerAbsorption.lean) from root and Casimir data when the physical grades are distinct. The [construction of the family](Kpz/ThermalCurrent/VertexRootRestriction.lean) also uses the restrictions of the representations to a Levi subalgebra. For the cominuscule rays the [power construction](Kpz/ThermalCurrent/PowerTransport.lean) provides the data. The [classical calculation](Kpz/ThermalCurrent/ClassicalTransport.lean) also treats spinors of type $B$ and the fundamental weights of type $C$. The [infinite-temperature permutation theorem](#three-halves-transport-in-the-permutation-chain) below gives sharper results in that case.

The other construction treats the highest short-root sites of $G_2$ and $F_4$. The auxiliary spin now has several irreducible summands. Their dimensions are [log-concave and nondecreasing](Kpz/ThermalCurrent/VertexQuadraticConcave.lean). A bound on [all insertions at once](Kpz/ThermalRegister/TraceRepeat.lean) gives the thermal estimate on [a finite Fourier sum](Kpz/ThermalCurrent/VertexLaurentPhysical.lean). Locality in real time and [static clustering](Kpz/ThermalTransport/PacketTransfer.lean) convert this into a [bound at every momentum](Kpz/ThermalTransport/TimeLimit.lean). Comparing [spin correlations](Kpz/ThermalRegister/ChargeSpectra.lean) then identifies the normalized spin and current spectra, including the current at zero momentum.

### Finite combinations of conserved charges

Given a regular rational scattering matrix on the tensor square, Lean constructs a [periodic transfer matrix](Kpz/YangianEnergy/Transfer.lean). Its [logarithmic derivatives](Kpz/YangianEnergy/Hierarchy.lean) give commuting charges with a density on $n+2$ successive sites at order $n$, starting at $n=0$ for the Hamiltonian. On a ring of length $L\ge4$ the [boost recurrence](Kpz/YangianEnergy/HierarchyBoost.lean) holds for $n+3\le L$. For a finite real combination of these flows, [grouping the sites](Kpz/ThermalCells/Grouped.lean) gives fixed nearest-neighbour interactions on a common enlarged site for the original flow, its successor and the total spin.

With $c$ the coefficients of a nonzero finite flow, let $M(\lambda)$ denote the sum of the static spin correlations across a cut in the state with parameters $\lambda$. Lean constructs the [sum and its first moment](Kpz/YangianBoundary/MicroscopicMoment.lean) and the [boundary pressure](Kpz/YangianBoundary/PressureLimit.lean). For a regular rational square it proves [strict convexity and the two differential identities](Kpz/YangianBoundary/Static.lean). The [microscopic overlap](Kpz/YangianBoundary/MicroscopicOverlap.lean) is $-C_{\rm ad} M(\beta c)/\beta$ for $\beta\ne0$ and $2\chi_0 c_1$ at the trace, where $c_1$ denotes the coefficient of the first charge. It is strictly decreasing and any zero is simple. The [velocity threshold](Kpz/YangianBoundary/VelocityReversal.lean) detects a nonzero exception for either sign of exchange. In the Gibbs state of this flow its successor has a drift with the sign of $\beta$. Under the original flow the [second moment is at least linear](Kpz/YangianBoundary/UniformSpreading.lean) locally uniformly in the parameters at fixed range, even at a cancellation.

The [finite-range theorem](Kpz/ThermalFlow/MagnonTransport.lean) starts with a Hermitian invariant density and one passing spin direction, excluding interactions that are scalar up to end terms. The conclusions for the [physical site](Kpz/ThermalFlow/SiteTransport.lean) hold independently of the cell size used to construct them. The exceptional set is [common to all directions](Kpz/ThermalFlow/Temperature.lean) and has at most one element. At all other temperatures both [graded](Kpz/ThermalFlow/GradedHierarchy.lean) and [quadratic](Kpz/ThermalFlow/QuadraticHierarchy.lean) scattering give the same three exponents as in Theorem 1.1. At a zero the upper bounds on current mass and spatial moments still hold, and the second moment grows at least linearly. At infinite temperature the test is the [curvature at zero momentum](Kpz/ThermalFlow/MagnonTaylor.lean) of a [one-magnon band](Kpz/ThermalFlow/MagnonPhysical.lean) of the original density. Lean numbers the coefficients starting at zero, so `c 0` is $c_1$ in the paper.

For the free restriction of a finite-range Hermitian interaction, after scalar energies have been removed, [one nonzero direction passes the bulk test](Kpz/YangianRange/InteractionClassification.lean) if and only if the commutator is a sum of fixed end terms. Equivalently the interaction is the sum of a uniform Lie field commuting with that direction and a possible finite real linear combination of hierarchy charges. The field is unique. For any chosen rational square the coefficients are unique and their ranges do not exceed the original range. The equality holds on every freely restricted interval. If one direction passes, the [exact squared norm](Kpz/YangianRange/OrderedQuadratic.lean) in every other direction is eventually a constant plus a multiple of $L(L-1)$, with the coefficient determined by the field.

To prove necessity Lean [removes the uniform field](Kpz/YangianRange/FieldRemoval.lean) and passes to the full on-site symmetry algebra. There the [Cartan criterion](Kpz/YangianRange/MaximalClassification.lean) constructs a rational square. A [trace with an inverse row](Kpz/YangianRange/CrossingScalar.lean) gives an insertion which [telescopes to the ends](Kpz/YangianRange/RowTelescope.lean). The [identity continues to the regular point](Kpz/YangianRange/RowContinuation.lean), where differentiation gives [conservation of the regular Hamiltonian](Kpz/YangianRange/RowInterior.lean). The [longest-range term](Kpz/YangianRange/PeelBond.lean) then gives a three-site equation which [recovers the test on the original algebra](Kpz/YangianRange/TestDescent.lean). In the presence of a nonzero invariant part, [the two algebras coincide](Kpz/YangianRange/SameSymmetry.lean).

### Locating a zero from a single variance

For a nonzero combination $c$ in any rational hierarchy, let $V_{c,q}(\beta)$ be the Kubo variance of the spin transported to one end of an open row, with each derivative taken with the same coefficients $c$. Write $\chi_0$ for the trace variance of the spin $q$ and $C_{\rm ad}$ for the adjoint Casimir. Lean [identifies the current overlap](Kpz/ThermalPressure/CutVariance.lean) at every real inverse temperature as

$$
L_c(\beta) = 2\chi_0 c_1 - \frac{4\beta}{C_{\rm ad}} V_{c,q}(\beta).
$$

The [product of inverse temperature and variance](Kpz/ThermalPressure/VarianceTest.lean) is strictly increasing. Measuring the variance in one direction therefore tests for a common zero in every direction. When $c_1=0$ and an interaction of unit exchange coefficient is added with small strength $h>0$, the [unique positive zero](Kpz/ThermalPressure/RationalCrossing.lean) satisfies $\beta_*(h)/h\to C_{\rm ad}\chi_0/(2 V_{c,q}(0))$. The higher charges of the perturbation do not affect that limit.

### Temperature dependence of the profile

The exponent alone does not determine the width of the spin pulse. For rectangular spins the paper also relates that width to static susceptibility and the response of the free energy at a cut. In Lean, [a pair of rows at conjugate rapidities](Kpz/ThermalDefect/Conjugate.lean) is similar to a unitary row in the interior of the strip. This calculation uses the spectral channels, their gaps and the exchange identity, so it does not require the rectangular splitting at the boundary.

To construct the gates, Lean first [realizes the spin](Kpz/ThermalDefect/RectangularPlacement.lean) in a tensor product of defining spins. Among row-symmetric tensors, [one sum of swaps](Kpz/ThermalState/FusionRowCriterion.lean) selects the required copy. Its [highest vector](Kpz/ThermalState/FusionPathExistence.lean) is obtained by alternating the columns and symmetrizing the rows.

For two such spins, projecting a highest vector onto the highest line of either factor gives [coordinates for the highest weight](Kpz/ThermalState/FusionLeviCoordinates.lean). Lean shows that [a spin difference can change at most one coordinate by one](Kpz/ThermalDefect/RectangularCoordinates.lean), computes the [swap sign](Kpz/ThermalDefect/RectangularSwap.lean) for equal factors and [constructs every auxiliary row](Kpz/ThermalDefect/RectangularFamily.lean). This supplies the spectral information for [identifying the restricted gate](Kpz/ThermalDefect/SiteRepresentation.lean) and [computing the source and the end variance from a single probe](Kpz/ThermalDefect/RectangularReadout.lean).

As a consequence, [strict curvature and its value at the trace](Kpz/ThermalDefect/RectangularCurvature.lean) and [the test for an exceptional inverse temperature](Kpz/ThermalDefect/RectangularTransition.lean) need only the physical rectangular representation and the defining spin basis. In a common equilibrium state, [two derivatives of the same function](Kpz/ThermalDefect/RectangularGradient.lean) give the static susceptibility and the current response, even when a different flow generates the current. The [transport bounds](Kpz/ThermalPressure/TimeTransport.lean) apply whenever the time coefficient is nonzero.

To determine the profile, the proof in the paper reconstructs space and time from the phases of the rows. Lean [constructs a joint spectral space](Kpz/ThermalPressure/JointSpace.lean) for commuting rows and [identifies the conjugate product](Kpz/ThermalPressure/JointPaired.lean) given the cut and pair kernels. It also [bounds the reconstruction error](Kpz/ThermalPressure/RowResolution.lean) under explicit assumptions on the phases. Connecting these results to the thermal chain, taking the profile limit and proving the diffusive bounds at a zero remain to be formalized.

## Comparing the finite-matrix statements

For the specific models below, the [open-chain definitions](Kpz/Headline/Defs.lean) use finite matrices and ordinary traces. For the three-halves exponent of the permutation chain and the two diffusion theorems, `./verify.sh` also compares the Lean statements with independent copies in [ComparatorChallenges](ComparatorChallenges/).

## The scaling function and moment coefficients

For $d\ge2$, form an open chain on the sites $-L,\ldots,L$ with Hamiltonian $H_L$ equal to the sum of the swaps of adjacent sites. For a nonzero traceless Hermitian one-site charge $q$, set $\chi=\operatorname{Tr}(q^2)/d$ and form

$$
 c_t^{L,q}(x)=\frac{\operatorname{Tr}(q_x e^{itH_L}q_0e^{-itH_L})}{d^{2L+1}\chi},
$$

taking the value zero outside the chain. The [statement](Kpz/Headline/Scaling.lean) `Kpz.Headline.CommonScaling` and [proof](Kpz/Headline/Profile.lean) `Kpz.Headline.swap_chain_profile` give a function $c_t(x)$ common to all these charges as $L\to\infty$. There is an even continuous function $G$ with $G(0)>0$ such that $F(p)=1-p^2G(p)$ satisfies $|F|\le1$ and, for some $a,C>0$ and all sufficiently large real $N$,

$$
 \left|\sum_{x\in\mathbb Z}\cos(px/N^2)c_{N^3}(x)-F(p)\right|\le C p^2 N^{-a}\qquad(p\in\mathbb R).
$$

For each $0<\ell\le2$ the quotient $t^{-2\ell/3}\sum_x|x|^\ell c_t(x)$ tends to a positive constant $A_\ell$ with a power error. At order two, $A_2=2G(0)$. For smaller orders the coefficient is

$$
 A_\ell=\frac{\int_0^\infty(1-F(p))p^{-1-\ell}\,dp}
 {\int_0^\infty(1-\cos p)p^{-1-\ell}\,dp}.
$$

The [physical profile theorem](Kpz/Profile/SharpPhysical.lean) also gives a construction by finite scattering of random subspaces and a uniform power error for the normalized wave in the Brillouin zone. The theorem `Kpz.Profile.exchange_transfer` connects the same $A_1$ with the actual two-measurement variance, asymptotic to $\chi A_1 t^{2/3}$. The corresponding current theorem `Kpz.Profile.exchange_current` gives a uniform upper bound $Cv^{2/3}$ for the mass of $[-v,v]$ and a lower bound $cv^{2/3}$ when $0<v\le1$ and $|1-e^{ik}|\le\delta v^{2/3}$.

### The first two coefficients at fixed colour number

Write $F(k)=1-k^2G(k)$ and suppose $G$ is continuous at zero. To approximate $G/(2\pi)$, take even $C^4$ functions $A_n$ at radii $2^{-n}$. For $D_n=A_{n+1}-A_n$ put $r=2^{-n-1}$. The [window estimate](Kpz/Profile/WaveQuarticWindows.lean) requires constants $z_n$ such that
$$
 |D_n(k)-z_n|\le C(1+|k|/r)^2r^{2+\gamma}\quad (|k|\le r^\alpha),
 \qquad |D_n^{(4)}(k)|\le C(1+|k|/r)^2r^{\gamma-2}\quad (|k|\le r).
$$
In addition, at radius $s=2^{-n}$, suppose
$$
 |A_n(k)-G(k)/(2\pi)|\le K s\log^m(2/(|k|s^2))\qquad(s/2\le |k|\le1).
$$
All these bounds need hold only for sufficiently large $n$. For $\alpha>0$, $0<c\le2$, $c<\gamma$ and $\alpha(2+c)<1$, `Quartic.response_expansion` [proves absolute convergence](Kpz/Profile/WaveQuarticResponse.lean) of both series below and the expansion
$$
 \begin{aligned}
 A&=G(0)=2\pi\left(A_0(0)+\sum_{n\ge0}D_n(0)\right),\\
 B&=-\pi\left(A_0''(0)+\sum_{n\ge0}D_n''(0)\right),\\
 F(k)&=1-Ak^2+Bk^4+O(|k|^{4+c}).
 \end{aligned}
$$
If $F$ is the cosine transform of a spatial probability law, [the moment theorem](Kpz/Profile/WaveQuarticMoments.lean) gives finite moments of orders two and four with values $2A$ and $24B$. Thus its kurtosis would be $6B/A^2$ when $A>0$. The formalization leaves the derivation of the estimates on $A_n$ from the chain to the manuscript. The coefficient comparison with stationary KPZ at small $d$ remains open.

### The frequency second moment with a smooth cutoff

Suppose a law for $\Omega$ satisfies $\mathbb E e^{it\Omega}=F(|t|^{2/3})$ and $F(p)=1-G(0)p^2+O(|p|^{3+\varepsilon})$ with $\varepsilon>0$. Set
$$
 D_*=\frac{G(0)}{2\int_0^\infty(1-\cos u)u^{-7/3}\,du}.
$$
For every even real Schwartz function $\chi_0$ the [cutoff estimate](Kpz/Profile/WaveFrequencyFinitePart.lean) gives
$$
 \mathbb E[\Omega^2\chi_0(\Omega/T)]-
 D_*T^{2/3}\int_{\mathbb R}|u|^{-1/3}\chi_0(u)\,du=O(T^{-2\varepsilon/3}).
$$
With only an $o(|p|^3)$ remainder the difference still tends to zero. Lean proves these implications and the [corresponding estimates for general smooth tests](Kpz/Profile/WaveFrequencyFinitePartTests.lean). A [finite fourth moment](Kpz/Profile/WaveFrequencyFinitePartFourth.lean) of a candidate spatial law gives $\varepsilon=1$, so the cancellation alone cannot distinguish the spin response from such a candidate.

Under the quartic expansion above the difference on the left has a [second term](Kpz/Profile/WaveQuartic.lean) given by
$$
  \frac{\sqrt3\,\Gamma(11/3)}{2\pi}\,B\,T^{-2/3}
    \int_{\mathbb R}\frac{\chi_0(u)-\chi_0(0)}{|u|^{5/3}}\,du
    +O(T^{-(2+2c)/3}).
$$
For a [general even Schwartz test](Kpz/Profile/WaveQuarticPairing.lean) $H$ that vanishes at zero, the corresponding integral uses $H(u)-H''(0)u^2/2$ with weight $|u|^{-11/3}$.

## Testing the full field

The joint law at two times can distinguish processes with the same two-point function. For the permutation chain with the product trace, fix $d\ge2$ and a traceless Hermitian charge of variance one. Let $Z_i$ be the sum of the charge on block $i$ of $N^2$ consecutive sites, divided by $N$. Measure $Z_j$ at time zero and $Z_i$ at time $tN^3$. Lean constructs the [joint probability law](Kpz/ModeExclusion/BulkOutcomes.lean) by taking the volume to infinity with $N,t,i,j$ fixed.

Write $K^{(N)}_{tij}$ for the fourth cumulant of the difference of the two readings. The [exchange bound](Kpz/ModeExclusion/ExchangeExclusion.lean) of Corollary 85.22(i) holds for each $1\le a<d$,

$$
 \liminf_{T\to\infty}\liminf_{M\to\infty}\liminf_{N\to\infty}
 \frac1{MT^2}\sum_{\substack{0\le u,v<T\\u\ne v}}
 \sum_{0\le i,j<M}K^{(N)}_{|u-v|,i,j}
 \ \ge\ \frac{96a(d-a)}{e^2(d^2-1)^2}.
$$

For each fixed lag and pair of blocks, the [difference of the readings](Kpz/Fluctuation/BlockLaw.lean) converges in law to the difference of the corresponding increments of the limiting exchange field. A [sixth-moment estimate](Kpz/ModeExclusion/CountingOrdered.lean) controls the tails, so the fourth cumulants converge as well. This gives the [lower bound of Proposition 85.20](Kpz/Fluctuation/FieldExclusion.lean) for the field itself. The proof uses [persistence of the centred square](Kpz/ModeExclusion/PulsePlateau.lean) at fixed time window $T$ and [decay of the Fourier response](Kpz/ModeExclusion/ExchangeDecay.lean) at nonzero frequency.

For the comparison in part (ii), each [stationary KPZ slope](Kpz/ModeExclusion/KPZSlope.lean) can have its own space and time scales, orientation and drift. The external inputs on the height process are [Brownian increments and scaling](Kpz/ModeExclusion/HeightScale.lean), [local absolute continuity](Kpz/ModeExclusion/HeightCompact.lean) and the [independent Airy sheet transition](Kpz/ModeExclusion/AiryTransition.lean), including the quadrangle inequality and a tenth-moment bound for the supremum on a unit interval. Lean proves that [replacing the initial noise on an interval](Kpz/ModeExclusion/BrownianSplice.lean) preserves the joint law with the sheet. Together with a [second moment for the height](Kpz/ModeExclusion/HeightMoment.lean), this gives the [comparison estimates](Kpz/ModeExclusion/AiryUnit.lean).

For any square-summable combination of countably many independent such modes, even with an independent Gaussian term, the corresponding average has nonpositive upper limit. Consequently the [limiting laws cannot agree](Kpz/Fluctuation/KPZComparison.lean) at all positive integer lags and all integer displacements. The lag and pair of blocks witnessing the failure of weak convergence can depend on the proposed law.

## Distinguishing the stationary KPZ curve

Fix $d\ge10^{250}$. Use the finite trace above at time $N^3$ and measure the first absolute spatial moment about a point $x$ in scaled coordinates,

$$
 H_{N,L}^q(x)=\sum_{j=-L}^L |x-j/N^2|\,c_{N^3}^{L,q}(j).
$$

There is a common limiting function $V_d(x)$ for every nonzero traceless Hermitian charge $q$ and every choice of radii $L=L(N)$ with $L\ge128N^3$ eventually. The limit is the same if one first takes the thermodynamic limit at each time. The [stationary reference height](Kpz/Profile/WavePainleveStationary.lean) $B$ is the unique value of the normalized Painlevé II integral at weight one. In the manuscript's convention it is half the stationary height variance. A fit of width $b>0$ predicts the height $bB(x/b)$.

Set $p=0.805276134781629$. The [finite-chain theorem](Kpz/Headline/TraceStationary.lean) proves that for all sufficiently large real $N$, **every** integer $L\ge128N^3$ and **every** $b>0$,

$$
 |H_{N,L}^q(0)-bB(0)|+|H_{N,L}^q(bp)-bB(p)|>0.0001465.
$$

The statement allows a fresh fit at each time and size. The same bound holds at late times on the infinite chain, and for $V_d$ itself the lower bound is $0.0001467$. In particular, convergence at all points to any fixed dilation of $B$ is impossible. The [direct check](CheckStationary.lean) restates this conclusion using finite sums. The only hypotheses on the spin chain are the bound on $d$, the three conditions on $q$ and the indicated size condition.

The comparison needs no regularity or positivity hypothesis on a stationary density. The [boundary value problem](Kpz/Profile/WavePainleveStationary.lean) defines $B$, and [bounds at rational points](Kpz/Profile/WavePainleveSamples.lean) together with [secant inequalities](Kpz/Profile/WaveStationarySeparation.lean) give a discrepancy for every width. Identification of this analytic formula with stationary stochastic growth uses the results cited in the manuscript. For $d=2,3,4$ the comparison remains open.

### Mixtures of widths

For a comparison at two positions fixed before any fit, set $w=1.742679313848006$. Let $Y$ have any probability law such that $\mathbb E|Y|=B(0)$ and $\mathbb E|p-Y|=B(p)$. Let $b$ be an independent nonnegative random width with finite mean. The height of the mixture is $J(x)=\mathbb E|x-bY|$.

For every fixed $d\ge10^{250}$, [the comparison with mixtures](Kpz/Headline/StationaryMixtures.lean) proves

$$
 |V_d(0)-J(0)|+J(w)-V_d(w)>0.000151 .
$$

For all sufficiently large $N$ the same quantity with $H_{N,L}^q$ in place of $V_d$ is greater than $0.00015$, uniformly for $L\ge128N^3$ and all such laws. The reference values are defined by the stationary height integral. Applying this result to a specific displacement law requires identifying its two mean distances with those values.

### Adjacent intervals

Polarize a block of length $l>0$ and measure the response in an equally long block immediately to its right. A displacement $z$ contributes the fraction $T_l(z)=(1-|z-l|/l)_+$ of the polarized block that reaches its neighbour. For a height $H$ the normalized response is

$$
 R_H(l)=\frac{H(2l)-2H(l)+H(0)}{2l}.
$$

At finite time the [identity for an open chain](Kpz/Profile/WaveAdjacentSpinFinite.lean) gives $R_{H_{N,L}^q}(l)=\sum_{j=-L}^L T_l(j/N^2)\,\operatorname{Re}c_{N^3}^{L,q}(j)$. It uses only linearity, so it applies even to signed correlations.

For the limiting colour height $V_\infty$, [the reference calculation](Kpz/Profile/WaveAdjacentSpinReference.lean) proves

$$
 0.2472063<R_{V_\infty}(7/4)<0.2472064 .
$$

This follows from the rectangle limit and the differential equations at the three specified arguments. For $d\ge10^{200}$ the manuscript compares $V_d$ to $V_\infty$ at offsets $0,7/4,7/2$. Starting with the [paired estimates](Kpz/Profile/WaveAdjacentSpinError.lean) at those offsets, Lean [proves](Kpz/Profile/WaveAdjacentSpin.lean) $R_{V_d}(7/4)>0.24590$. Deriving these estimates from the chain at this threshold remains outside the formal proof.

For the stationary comparison, suppose a displacement $Y$ has an even probability law with $\mathbb E|x-Y|=B(x)$ on $[0,2.5]$. Assume also that $B$ agrees within $10^{-9}$ with the specified polynomial at the [finite set of sample points](Kpz/Profile/WaveAdjacentTable.lean). If $b$ is an independent nonnegative width, [the adjacent-interval theorem](Kpz/Profile/WaveAdjacentStationary.lean) gives, for every $l>0$,

$$
 \mathbb E\!\left[\left(1-\frac{|bY-l|}{l}\right)_+\right]\le 0.245727 .
$$

Lean verifies the [convex interpolation](Kpz/Profile/WaveAdjacentBounds.lean) and the [passage to random widths](Kpz/Profile/WaveAdjacentLaw.lean) without any moment condition on $b$. The calibration of the stationary samples remains a hypothesis. Given these bounds and convergence of the shifted moments to $V_d$ along every admissible choice of radii, [the finite-chain comparison](Kpz/Profile/WaveAdjacentSpinFinite.lean) gives

$$
 R_{H_{N,L}^q}(7/4)-\mathbb E\,T_{7/4}(bY)>0.000173
$$

for all sufficiently large $N$, uniformly in $L\ge128N^3$ and in the laws of $Y$ and $b$ satisfying the hypotheses. The results above for $d\ge10^{250}$ start directly from the permutation chain and use neither of the additional numerical estimates for this test.

### A frequency band

For the Fourier test at $d\ge10^{250}$, let $w$ be any continuous even nonnegative probability density satisfying

$$
 \int_{\mathbb R}|x-y|\,w(y)\,dy=B(x)\qquad (0\le x\le2.31).
$$

Then [`exchange_timed_separation`](Kpz/Headline/TraceSeparation.lean) gives, for the limiting spin transform $F$ and each $b>0$,

$$
 \exists k\in[10^{-12},10^5],\qquad |F(k)-\widehat w(bk)|>10^{-7}.
$$

This remains true for the thermodynamic spin transform at all sufficiently late times and for the finite cosine sum at all the radii above. The frequency can depend on the width. The [definitions](Kpz/Headline/Distinct.lean) also rule out almost-everywhere convergence to a fixed dilation. The proof constructs the [time estimates](Kpz/Headline/TraceFirstStep.lean) and the [square kernels](Kpz/Headline/TraceRectangle.lean) for the physical cuts.

### Random projections

To estimate the error of a rectangle measurement, the manuscript controls the sum of projections onto random subspaces revealed in succession. Let $P_1,\ldots,P_m$ be orthogonal projections on $\mathbb C^n$ with $P_i$ measurable at step $i$ of a filtration. Suppose that, given the information at step $i$, the conditional expectation of $\sum_{j>i}P_j$ commutes with $P_i$ and is bounded above by $K I$ almost surely, with $K\ge0$. For every positive integer $q$ the [moment theorem](Kpz/Profile/WaveProjectionSum.lean) gives

$$
 \left(\mathbb E\left\|\sum_{i=1}^m P_i\right\|_{\rm op}^q\right)^{1/q}
 \le (K+2)\bigl(\log(n(K+2))+q\bigr).
$$

The proof uses [Lieb's trace concavity](Kpz/Profile/WaveProjectionSumLieb.lean) and a [conditional Jensen inequality](Kpz/Profile/WaveProjectionSumJensen.lean). Applying it to a particular family of random subspaces requires verifying the conditional bounds and commutation for that family.

## Evolution of the many-colour reference law

At $t>0$ and $x\in\mathbb R$ put $a=t^{1/3}$, $y=x/(2a^2)$ and $Q=t^{-2/3}q(r/a+y^2)^2$, where $q$ solves Painlevé II. [The existence theorem](Kpz/Profile/WavePainleveEvolution.lean) constructs a distribution function $U$ from the Schur solution for all such $t,x$. Its density $\rho=U_r$ has mean zero and its variance divided by $2a^2$ is the colour reference integral at $|y|$. The distribution function solves
$$
U_t+\tfrac13 U_{rrr}=2(QU)_r .
$$
For a primitive $g$ of $U$ and the weight $F$ in that theorem, the functions $\partial_r^2\log(F(A+Bg))$ solve [KP-II](Kpz/Profile/WavePainleveEvolutionKP.lean) when $A,B$ are nonnegative and at least one is positive. Differentiation in $B$ at $(A,B)=(1,0)$ gives $\rho$ and its linearized equation. The spin integral $\int Q\rho\,dr$ is also [minus half the integrated first variation](Kpz/Profile/WavePainleveEvolutionVariation.lean) of the squared solution, with the square at $B=0$ subtracted before integration. The Gaussian initial trace, uniqueness for these evolution equations and the full identification of this integral with the many-colour limit of spin correlations are outside this formalization.

## Three-halves transport in the permutation chain

The [exponent statement](Kpz/Headline/Defs.lean) `Kpz.Headline.ThreeHalvesTransport` has a [separate proof](Kpz/Headline/Main.lean) as `Kpz.Headline.swap_chain_three_halves`.

For the same normalized traces, the logarithm of each spatial moment divided by $\log t$ tends to $2\ell/3$ for $0<\ell\le2$. In particular the second moment divided by time tends to infinity, so the diffusion constant is infinite.

## Diffusive transfer in the singlet-projector chain

`Kpz.Singlet.SingletBondDiffusive` ([statement](Kpz/Singlet/Defs.lean), [proof](Kpz/Singlet/Main.lean): `Kpz.Singlet.singletBondDiffusive`; manuscript `thm:singlet-bond`).

Let $d\ge3$, let $J$ be a unitary $d\times d$ matrix, and let the bond term be $|s\rangle\langle s|$ with $s=\sum_{a,b}(J^*)_{ab}|ab\rangle$, which is $d$ times the projector onto $s$. Let $X$ be Hermitian with $X^{\mathsf T}J=-JX$ (every Noether charge of the spin-$S$, orthogonal and symplectic cases has this property) and $\chi=\operatorname{tr}(X^2)/d$. On the open chain of $2n$ sites let $V_n(t)$ be the normalized trace of $(Q_{\rm L}-e^{itH}Q_{\rm L}e^{-itH})^2$, with $Q_{\rm L}$ the charge of the left half. There are constants $c,C,A,t_0>0$ depending only on $d$ such that for $n\ge A(1+|t|)$
$$V_n(t)\le C\chi\sqrt{1+|t|},\qquad V_n(t)\ge c\chi\sqrt{|t|}\quad(|t|\ge t_0),$$
and $V_n(t)$ converges as $n\to\infty$ to a limit that obeys the same two bounds.

## Diffusion constant of coherent exchange with random swaps

`Kpz.Noise.NoiseDiffusion` ([statement](Kpz/Noise/Defs.lean), [proof](Kpz/Noise/Main.lean): `Kpz.Noise.noiseDiffusion`; manuscript `thm:noise-diffusion`).

On a ring of $L$ sites let $\mathcal LX=iJ\sum_j[P_{j,j+1},X]+r\sum_j(P_{j,j+1}XP_{j,j+1}-X)$ with $r>0$, where $P_{j,j+1}$ swaps the sites $j$ and $j+1$, and put $\mathcal D=r+J^2/r$, $a=J/r$ and $\kappa=|1-e^{ik}|$. Operators carry the normalized-trace inner product $\langle X,Y\rangle=\operatorname{tr}(X^*Y)/d^L$, and the charge wave of $q$ is $e_k=(L\chi)^{-1/2}\sum_xe^{ikx}q_x$ with $\chi=\operatorname{tr}(q^2)/d$. There is an absolute constant $C$ such that for every nonzero traceless Hermitian charge $q$, every wave number $k=2\pi n/L$, $L\nmid n$ and $2\lfloor1/\kappa\rfloor+2<L$, and every $s>0$, the operator $s\mathcal D\kappa^2-\mathcal L$ is invertible and
$$\mathcal D\kappa^2\langle e_k,(s\mathcal D\kappa^2-\mathcal L)^{-1}e_k\rangle=\frac1{1+s-\Delta},\qquad0\le\Delta\le\min\Big(\frac{a^2}{1+a^2},\,C(1+s)a^2\kappa\Big).$$
As a consequence, stated separately as `NoiseDiffusionLimit`, the left side tends to $1/(1+s)$ as $\kappa\to0$, uniformly in $L$: the charge diffuses with constant $r+J^2/r$.
