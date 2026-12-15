# Transport theorems in terms of finite matrices

The statements below use ordinary finite-chain correlations and limits. The open-chain definitions are in [Headline/Defs.lean](Kpz/Headline/Defs.lean). For the exponent theorem and the two diffusion theorems, `./verify.sh` also compares their statements with independent copies in [ComparatorChallenges](ComparatorChallenges/). For the precise scope of each numbered result see [formalization.yaml](formalization.yaml).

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
