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

### A frequency band

For a second formulation let $w$ be any continuous even nonnegative probability density satisfying

$$
 \int_{\mathbb R}|x-y|\,w(y)\,dy=B(x)\qquad (0\le x\le2.31).
$$

Then [`exchange_timed_separation`](Kpz/Headline/TraceSeparation.lean) gives, for the limiting spin transform $F$ and each $b>0$,

$$
 \exists k\in[10^{-12},10^5],\qquad |F(k)-\widehat w(bk)|>10^{-7}.
$$

This remains true for the thermodynamic spin transform at all sufficiently late times and for the finite cosine sum at all the radii above. The frequency can depend on the width. The [definitions](Kpz/Headline/Distinct.lean) also rule out almost-everywhere convergence to a fixed dilation. The proof constructs the [time estimates](Kpz/Headline/TraceFirstStep.lean) and the [square kernels](Kpz/Headline/TraceRectangle.lean) for the physical cuts.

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
