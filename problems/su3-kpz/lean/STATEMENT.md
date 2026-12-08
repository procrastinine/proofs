# The three main statements

This file states the three main theorems of the project in words. Each of them is also written as a Lean proposition that uses only finite matrices, their exponentials and traces, in a file that imports nothing but Mathlib, so that it can be read without the rest of the library. Their proof files first show that these definitions agree with the ones the library uses, and then prove the propositions. In addition, `./verify.sh` compares the three statements, as copied into `ComparatorChallenges/`, with the theorems that the library proves. For every other statement of the manuscript, the status is recorded in [`formalization.yaml`](formalization.yaml).

## Three-halves transport in the permutation chain

`Kpz.Headline.ThreeHalvesTransport` ([statement](Kpz/Headline/Defs.lean), [proof](Kpz/Headline/Main.lean): `Kpz.Headline.swap_chain_three_halves`; manuscript `thm:bond`, `thm:spatial`, `kz:thm:two-sided`).

Let $d\ge2$ and let $q$ be a nonzero traceless Hermitian $d\times d$ matrix. On the open chain of $2N+1$ sites with Hamiltonian the sum of the adjacent permutation matrices, consider the normalized trace correlation of the copies of $q$ at sites $x$ and $0$, the second evolved for time $t$. As $N\to\infty$ it converges, for every real $t$ and every integer $x$, to a real number $c_t(x)$. For every $0<p\le2$ the moment $\sum_x|x|^pc_t(x)$ has logarithmic growth exponent $2p/3$: its logarithm divided by $\log t$ tends to $2p/3$ as $t\to\infty$. For $p=2$, the moment divided by $t$ tends to infinity, so the diffusion constant is infinite.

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
