# Further Lean statements

[Main statement guide](STATEMENT.md) · [Formalization index](formalization.yaml)

This guide explains the hypotheses behind additional Lean results on memory and spectra. The statement numbers refer to *Spectral questions and special cases*, a companion manuscript with its own numbering. The links below lead to the Lean sources, and the [index](formalization.yaml) specifies which parts of each statement are proved.

## Memory in a finite quantum system

For a Hermitian matrix \(H\) of size \(N\), write \(\tau(X)=\operatorname{Tr}(X)/N\), \(X(t)=e^{itH}Xe^{-itH}\) and \(\|X\|_2^2=\tau(X^*X)\). The definitions `corr` and `hsSq` in [Trace.lean](Mbl/Memory/Trace.lean) use the real parts of the traces. If \(Z=Z^*\) and \(Z^2=1\), then for all real \(t\) and any \(Q\) commuting with \(H\),

\[
 1-\tau(Z(t)Z)=\tfrac12\|Z(t)-Z\|_2^2\le2\|Z-Q\|_2^2 .
\]

[Plateau.lean](Mbl/Memory/Plateau.lean) also gives the limit of the mean over \([0,T]\) as \(T\to\infty\). In any eigenbasis of \(H\) it is \(N^{-1}\sum_{E_i=E_j}|Z_{ij}|^2\). Matrix elements inside a degenerate eigenspace all contribute. Retaining precisely these blocks gives a closest commuting matrix in the normalized Hilbert–Schmidt norm. The statements allow degeneracies.

For an Ising system \(H=D+\sum_i V_i X_i\) with a real diagonal \(D\), [IsingMemory.lean](Mbl/Memory/IsingMemory.lean) constructs the corrections to \(Z_j\) by solving a commutator equation at each order. Suppose that at successive orders the active support can spread from \(B_r\) to \(B_{r+1}\) and changes confined to \(B_r\) have classical energy difference at least \(\delta>0\) for \(r<k\). Here \(B_0\) contains \(j\). With \(\sum_{i\in B_k}|V_i|\le M\) and \(2M\le a\delta\), \(0\le a<1\), the motion in operator norm is at most

\[
 \frac{2a}{1-a}+2M |t|a^k .
\]

The autocorrelation deficit is at most half the square of this bound. [ClassicalGaps.lean](Mbl/Memory/ClassicalGaps.lean) considers \(D(s)=W(s)+\sum_i h_i s_i\) for signs \(s_i\). If changes on \(S\) depend only on the spins in \(T\supseteq S\) and a field in \(S\) has conditional interval mass at most \(q(r)\) for intervals of length \(r\), uniformly for each field, the failure probability of this local gap test is at most \(2^{|T|+|S|}q(\delta)\).

For any chain length and fixed site \(j\), [Timescale.lean](Mbl/Memory/Timescale.lean) gives explicit constants. Consider nearest-neighbor Ising bonds of arbitrary size and independent longitudinal fields of densities at most \(\rho\). For \(m\ge1\), except on a set of probability at most \(\rho 2^{-m}\), all transverse fields with \(|V_i|\le2^{-9m}\) for \(|i-j|\le m\) give

\[
 \|Z_j(t)-Z_j\|\le5\cdot2^{-m},\qquad
 1-\tau(Z_j(t)Z_j)\le(25/2)2^{-2m}
 \quad\text{for all } |t|\le2^{m(m+5)} .
\]

There is no restriction on the transverse fields outside the indicated interval. More generally, for a diagonal interaction of range \(R\ge1\), take \(L=mR\), \(b\ge1\), \(d\ge0\) integers. The same proof gives radius \(L\), transverse field bound \(2^{-(d+b+3)L}\), time \(2^{(bm+d)L}\), operator norm error \(5\cdot2^{-bL}\) and probability cost \(2^{4L}q(2^{-dL})\) under conditional interval bounds. This is a finite-time result uniform in chain length.

### Perturbations near a local observable

[LocalMemory.lean](Mbl/Memory/LocalMemory.lean) proves [Theorem 10.5](Mbl/Memory/LocalMemory.lean#L103) for arbitrary finite alphabets. The deterministic part of the energy is diagonal. Each field couples to distinct values at its site with separation at least \(\kappa\), and its conditional interval bound is \(Q\). For \(m\) successive commutators, let \(S_r\subseteq T_r\subseteq S_{r+1}\) be nested neighborhoods. Nonzero perturbations meeting \(S_r\) must fit inside \(T_r\). A change on \(T_r\) can affect the classical energy difference through the spins on \(S_{r+1}\) only.

If there are at most \(q\) values at each site, the exceptional probability is at most \(q^{|S_m|+|T_{m-1}|}Q(2\delta/\kappa)\). On the complementary event, choose any Hermitian perturbations, including complex ones, whose maximum absolute row sums add to at most \(M\) over terms meeting \(S_m\). For \(2M\le a\delta\), \(0\le a<1\), every diagonal Hermitian contraction \(Z\) on \(S_0\) admits a Hermitian \(P\) on \(S_m\) with

\[
 \|P-Z\|\le a/(1-a), \qquad \|[H,P]\|\le 2Ma^m .
\]

The motion estimate above applies with \(k=m\). The choice of the perturbations and observable can depend on the fields.

### All times in a diluted chain

Suppose a site in a nearest-neighbor Ising chain can have a transverse field only when it is active. Assume the probability that any prescribed set of \(n\) sites is active is at most \(p^n\). The longitudinal fields have conditional densities at most \(\rho\), and the activation pattern can be correlated with them. For \(n\ge2\) and transverse fields of magnitude at most \(2^{-9n}\) on the permitted sites within distance \(n\) of \(j\), [Dilution.lean](Mbl/Memory/Dilution.lean) gives, except with probability at most \(2p^n+\rho 2^{-n}\), a traceless conserved sign supported within that distance. Its operator norm distance from \(Z_j\) and the motion of \(Z_j\) at every time are each at most \(4\cdot2^{-n}\). The autocorrelation deficit is at most \(8\cdot2^{-2n}\) and the infinite-time deficit is at most \(4\cdot2^{-2n}\). This uses the exact separation provided by inactive sites.

[ZeroVelocity.lean](Mbl/Memory/ZeroVelocity.lean) gives a consequence that requires no smallness at all. Allow any finite alphabet and any diagonal nearest-neighbor term. Every additional interaction has diameter at most one and is supported on active sites. Between two half-lines with \(n\) intervening positions, outside an event of probability at most \(p^n\), every observable on one side commutes at every time with the evolved observable from the other side. The same event works for all allowed Hamiltonians and pairs of observables. Here the bound applies in finite systems of every size.

## Small gaps

For an arbitrary fixed Hermitian \(A\) on \(n\) spins, [Walsh.lean](Mbl/Probability/Walsh.lean) treats

\[
 H(x)=A+\sum_{\varnothing\ne S\subseteq[1,n]}a_S x_S \prod_{i\in S} Z_i .
\]

If each \(x_S\) has conditional interval mass at most \(\rho r\) on intervals of length \(r\) and \(|a_S|\ge L^{-n}\), the probability of any two levels within \(\delta>0\) is at most \(32\rho(16 L)^n\delta\). The test includes equal eigenvalues with orthogonal eigenvectors. In particular all amplitudes can decrease exponentially in the length of the smallest interval containing \(S\). This model requires random coefficients for all nonempty products, including the ones spanning long intervals.

The general theorem in [Spacing.lean](Mbl/Probability/Spacing.lean) takes a family of \(N\times N\) Hermitian matrices. Suppose the divided differences along each of \(p\) parameters have the separated representation of [Pencil.lean](Mbl/Probability/Pencil.lean) with \(d\) terms. For an affine family \(d=1\). Suppose further that \(M\) rank-one measurements resolving the identity can be written, modulo scalar matrices, in the coordinate slopes with coefficient sum at most \(K\) in absolute value. With conditional interval mass bounded by \(q(r)\), the gap probability is at most \(2 p d N^2 q(16 M K\delta)\). A version for measurements with higher dimensional ranges controls pairs whose measured vectors are close to lines, which may be chosen separately for each outcome and each pair.

### Higher responses and approximate eigenvectors

In an affine Hermitian family \(A+sV\) of dimension \(D\), choose any \(k\) auxiliary field directions, with repetitions allowed. Write \(f\) for the mixed derivative of a labelled energy in these directions and \(b\) for the corresponding mixed derivative of the expectation of \(V\). The two tests \(|f-c|\le r\), \(|b|\ge z\) with \(r,z>0\) can hold only in a union of at most \(2k!4^k D^{k+1}\) intervals of length \(8r/z\). [JetState.lean](Mbl/Probability/JetState.lean) uses only the differentiated normalized eigenvector equations at each sampled point, as in [Proposition 10.9](Mbl/Probability/JetState.lean#L182). There is no requirement to continue the same label between points.

For actual mixed derivatives of order \(k\ge1\), [JetPhysical.lean](Mbl/Probability/JetPhysical.lean) bounds the probability that a weighted sum of simple selected levels from any finite collection of affine families is within \(r\) of a fixed number and that one such derivative has modulus at least \(z\). Let \(D\) be the product of the dimensions, \(p\) the number of field coordinates and \(Q(l)\) a uniform conditional bound on the mass of intervals of length \(l\). With the weights fixed and the labels free, the probability is at most

\[
 2p^k\left(\sum_{j=0}^{k-1} j!\,4^jD^{j+1}\right)Q\!\left(8(r/z)^{1/k}\right).
\]

Other levels may be degenerate, as may the tensor sum realizing the weighted frequency.

There is a second test in which the vectors need only be approximate eigenvectors. Given two pencils \(H+sT,G+sB\), take two unit vectors at a common trial energy with the sum of the residual norms at most \(r\). If their expectations of \(T,B\) differ by at least \(z\), [QuasiCover.lean](Mbl/Probability/QuasiCover.lean) covers the possible fields by at most \(2\operatorname{rank}(X\mapsto TX-XB)\) intervals of length \(8r/z\). This is [Proposition 45.5](Mbl/Probability/QuasiCover.lean#L93). The dimensions can differ.

## Random tridiagonal matrices

For a real symmetric tridiagonal matrix let \(\lambda_a\) be its ordered eigenvalues and \(F_d=\sum_a d_a\lambda_a\). The hopping entries are fixed and can vanish. Assume all entries have modulus at most \(M\ge1\), and each diagonal entry, conditionally on all others, has mass at most \(\rho r^\beta\) on every interval of length \(r\), with \(0<\beta\le1\).

[Spacing.lean](Mbl/Jacobi/Spacing.lean) proves the joint estimate of [Theorem 40.1](Mbl/Jacobi/Spacing.lean#L112). Take at most \(C_0^n\) tests \((d,c)\). Each vector \(d\) is a sum of at most \(L\) real multiples of indicators of sets of indices. The sets may overlap and the coefficients and shifts can differ between tests. Require \(\max_a|d_a|\ge\sigma>0\). For \(0<s<\beta\) and \(z>0\), the probability of a repeated eigenvalue or of even one test with

\[
  |F_d-c|\le\sigma z^{1+\beta+2s}
  \quad\text{or}\quad
  \max_i|\partial_{x_i}F_d|\le\sigma z^{1+\beta+s}
\]

is at most \(C^n z^{s\beta}\). The constant is explicit in [Scales.lean](Mbl/Jacobi/Scales.lean). In particular each fixed finite real alphabet works, as do all integer vectors of bounded height. [Derivatives.lean](Mbl/Jacobi/Derivatives.lean) proves the first and mixed second derivative identities for the ordered levels at every simple spectrum. Simplicity holds almost surely even for a general fixed real symmetric background, by [Product.lean](Mbl/Jacobi/Product.lean).

### Energies of the spin system

The many-body energies in a chain with exchange are sums over occupied one-particle levels. [Spin.lean](Mbl/Jacobi/Spin.lean) bounds the probability that any two physical levels are within \(w\) or that their difference has all field derivatives of modulus at most \(w\). This includes repeated levels. For \(0<s<\beta\le1\) the bound is

\[
       C^n w^{s\beta/(1+\beta+2s)} .
\]

It applies at fixed hopping strength, without any smallness assumption on the hopping.

[MobileUniform.lean](Mbl/Jacobi/MobileUniform.lean) gives the same form of bound for direct sums of up to \(K^n\) sectors, each with at most \(n\) mobile sites. Within a sector the onsite energies and a scalar offset are affine functions of at most \(F^n\) fields, with complex path hopping that can vary or vanish. Each onsite energy needs one field with coefficient of modulus at least \(\kappa>0\) that has zero coefficient at all other mobile sites of that sector. To compare different sectors, insert arbitrary occupations from \([0,1]\) into the affine field coefficients, including the offset. The resulting vectors of coefficients for the two sectors must have sup distance at least \(\eta>0\) for every such pair of occupations. The bound uses a uniform cutoff on the path entries. [MobileRandom.lean](Mbl/Jacobi/MobileRandom.lean) allows additional random data after conditioning and gives almost sure simplicity with pairwise distinct gradients even without the cutoff.

## A spin chain with fixed exchange

Consider a finite subset of the integer line. Let \(A\) be a real symmetric matrix with off-diagonal entries only between neighbors and off-diagonal absolute row sums at most \(t^2\), \(0<t\le1\). Write \(B=A+\mathrm{diag}(x)\) with \(|B_{ii}|\le M\) almost surely and use the same conditional interval bound. On the entire spin space use

\[
 H=\sum_{i,j} B_{ij} S_i^+S_j^-.
\]

For each sample, the proof constructs commuting traceless Hermitian signs \(Q_i\) that commute with \(H\). [Diagonalizer.lean](Mbl/Localization/Diagonalizer.lean) gives a common eigenbasis in which their values range over all bit strings and the energies are the associated occupation sums. The proof includes the transformation of the physical spin operators in [JordanWigner.lean](Mbl/Localization/JordanWigner.lean) and [Exchange.lean](Mbl/Localization/Exchange.lean).

To state the probability estimate, fix a site \(i\) and set
\[
 d=(2M+2)^2t,\qquad
 b=8\left(1+\frac{\rho\,2^{\beta+s}}{1-2^{s-\beta}}\right)^2t^s,
 \qquad \epsilon=\frac{32d}{1-d}.
\]
If \(d<1/17\) and \(b<1\), [QuasiLocal.lean](Mbl/Localization/QuasiLocal.lean) gives an exceptional probability at most \(4b/(1-b)\), uniform in the length. Outside it, all the following hold together.

* The operator norm of \(Q_i-Z_i\) is at most \(\epsilon\). At every time the motion of \(Z_i\) is at most \(2\epsilon\) in operator norm. Its normalized trace autocorrelation is at least \(1-2\epsilon^2\), with time average at least \(1-\epsilon^2\).
* For every integer \(R\ge0\) there is a traceless Hermitian sign on the physical interval of radius \(2R\) about \(i\) within \(128d^{R+1}/(1-d)\) of \(Q_i\) in operator norm. This bounds the commutator of \(Q_i\) with any exterior contraction by twice the same error.

This gives the memory and locality conclusions for the single mobile pair example of [Theorem 40.2](Mbl/Localization/Physical.lean#L51). Particles move at fixed hopping strength, and there is no density interaction between them.

### Uniformity over intervals and over conserved labels

A sharper estimate works for all intervals containing a specified site on the integer line, on one event. Suppose the hopping entries are bounded by \(g/2\) with \(g>0\) sufficiently small in terms of \(M,\rho,\beta,s,\epsilon\). Fix \(0<\epsilon<1/2\) and put

\[
       q=g^{1-\epsilon}\le 1/17,\qquad a=g^{\epsilon s\beta/32}<1 .
\]

Outside probability \(2a/(1-a)\), [SharpSpin.lean](Mbl/Localization/SharpSpin.lean) gives the memory estimates above with error \(4q/(1-q)\) and a local sign of radius \(R\) with error \(16q^{R+1}/(1-q)\). In every column of a basis realizing the occupation labels, the probability of measuring the wrong spin is at most \(4q^2/(1-q)^2\). For nested intervals agreeing within radius \(R\), [VolumeConsistency.lean](Mbl/Localization/VolumeConsistency.lean) and [SpinConsistency.lean](Mbl/Localization/SpinConsistency.lean) show that these conserved signs differ by at most \(400 g^{(1-2\epsilon)(R+1)}\) after extension by the identity.

On a finite path one can also include an alphabet of \(m\) conserved labels at each site. The coefficients of each row of the one-particle Hamiltonian may depend on labels within distance \(R\) of that site, and there may be an arbitrary extra energy of the labels. For this estimate use the original \(d,b\) and choose \(0<u\le1/64\) with \(d\le u^2\). Put \(K=m^{4(R+1)}\) and \(a=4Ku^\beta\). If \(Kb,a<1\), [Physical.lean](Mbl/Localization/Physical.lean) bounds the failure probability at the specified site by
\[
        \frac{4Kb}{1-Kb}+\rho\,32^\beta\frac{a}{1-a}.
\]
The same conserved operator gives memory across all the sectors. Its approximation by a sign within radius \(2l+R\) has error at most \(32768(2u)^{l+1}\) for every \(l\ge0\). This locality estimate includes the dependence on the conserved labels.

### Two external systems separated by an exchange segment

Consider \(n\) sites with off-diagonal absolute row sums bounded by \(g\), and left and right contacts separated by at least \(d\) sites in coordinate distance, with \(n\le4d\). Put \(q=g^{(1-\epsilon)/2}\), \(u=q^d/(1-q)^2\), \(a=g^{\epsilon s\beta/32}\), taking \(g\) sufficiently small as above. [BarrierRate.lean](Mbl/Localization/BarrierRate.lean) gives a decomposition of the segment Hamiltonian into two energies, each avoiding the opposite contact, except with probability at most \(a^n\). Intersecting with a measurable event determined by the outside fields multiplies this upper bound by the probability of that event. Write
\[
       J=8(M+1)^2 u,\qquad C=(M+1)(n+4u).
\]
The commutator of the two energies has norm at most \(J\). For arbitrary external systems and couplings satisfying the two contact restrictions, [Baths.lean](Mbl/Localization/Baths.lean) bounds the change in either external energy by \(2C+|t|J\), and the commutator of initially commuting contractions at opposite contacts after evolving one of them by \(4t^2J\). These estimates are simultaneous for the allowed couplings. They give one part of the construction in [Theorem 45.1](Mbl/Barrier/Renewal.lean#L48).

## Replacing an approximate conserved spin by an exact one

Given a Hermitian Hamiltonian \(H\), a Hermitian observable \(T\) and \(w>0\), consider all pairs of unit vectors whose residuals at a common energy are at most \(w\) each. Suppose their expectations of \(T\) always differ by less than \(1/4\). A single sign \(I\) obtained by rounding the diagonal expectations of \(T\) in an eigenbasis of \(H\) works for every Hermitian sign \(Q\) satisfying
\(\|Q-T\|\le1/4\), \(\|[H,Q]\|\le w/4\). When there is such a \(Q\), the sign \(I\) is a function of \(H\), with opposite signs separated in energy by at least \(w\). The estimates are
\[
  \|I-Q\|\le (33/w)\|[H,Q]\|,\qquad
  \|[I,X]\|\le (33/w)\|[H,X]\|
\]
for every \(X\). [Rounding.lean](Mbl/Barrier/Rounding.lean) and [Probability.lean](Mbl/Barrier/Probability.lean) prove [Theorem 45.6](Mbl/Barrier/Rounding.lean#L94), including a failure probability at most \(2D^2 Q_0(64w)\) for a \(D\)-dimensional affine family with slope \(T\) and conditional interval bound \(Q_0\).

For a unital embedding \(\phi\) into a larger complex \(C^*\)-algebra, [Renewal.lean](Mbl/Barrier/Renewal.lean) gives
\[
 \|[\phi(H)+\phi(R)+X+B,\phi(I)]\|
        \le (33/w)\|[H,R]\|+2\|B\|
        \qquad\text{if }[\phi(H),X]=0.
\]
In particular, the error is independent of the norm of \(X\).

### A spectral estimate at an arbitrary finite contact

Suppose \(Y,C\) are bounded operators in a complete orthonormal basis with energies \(E_i\), such that \(C_{ij}=(E_i-E_j)Y_{ij}\) and \(Y_{ij}=0\) for \(|E_i-E_j|<R\), \(R>0\). Then [PurePoint.lean](Mbl/Grain/PurePoint.lean) proves \(2R\|Y\|\le33\|C\|\), even with unbounded energies. [Arm.lean](Mbl/Grain/Arm.lean) propagates the restriction on entries along a tridiagonal commutator recursion. [Contact.lean](Mbl/Grain/Contact.lean) uses the resulting decay to control the weight of a string of empty sites. This proves a part of the argument in [Theorem 43.4](Mbl/Grain/Contact.lean#L26). Production of the initial restriction at the contact and the full diagonalization are additional steps.

## Coupling a spin

For a Hermitian involution \(S\), take \(H(h)=H+hS\) with \(H=H^*\), and fix \(Su=\sigma u\), \(Hu=d u+v\), \(Sv=-\sigma v\), \(\sigma=\pm1\). Let \(E_j(h),\psi_j(h)\) be the eigenvalues and any orthonormal eigenbasis of \(H(h)\). When the field law is dominated by \(\rho\) times Lebesgue measure, [Field.lean](Mbl/Sun/Field.lean) proves for every \(w>0\) that

\[
 \mathbb E_h\sum_j
 \frac{(E_j(h)-d-\sigma h)^2}{w^2+(E_j(h)-d-\sigma h)^2}
 |\langle\psi_j(h),u\rangle|^2
 \le\frac{\pi\rho}{2w}\|v\|^2 .
\]

This is the field integral in the [Quantum Sun analysis](../manuscript/mbl.pdf#nameddest=chapter.7). The sum is continuous even if the bases are chosen discontinuously. The proof in [Resolvent.lean](Mbl/Sun/Resolvent.lean) works first with an arbitrary positive semidefinite coefficient in a matrix pencil, with no invertibility requirement on that coefficient.

### Memory in a growing system

Start from any Hermitian matrix on at most \(2^b\) states. At step \(j=0,1,\dots\), tensor the current system with a spin and add \(h_j Z_j+W_j\). Assume the fields are independent with densities at most \(\rho\). A coupling \(W_j\) may be any measurable function of the preceding fields. It is Hermitian and anticommutes with \(Z_j\). There is no simplicity assumption. The first coupling is fixed. The fields can have different laws.

Write \(C_n(t)\) for the normalized trace autocorrelation of the first new spin after steps \(0,\ldots,n\). Assume \(\mathbb E\|W_j\|_2^2\le G\alpha^{2(b+j+1)}\) with \(0<\alpha<1/\sqrt2\). Then [Limit.lean](Mbl/Sun/Limit.lean) proves that almost surely \(C_n\) converges uniformly on compact time intervals to a continuous \(C_\infty\). With \(r=\sqrt2\alpha\),

\[
 \mathbb E\sup_{n\in\mathbb N\cup\{\infty\},\,t\in\mathbb R}
           (1-C_n(t))
 \le \frac{8\rho(\pi G+1)r^{b+1}}{(1-\sqrt r)^2}.
\]

One can fix the earlier spins as the bath. In the Quantum Sun model with independent random amplitudes one first fixes those amplitudes. This proves the correlation bound in part (ii) of [Theorem 36.1](Mbl/Sun/Persistence.lean#L108). The argument constructs regular functions of energy and does not require a choice of labels for the eigenvectors.

[Infinite.lean](Mbl/Sun/Infinite.lean) also gives a criterion for general mean squares \(B_j\) and seed dimension at most \(N\). Choose \(w_j>0\) nonincreasing and set

\[
 R_j=4\rho\left(\pi B_j/w_j+N\,2^{j+1}w_j\right).
\]

If \(R_j\le K v_j^2\) and \(v_j>0\) is summable, the expected maximum deficit over the finite systems and all real times is at most \(2K(\sum_j v_j)^2\). Summability of \(\sqrt{B_j}\) suffices for the convergence statement without any restriction on the spectrum or the field densities.


### Positive time averages

For the geometric assumptions of [Theorem 36.4](Mbl/Sun/Persistence.lean#L87) put \(q=\sqrt{2}\alpha\). Suppose there are \(a_j\ge0\) with \(\sum_j a_j q^{j/2}<\infty\) and \(\sum_j\Pr(|x_{j+1}|>a_j)<\infty\). Uniformly bounded fields suffice. [Persistence.lean](Mbl/Sun/Persistence.lean) proves that almost surely the time averages of the specified spin have a common strictly positive, sample-dependent lower bound in all finite volumes and in the limit. This also applies to a spin close to the seed, where the quantitative deficit bound alone can be larger than one.

[Adaptive.lean](Mbl/Sun/Adaptive.lean) includes [Theorem 36.3](Mbl/Sun/Adaptive.lean#L26) and the case \(B_j=G\,2^{-(b+j+1)}u_j^2\) with \(u_j>0\) nonincreasing and \(\sum_j\sqrt{u_j}<\infty\). The expected maximal deficit is then at most \(8\rho(\pi G+1)(\sum_j\sqrt{u_j})^2\). The extra decay of \(u_j\) matters at this exponential rate.

## From one spin to an entire basis

If the dynamics in larger and larger systems converge at each fixed time, their time averages need not converge in that order. In the normalized trace Hilbert space, let \(\mu_n\) be the spectral probability measure of a unit observable for the evolution at volume \(n\). Its mass at zero is the time-averaged correlation. [MemoryOrder.lean](Mbl/Limits/MemoryOrder.lean) proves [Theorem 9.2](Mbl/Limits/MemoryOrder.lean#L61) for a sequence of unitary evolutions on a common Hilbert space with the specified correlation laws. Agreement of the limiting memories is equivalent to
\[
 \lim_{w\downarrow0}\sup_n \mu_n(\{x:0<|x|<w\})=0 .
\]
The proof also quantifies the loss when this condition fails. In [EdgeMemory.lean](Mbl/Limits/EdgeMemory.lean) the loss is calculated for Pauli spins with a free edge. An exact zero-frequency component on the half-line can be absent in every finite chain.

Testing many spins involves a measurement with many outcomes. [Rounding.lean](Mbl/TraceBasis/Rounding.lean) and [Matching.lean](Mbl/TraceBasis/Matching.lean) construct a projection-valued measurement and a basis for it, with control of the distance from the original data. [Criterion.lean](Mbl/TraceBasis/Criterion.lean) proves that the defects tend to zero exactly when there is a common exact basis in the trace completion of the specified sequence of block measurements. This is the abstract part of [Theorem 9.4](Mbl/TraceBasis/Criterion.lean#L127). The identification of that completion and its projections with those of the physical infinite system needs additional analysis.

## Spreading and entanglement

For a list of energies \(E_i\) and sector labels \(s_i\), the condition `TraceRelations` says that every integer relation \(\sum_i c_i E_i=0\) has \(c_i=c_j\) when \(s_i=s_j\). [Continuation.lean](Mbl/Nonresonance/Continuation.lean) proves the implication from analytic continuation to this spectral condition for conditionally atomless fields, given analytic local branches and the prescribed permutation action. Constructing the paths from the terms of the Hamiltonian in [Theorem 31.1](Mbl/Nonresonance/Continuation.lean#L118) remains a separate step.

* From the spectral condition one obtains the time averages of functions invariant under sector phases in [Corollary 31.4](Mbl/LateTime/ContinuitySets.lean#L70). The [matrix identity for the trace](Mbl/LateTime/Trace.lean) needs only distinct gaps. [SpinCharge.lean](Mbl/LateTime/SpinCharge.lean) gives the mixed-state estimate in [Theorem 32.4](Mbl/LateTime/SpinCharge.lean#L133) for local probes of an exchange system with a particle-number preserving eigenbasis.
* For the state obtained by vectorizing the propagator, [AllSites.lean](Mbl/Localization/Entanglement/AllSites.lean) gives one set of times for all choices of a subset of sites. Outside an exceptional set of upper density at most \(e^{-u}\), the squared largest Schmidt coefficient at each cut is bounded by \(C(n+u)/d\), where \(d\) is the smaller subsystem dimension before adding the copies. The spectral hypothesis and the bound on the number of sectors are the ones in [Theorem 33.2](Mbl/Localization/Entanglement/AllSites.lean#L75).

### Choosing the observation time

For two signs with zero diagonal in the energy basis, [Frame.lean](Mbl/LateTime/Frame.lean) bounds the norm distance between the averaged squared commutator and \(2\mathbf1\) by
\[
             16\eta+\frac{36}{T(\delta-4\epsilon)}.
\]
Here an extra unitary at distance at most \(\eta\) from the identity takes a block basis to a true eigenbasis. Each block has pair-sum separation at least \(\delta\) before energy corrections of at most \(\epsilon<\delta/4\). An arbitrary common shift per block is allowed. There is no required separation of frequencies in different blocks.

For entanglement, [Entropy.lean](Mbl/Front/Entropy.lean) makes the required input explicit. In an interval of radius \(r\), the approximation by conditional interior evolutions has vector error at most \(e^{-cr}\). The two reduced diagonal purities in each exterior configuration sum to at most \(e^{-cr}\), and the corrected pair sums there have separation at least \(\exp[-\exp(Cr^{1/p})]\). The exterior dimensions may be arbitrarily large. Suppose these expansions are available uniformly at lengths \(r_j\to\infty\) with \(\log r_{j+1}/\log r_j\to1\), in every volume of width at least \(3r_j\).

[Quench.lean](Mbl/Front/Quench.lean) proves the lower entropy estimate in [Theorem 34.1](Mbl/Front/Quench.lean#L34) from those inputs. For \(0<a<p<1\) and \(u=\log\log T\), in every volume of width at least \(u^p\) the fraction of times in \([0,T]\) with \(S_\infty<u^a\) is at most \(e^{-u^a}\) for all sufficiently large \(T\). This also holds for the limiting entropy if the states converge at each fixed time up to separate isometries on the two sides. The proof does not require a common set of exceptional times for all volumes. Constructing these spectral expansions with the stated probabilities from the disorder law remains outside this theorem.

### Which steps construct the intervals?

[Sequence.lean](Mbl/Probability/Front/Sequence.lean) selects nested intervals with two large boundary fields and controlled interior fields. The additional conclusion on separation of pair sums assumes the fixed-interval probability bound of Lemma 34.2, which remains outside the Lean proof. The conditional selection argument also works with the more general one-site bounds in [Selection.lean](Mbl/Probability/Front/Selection.lean).

[Matching.lean](Mbl/Localization/Heavy/Matching.lean) gives the eigenbasis estimate in [Lemma 10.12](Mbl/Localization/Heavy/Matching.lean#L83). For separated levels with minimum gap \(\delta\), a Hermitian perturbation of norm \(\eta<\delta/2\) moves the eigenbasis by a unitary at distance at most \(4\eta/(\delta-\eta)\) from the identity. [Diagonalize.lean](Mbl/Localization/Heavy/Diagonalize.lean) applies this to one region with a given separated spectrum after splitting. Given a finite hierarchy of the indicated controlled gates, [Locality.lean](Mbl/Localization/Heavy/Locality.lean) gives locality in both directions and [Truncation.lean](Mbl/Localization/Heavy/Truncation.lean) bounds the rank needed to approximate every column across a cut. The recursive construction of this entire hierarchy for the random Hamiltonian in [Theorem 22.3](Mbl/Localization/Heavy/Locality.lean#L107) remains a manuscript argument.
