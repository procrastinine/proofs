# What is stated and what is proved

This guide gives the formal statements behind [Memory from local correction](../manuscript/majority-vote-memory.pdf). For a short introduction to the physical results, start with the [reading guide](../manuscript/README.md).
On the square lattice the north-east-centre (NEC) rule takes a majority of three bits.
Lean proves that a single bit is reliable under sufficiently weak product-bounded noise,
and that a majority on one row of a torus gives exponentially small error in its length.
For a coherent circuit these conclusions are derived from gate norms and basis
entries. For errors affecting many sites at a time the project also proves the
critical powers for both classical bursts and coherent gate errors. In continuous time a static Hamiltonian produces
switching between the ordered states on a time scale computed from the generator.

On the line, Lean proves the implications from a deterministic correction property to
Gács's two stable trajectories, and from those trajectories to clocks, distinct invariant
laws and a counterexample to the positive rates conjecture. **The existence of the
hierarchical rule is an explicit premise of these last conclusions.** Its construction
and its deterministic correction property remain open in Lean.

All declarations are in the namespace `Gacs`. The table in [formalization.yaml](formalization.yaml)
records the correspondence with the sources, and [VERIFICATION.txt](VERIFICATION.txt) records
the build and axiom check. The following abbreviations refer to the cited works.

- **G-v2**: P. Gács, *Reliable cellular automata with self-organization*, arXiv:math/0003117v2,
  source file `long-ca-ms-24.tex`.
- **G-v1**: the same, arXiv:math/0003117v1, source file `intr.tex`.
- **SST**: Swart, Szabó, Toninelli, *Peierls bounds from Toom contours*, arXiv:2202.10999v3,
  source file `SST_revision2.tex`.
- **G-Toom**: P. Gács, *A new version of Toom's proof*, arXiv:2105.05968v1,
  source file `toom-proof.tex`; this is the proof of Toom's theorem that is formalized here.
- **G-86**: P. Gács, *Reliable computation with cellular automata*, J. Comput. System Sci. 32
  (1986), 15–78.
- **Corrected sparsity proof**: the section "The sparsity lemma" of the manuscript *Memory from local correction* in this repository ([PDF](../manuscript/majority-vote-memory.pdf)),
  a corrected version of the proof of G-86 Lemma 4.1 with a lemma on two disjoint bad tiles and a
  theorem on sparsity under the product bound, which `Sparse.lean` and `SparseProb.lean` follow. The
  same manuscript also contains the proposition "Toom's rule on the torus with product-bounded
  errors", which has the form of `toom_nec_torus_manuscript_form`.

Line numbers below ("line 1085") refer to the named source files, which arXiv distributes with
each version (the "TeX source" link on the abstract page); definition and theorem numbers are
those of the arXiv PDFs.

## Conventions

| Lean | Meaning |
|---|---|
| `History X S := ℕ → X → S` | `η t x` is the state of site `x` at time `t` (Gács writes `η(x,t)`) |
| `Step X S := (X → S) → X → S` | one global step of a deterministic automaton |
| update `p = (t, x) : ℕ × X` | the computation of `η (t+1) x` from `η t`; Gács's space-time point `(x, t+1)` |
| `violSetT F η`, `violSet F η` | the updates with `η (t+1) x ≠ F t (η t) x` (time-dependent / time-independent step) |
| `IsTrajectory F η` | no violated update |

Because the update is indexed by the input time, time zero needs no special exception.
History laws use the product σ-algebra. For domination and the bounds on the torus the
underlying sample space can instead be any measure space. Estimates that use only
containment and subadditivity also apply to outer measures.

## Definitions

**`Rule S := S → S → S → S`, `Rule.step`** (`CA.lean`). Radius-1 rule on `ℤ`; `f l c r` is
the new state given left neighbour, own state, right neighbour. `f.step c x = f (c (x-1)) (c x)
(c (x+1))`. G-v2 Section 2.1, `\ol{Tr}(η,x,t)`.

**`maj`, `necStep`** (`CA.lean`). Majority of three bits; NEC majority on `ℤ × ℤ`: the new state
of `i` is the majority of the states of `i`, `i + (0,1)`, `i + (1,0)`. SST eq. `phiNEC`
(line 272), G-v2 Definition 6.6 "Toom rule" (line 3554).

**`ProductBounded F ε μ`** (`Noise.lean`). For every finite set `A` of updates,
`μ{all updates in A are violated} ≤ ε^|A|`. This is condition (b) in the definition of a
`ρ`-perturbation in G-86, Section 2: "For all subsets `E` of `A` the probability that an error
occurs at every element of `E` is not greater than `ρ^|E|`", where an error at `(t, n)` means
`x[t+1, n] ≠ D(x[t, n-1], x[t, n], x[t, n+1])`, i.e. our violated update `(t, n)`. Only finite
sets are quantified over (for `ε < 1` the infinite case follows). It is also the hypothesis of
Toom's theorem in its "arbitrary faults" form (proved here: `toom_nec_productBounded`); SST work
with i.i.d. noise that writes 0, and Toom (1980) itself is not used.

**`past t`** (`Noise.lean`). The σ-algebra generated by the coordinates `η(x,u)`, `u < t`.
With Gács's natural filtration `A_t = A(C × [0,t])`: `past (t+1) = A_t`, `past t = A_{<t}`.
Proved: `measurableSet_past_iff`, an event is in `past t` iff it is measurable and does not
distinguish histories that agree before time `t`.

**`GacsPerturbation f ε μ`** (`Noise.lean`). G-v2 Definition 2.19, elementary form (lines
1317–1329). For every input time `t`, window `x₀, …, x₀+n+1`, finite set `I` of sites with
`x₀ < x < x₀+n`, prescribed window values `s` and event `H ∈ past t`:

    μ(updates (t,x), x ∈ I, all violated  ∩  H  ∩  {η(·,t) = s on the window})
        ≤ ε^|I| · μ(H ∩ {η(·,t) = s on the window}).

**`GacsPerturbationV1 f ε μ`** (`Noise.lean`). G-v1 §2.4. Identical except `H ∈ past (t+1)`.

**`RemembersWith Pert f F`, `Remembers`, `RemembersV1`** (`Statements.lean`). G-v1 §2.4
"Remembering a few bits": there is `ε > 0` such that for each field value `v` there is an
initial configuration `ξ_v` such that every trajectory of the `ε`-perturbation started from
`ξ_v` has `μ{F(η(x,t)) = v} > 2/3` for all `x, t`. `Pert` is the notion of perturbation.

**`TransitionMatrix S := S → S → S → PMF S`, `IsPCATrajectory`, `Noisy`, `Ergodic`**
(`Statements.lean`). G-v2 Definition 2.14 "Probabilistic cellular automaton" (elementary form, lines
1183–1195) and Definition 6.4 "Ergodicity" (line 3525). `Ergodic` is in trajectory form: any two
trajectories have asymptotically equal probabilities of every finite cylinder at time `t`. This
is equivalent to Gács's "(a) unique invariant measure, (b) convergence from every initial
measure" once trajectories from every initial law and an invariant law are known to exist.

**`translate`, `IsCopy`, `box`, `IsWindow`, `Sparse`, `Tile`** (`Sparse.lean`). G-86 Section 4,
with points `(time, space) : ℤ × ℤ` and parameters `T P w : ℕ`.
`box c k = [0, c·T^k) × [0, c·P^k)` is Gács's `c V_k`; a copy is an integer translate; a
`k`-window is a copy of `w V_k`. `Sparse 0 E` iff `E = ∅`; `Sparse (k+1) E` iff for every
`(k+1)`-window `I` there is a copy `J` of `3w V_k` with `(E ∩ I) \ J` `k`-sparse ("A set is
0-sparse if it is empty. A set `E` is `k`-sparse, if for every `k`-window `I` there is a copy
`J` of `3wV_{k-1}` such that `E ∩ I \ J` is `(k-1)`-sparse"). `Tile k i j` is the copy
`(i·wT^k, j·wP^k) + 2w V_k`; tiles are a device of the corrected sparsity proof (there the level is called `j`).

**`tileCount`, `witnessCount`, `sparseBound`** (`SparseProb.lean`). `m = (2T+1)(2P+1)`;
`N₀ = 4w²`, `N_{k+1} = C(m,2)·N_k²` (size of a witness family); `s₀ = 4w²ρ`,
`s_{k+1} = (m²/2)·s_k²` (the recursion for the witness sums in the corrected sparsity proof, where `s_k` is written `Σ̄_j`).

**`errorSet F η`** (`SparseProb.lean`). The violated updates of a history on `ℤ` as a subset of
`ℤ × ℤ`: update `(t, x)` ↦ point `(t, x)`, nothing at negative times.

**`StableTrajectory f y`** (`Statements.lean`). G-86 Section 2: `y` is a fault-free history of
`f`, and for every `δ > 0` there is `ρ > 0` such that every probability law on histories that
starts from `y 0` a.s. and satisfies `ProductBounded f.step ρ` has
`μ{η(x,t) ≠ y(x,t)} ≤ δ` for all `t, x`. This is `lim_{ρ→0} maxdev(ρ) = 0`, since the class of
`ρ`-perturbations grows with `ρ` (`ProductBounded.mono`). **Time**: Gács indexes time by `ℤ`
and pins the configuration for all times through zero. Here the index set is `ℕ`.
A noisy forward history can be extended by the prescribed noiseless past, so faults
at negative times add nothing to any finite-set test. The start condition
`∀ᵐ η ∂μ, η 0 = y 0` agrees with `μ{η 0 = y 0} = 1` on a finite discrete alphabet.

## Propositions in `Statements.lean`

| Name | Statement | Source |
|---|---|---|
| `GacsTheorem` | There are `n`, a radius-1 rule on alphabet `Fin n` and a one-bit field that is remembered (v1 wording, v2 perturbation) | G-v1 Theorem 2.5 |
| `GacsTheoremV1` | Same with the v1 perturbation; the literal v1 statement | G-v1 Theorem 2.5 |
| `Gacs1986Theorem` | There are `n`, a radius-1 rule on `Fin n` and two fault-free histories that differ at every space-time point and are both `StableTrajectory` (noise: `ProductBounded`) | G-86 Theorem 1 |
| `PositiveRatesConjecture` | Every noisy nearest-neighbour PCA on `ℤ` with a finite alphabet is ergodic | G-v2 line 615 (Liggett 1985) |
| `GacsRefutesPositiveRates` | `GacsTheorem → ¬PositiveRatesConjecture` | see below |
| `ToomNECProductBounded` | For `0 ≤ ε < 3⁻²¹`, start all-`true`, NEC violations `ProductBounded ε`: `μ{η(i,t) = false} ≤ ε (1 + ∑_n n 3^{7n} ε^{n/3})` for all `i, t` | constants from SST line 1543; the summand `1` (the one-vertex contour) is missing from the display there and is needed |

The last two rows have proofs. In [PositiveRates.lean](Gacs/PositiveRates.lean),
`gacs_refutes_positive_rates` proves the implication, so using it to refute the conjecture
still requires a proof of its premise. In [ToomCount.lean](Gacs/ToomCount.lean),
`toom_nec_series` proves the numerical inequality in `ToomNECProductBounded`.
Here the error model allows correlations subject to a product bound. SST study independent
noise writing zero and an upper invariant law. The Lean proof uses a count of rooted
trees described below and does not depend on the contour estimate.

## Proved

| Name | File | Statement |
|---|---|---|
| `violSet_gauge`, `violSet_necStep_gauge` | `Gauge.lean` | π-gauge lemma: for a step commuting with global negation, `violSet F (gauge s η) = violSetT (flipStep s F) η` |
| `isTrajectory_gauge_iff` | `Gauge.lean` | fault-free form of the same |
| `productBounded_map_gauge_iff` | `Bridge.lean` | `ProductBounded` for "F then flip" under `μ` iff `ProductBounded` for `F` under the gauge push-forward |
| `maj_mono`, `necStep_monotone` | `CA.lean`, `Monotone.lean` | monotonicity |
| `lowHistory_le`, `nec_lowHistory_le` | `Monotone.lean` | if `η` starts all-`true` and `violSet F η ⊆ E`, then `lowHistory F E ≤ η` pointwise |
| `violSet_lowHistory_subset`, `lowHistory_anti` | `Monotone.lean` | `lowHistory` follows `F` off `E`; more faults give a lower history |
| `nec_measure_false_le_lowHistory` | `Bridge.lean` | measure form of the domination |
| `GacsPerturbationV1.toV2` | `ProductBound.lean` | v1 condition ⇒ v2 condition |
| `GacsPerturbation.sameTime` | `ProductBound.lean` | `μ{updates (t,x), x ∈ I, all violated} ≤ ε^|I|` |
| `GacsPerturbation.productBounded` | `ProductBound.lean` | `GacsPerturbation f ε μ → ProductBounded f.step ε μ` (finite alphabet, probability measure) |
| `gacsPerturbationV1_dirac_detHistory` | `ProductBound.lean` | the fault-free history is a trajectory of every perturbation (non-vacuity) |
| `Converse.productBounded_not_imp_gacsPerturbation` | `Converse.lean` | for `0 < ε < 1` there is a law from a deterministic start with `ProductBounded ε` and not `GacsPerturbation ε` |
| `GacsTheorem.toV1` | `Statements.lean` | `GacsTheorem → GacsTheoremV1` |
| `GacsPerturbation.fullPast`, `gacsPerturbation_iff_v1` | `Conditional.lean` | The estimate with every event through the input row, and equivalence of the two conditions for finite measures on a finite alphabet |
| `RemembersV1.toV2`, `GacsTheoremV1.toV2` | `Conditional.lean` | The reverse implication for remembering and for its existence statement |

### Following a register through a permutation

Suppose a radius-one rule has two stable histories `y₀, y₁` that differ everywhere.
In [Registers.lean](Gacs/Registers.lean) a physical symbol encodes a finite array of
registers. Each update applies the rule separately and permutes the outputs. Following a
logical register through the permutation gives a history whose violations are a subset
of the physical violations (`Registers.follow_violations`). Thus the same product bound
applies to that history. This is `Registers.follow_productBounded`, and
`Registers.follow_stable` transfers the error guarantee without assuming independent copies.

For a positive integer `p`, index the registers by `ZMod p × Bool`. Each pair starts in the
two histories indexed by zero and by a Boolean word `w` at that pair. The pairs advance
one place every two steps (`Registers.shift_even`). Reading inequality of the registers
in pair zero at time `2n` returns `w(-n)` except on the union of the two symbol-error events.
This is `Registers.cyclic_word`. For period two it uses four registers.
`Registers.clocks_of_gacs1986` recodes the resulting alphabet as `Fin m`, and
`Gacs1986Theorem.remembers` uses a stationary comparison of two registers to obtain
`GacsTheorem`. The argument allows structured initial data. Details of the physical
interpretation are in [Reliable clocks](../manuscript/chapters/reliable-clocks.tex).

### Joint errors and adaptive queries

Under a joint product bound, the maximum expected product of nonnegative
scores is the product of the individual maxima (`Fault.value_product`).
For a finite system one can take each outcome to be an entire history,
the tests to be indicators of violations at every label of a prescribed
set, and the ideal outcome to be the noiseless history. The tests
may also be arbitrary nonnegative functions that vanish on a common
ideal outcome, together with a test of total mass. If the tests are
imposed on transitions conditional on the full history,
`Fault.conditional_product` proves the corresponding result by backward
induction, with an optimal policy at every history.

On the infinite line, suppose the sites tested for a fault at each
step may be chosen using all rows through the input row. At any time
one may choose the empty set. Under `GacsPerturbation` with
$0<\varepsilon\le1$, the probability of seeing at least $k$ faulty
updates before any selected update is correct is at most
$\varepsilon^k$, even given an initial event before the tests begin.
`GacsPerturbation.adaptive` has no horizon restriction. More generally
`Predictable.Plan.anytime` allows arbitrary stakes with conditional
mean return at most one per unit, for a countable set of options.

If a test is bounded by a sum of alternatives, one must also pay for the
choice of alternatives. In a finite process, `Fault.Allocation.bound`
uses a budget for each of several simultaneous tasks at every node.
Before seeing the next update, split each budget among possible tests.
Require a conditional product bound for one test per task. Each realized
sum of returns must fund the corresponding budget at the next node.
Then the product of the initial budgets controls the expected product
of the terminal ones.

For example, a task may need $k$ successful attempts from a list of
lengths $r_i$. An attempt succeeds if it gets $r_i$ successive desired
answers before the first miss. If each prescribed set of simultaneous
misses has conditional probability at most the product of the
individual bounds $1-q_j$, `Retry.Protocol.bound` gives an upper bound
on the probability that all tasks finish with too few successes.
It is the product of the lower tails computed with independent attempts,
with success probabilities $q_j^{r_i}$ in task $j$. Tasks may be
interleaved and delayed as a function of the whole history. The
deterministic requirements on the steps of a growth process and
the construction of such a protocol for a specific medium are separate.

### From a transition matrix to a process and its invariant laws

In [PCALaw.lean](Gacs/PCALaw.lean) each site and time receives a fresh random table
with a draw for every possible input triple. A trajectory consults the entry for its
actual triple. The product measure of the tables and an arbitrary initial law gives the
prescribed initial marginal (`PCA.initial`) and the required conditional transitions
(`PCA.trajectory`). If for each input the probability of a wrong output is at most
`ε`, then `PCA.perturbation` gives the v1 conditional estimate.

To make every transition probability positive, [PositiveRates.lean](Gacs/PositiveRates.lean)
mixes the deterministic output with a uniform draw of sufficiently small positive probability.
If a Boolean field is remembered, the two starts give probabilities separated by at least
one third for an event at a single site at every time. This contradicts convergence of
finite-cylinder probabilities (`RemembersV1.noisy_not_ergodic`). The implication can be
used with either remembering statement, or with the 1986 statement through
`Gacs1986Theorem.refutes`.

[Stationary.lean](Gacs/Stationary.lean) constructs the map `PCA.evolve` on probability
laws of configurations. It is continuous in the weak topology, and
`PCA.marginal` identifies its iterates with the time marginals of the table construction.
Given a starting law, `PCA.periodic_limit` uses Cesàro averages at multiples of `k`
to obtain a law fixed by the kth iterate. Uniform probability bounds on clopen events
pass to the limit separately at each residue. The case `k = 1` gives
`PCA.invariant_exists`. With the field above, the resulting stationary laws from the
two starts are distinct (`RemembersV1.two_invariant`, `Gacs1986Theorem.two_invariant`).

For clocks, `Gacs1986Theorem.periodic_laws` gives one positive-rates transition matrix
for each `p > 0` and a law for every Boolean word of length `p`. Each law is fixed
after `2p` steps, and its readout at every site after `2j` steps differs from
`w(-j)` with probability at most `1/4`. For a word with one marked position the law
returns after `2j` steps exactly when `p` divides `j`, giving least period `p`
under the map that advances two steps.

### When positive updates must forget

Consider a finite nonempty site set $V$ and a parallel update $P$ for which each of $D$ displacements sends output sites to input sites by a permutation. Different sites may use different local transition probabilities. Suppose every letter has probability at least $\epsilon>0$ at every output for every input. Let $q$ be stationary, and for any law $p$ write $D(p\Vert q)$ for relative entropy and $p_{-i}$ for the marginal obtained by deleting site $i$.

If $q$ satisfies the one-site entropy inequality

$$
aD(p\Vert q)\le\sum_i\big[D(p\Vert q)-D(p_{-i}\Vert q_{-i})\big]
$$

for all $p$ and $0\le a\le1$, then for $0<r<1$ with $Dr\le\epsilon$ and every initial law $p$,

$$
\|pP^n-q\|_{\rm TV}^2\le (1-ar^D)^n |V|\log(1/\epsilon).
$$

Here $D$ without arguments counts displacements. The following results are in `Gacs.Erasure`.

* `Tensorizes.factors` lifts each marginal to a full law and proves all the inequalities used by `exchangeable` and `independent`. The relative entropy bounds `contract` and `kernel_bound` allow arbitrary conditional output kernels that ignore the marked inputs.
* `Incidence.retained` gives the probability law of the marks and `Incidence.reconstruct` recovers the original update by collecting the incidence coins by output. Each input is ignored with probability at least $r^D$ because it is marked if all its coins succeed.
* `Incidence.Positive.decay` iterates the resulting relative entropy bound. `Incidence.Positive.tv` proves the displayed estimate, using a lower bound on every stationary atom and `variation_sq`. In particular `product_tensorizes` and `Incidence.Positive.product_tv` give $a=1$ for a product law.

[When does a noisy spin system have to forget?](../manuscript/chapters/erasing-inputs.tex) also treats Poisson updates, infinite lattices, spatial Gibbs and hidden Markov laws, and local replacements in quantum dynamics. Those extensions are analytic.

### Information across a cut

Consider $l$ independent fair message bits encoded in initial rows of the finite PCA above. At every $t<T$ suppose a deterministic decoder reading a possibly moving block of $k$ sites predicts each bit with probability of error at most $a$, where $0<a<1/2$. Write $M_t$ for the mutual information of the block with all remaining sites in the physical distribution averaged over the message. Then the number $N_M$ of times with $M_t\le M$ satisfies

$$
(r^D)^k N_M \left[l(\log2-h(a))-M\right] \le l\log 2 ,
$$

where $h$ is the binary entropy in nats. In `Gacs.Erasure` the statement is `Incidence.Positive.rare`, and `Incidence.Positive.lifetime` gives the case of a uniform information bound. The proof starts from the update and the readout errors. `Bits.readable` uses a product distribution about the readout as a test of the information. Correlations between the actual errors are allowed. `spatial_spent` uses the erasing branches of an arbitrary stochastic update and `Incidence.Positive.storage` specializes the sum to parallel updates.

For a quantum state $\sigma$ on two finite regions, `Gacs.Correlation.mutual_le_log_rank` proves

$$
S(\sigma_A)+S(\sigma_B)-S(\sigma)\le \log \operatorname{rank}(\sigma_{ij,kl})_{(i,k),(j,l)} .
$$

The hypotheses are positive semidefiniteness and trace one of the complex matrix. Each entropy is computed from the eigenvalues, with zero contributions for zero eigenvalues. `mutual_le_bond` applies the result when the entries are a sum of products of left and right matrix entries with complex factors. The proof diagonalizes the two marginals, bounds the rank after the change of bases and removal of zero eigenvalues, and uses the normalized correlation matrix and two scalar Jensen inequalities.

In [The spatial cost of storing a string](../manuscript/chapters/spatial-cost.tex), the arguments for continuous dynamics, general quantum storage, recovery, stationary states and approximation in trace norm are analytic. The quantum rank bound above is independent of any storage construction.

### Simultaneous bounds for all regions

Fix a family of regions $B$ of size at most $K$. Suppose a stochastic decoder on $B$ can read $\ell(B)$ distinct letters from a string of $N$ independent fair bits, each with error at most $a$ at every $t<T$. The letters and decoder can vary with time. Let $M_t(B)$ denote the mutual information of $B$ with its complement in the row averaged over the message. For $R=\log 2-h(a)$ and $\Delta>0$, [AllRegions.lean](Gacs/AllRegions.lean) proves

$$
\#\{t<T:\ \exists B,\ M_t(B)\le \ell(B)R-\Delta\}\ b^K\Delta\le N\log 2.
$$

In `Erasure.Incidence.all_regions` the update has a local parallel step with replacement weight $r$ and $D$ input incidences per cell, followed by an arbitrary stochastic map. Here $b=r^D$. The loss of information about the *whole* message pays for the worst region at each time. The number of regions never appears. For $\ell(B)=|B|\ge1$, taking $\Delta=R/2$ suffices for the lower bound $M_t(B)\ge |B|R/2$ outside this common exceptional set.

[LocalProbe.lean](Gacs/LocalProbe.lean) supplies the measurement version. If the effects of a local measurement obey $M_{ij}\ge r u_{ij}1$ for a probability vector $u_i$ and $0<r<1$, then $E_{ij}=(M_{ij}-r u_{ij}1)/(1-r)$ are measurement effects. For every positive normalized multilinear state, `Erasure.Probe.Margin.read` proves that measuring $E$ and independently replacing each result with probability $r$ gives the law of $M$. In `Erasure.Probe.Margin.all_regions` the next $E$ law is assumed to be obtained by stochastic processing of the present $M$ law. The estimate then holds with $b=r$.

These are the finite row and measurement steps of [Section 19](../manuscript/chapters/spatial-cost.tex). The stronger inequality for the decoder output itself, the construction from continuous physical dynamics and the approximate rank bounds across all orderings are analytic.

### Toom's theorem (NEC majority is stable under product-bounded noise)

Headline (`Toom.lean`):

```lean
theorem toom_nec_productBounded :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      ∀ μ : Measure (History (ℤ × ℤ) Bool), IsProbabilityMeasure μ →
        (∀ᵐ η ∂μ, η 0 = fun _ => true) →
        ProductBounded (fun _ => necStep) (ENNReal.ofReal ε) μ →
          ∀ (t : ℕ) (i : ℤ × ℤ), μ {η | η t i = false} ≤ ENNReal.ofReal (C * ε)
```

In words: there are constants `C` and `ε₀ > 0` such that for every `0 ≤ ε < ε₀` and every
probability law on histories of `ℤ × ℤ` that starts all-`true` almost surely and under which,
for every finite set `A` of updates, the probability that all of them violate NEC majority is at
most `ε^|A|` (nothing is assumed about the values written by violated updates or about
independence), every site at every time is `false` with probability at most `Cε`.
`toom_nec_productBounded_explicit` is the same with `C = 4`, `ε₀ = 1/(2·26⁸)`. The event
`{η | η t i = false}` is measurable, but the proof does not use this.

| Name | File | Statement |
|---|---|---|
| `Toom.nbrs`, `Toom.Wk`, `Toom.Web`, `Toom.Web.exists_tour` | `ToomWalk.lean` | walk graph on updates `(t,x,y)` (6 fork moves, 3 + 3 arrow moves, and staying: 13 moves); a connected system of `ℓ` edges is toured by a closed walk of `2ℓ` steps from any of its points |
| `Toom.reach`, `Toom.Cand`, `Toom.card_Cand_le` | `ToomWalk.lean` | `Cand n p`: the `n`-subsets of the visited sets of walks of `8(n-1)` steps from `p`; `(Cand n p).card ≤ 2·26^{8(n-1)}` |
| `Toom.exists_Y` | `ToomTree.lean` | in a set partitioned into clusters with a symmetric "fork" relation, three connected points span a centre cluster and three legs through pairwise distinct clusters |
| `Toom.Excuse`, `Toom.Clu`, `Toom.cause` | `ToomDet.lean` | excuse maps; clusters; the cause graph of a cluster is connected (G-Toom Lemma `l.connSlice`) |
| `Toom.leg_expl`, `Toom.expl_of_cluster` | `ToomDet.lean` | the induction on time: every three points `v 0, v 1, v 2` of one cluster have `f + 1` distinct noise points below them and a connected system of `f + 3R` edges containing them, with `∑ L_j(v_j) + R ≤ f` |
| `Toom.exists_noise_set` | `ToomDet.lean` | Explanation Tree Lemma, counted form: every wrong point `r` has for some `n ≥ 1` a set `F ∈ Cand n r` of `n` noise points |
| `Toom.excuse_spec`, `Toom.nec_excuse` | `Toom.lean` | excuse maps exist when every wrong non-noise update has two wrong inputs; this holds for NEC majority from an all-`true` start |
| `Toom.nec_exists_violated_set` | `Toom.lean` | deterministic statement: `η 0 = true` everywhere and `η (t+1) i = false` imply `∃ n ≥ 1, ∃ F ∈ Cand n (t,i)`, all updates of `F` violated |
| `measure_false_succ_le`, `peierls_sum_le` | `Toom.lean` | `μ{η (t+1) i = false} ≤ ∑ₙ 2·26^{8n}·ε^{n+1} ≤ 4ε` when `26⁸ε ≤ 1/2` |
| `toom_nec_ennreal` | `Toom.lean` | the theorem for `ε : ℝ≥0∞` with `26⁸ε ≤ 1/2`, any measure |
| `toom_nec_productBounded_explicit`, `toom_nec_productBounded` | `Toom.lean` | the headline, with `C = 4`, `ε₀ = 1/(2·26⁸)`, and in existential form |
| `toom_hypotheses_dirac` | `Toom.lean` | non-vacuity: the Dirac measure at the all-`true` history satisfies the hypotheses for every `ε` |
| `toom_nec_flip_productBounded_explicit` | `Toom.lean` | for "NEC majority, then negate every cell at the steps selected by `s`" under the product bound for that rule: `μ{η t i = gaugeBit s t} ≤ 4ε` (the fault-free value is `!gaugeBit s t`); by `productBounded_map_gauge_iff` |
| `toom_nec_periodTwo_explicit` | `Toom.lean` | the case `s = fun _ => true`: the fault-free history has period two and `μ{η t i = (t odd)} ≤ 4ε` |

**The proof** is that of G-Toom Section 3 in two space dimensions (functionals `L₁ = -x`,
`L₂ = -y`, `L₃ = x + y`; the `t`-terms of the paper are dropped). A *point* is an update
`(t, x, y)`; it is *wrong* if `η (t+1) (x,y) = false` and *noise* if the update is violated.
A wrong update at time 0 is noise, and a wrong update `(t+1, x, y)` that is not noise has two
wrong inputs among `(t,x,y)`, `(t,x,y+1)`, `(t,x+1,y)`. The excuse `E_j v` is a wrong input of
`v` maximizing `L_j` over the three inputs, so `∑_j L_j(E_j v_j) = ∑_j L_j(v_j) + 1`.
Arrows go from a wrong non-noise point to its excuses; two points of time `t` are in one
cluster if joined by arrows through times `≤ t`. Induction on time proves `Expl v` for three
points of a cluster: replace them by their excuses, connect these through clusters and forks
one step down (`cause`), extract a centre and three legs of distinct clusters (`exists_Y`),
apply the induction hypothesis to each cluster with poles chosen as in the Spanning Lemma,
and add up. Distinct clusters of one time have disjoint sets of points below them, which gives
`f + 1` *distinct* noise points for `f` forks. For the root the span is `0`, so `R ≤ f` and the
web has at most `4f = 4(n-1)` edges, hence a closed walk of `8(n-1)` steps.

**Counting the explanations.** The original walk count encodes a tour of length
`8(n−1)` with 13 directions per step and marks a subset of the visited points.
[ToomCount.lean](Gacs/ToomCount.lean) gives a second encoding. A connected family of
edges yields a rooted ordered tree with possible repetitions of vertices
(`Toom.Web.rooted`). Pad to `4(n−1)` edges with stays. For `l` edges there are at most
`4^l` shapes, `13^l` direction lists and `2^{l+1}` subsets of the visited vertices.
Hence `Toom.card_treeCand_le` gives at most `2·104^{4(n−1)}` candidate sets of size `n`.

With one mark the only possibility is the root. Keeping that term exactly and summing
the others geometrically gives `ε(1 + 4·104⁴ ε)` for `104⁴ ε ≤ 1/2`. This holds for
a dominated field in `toom_nec_quadratic` and for a history law in
`toom_nec_quadratic_explicit`. On `ε < 3⁻²¹` the first correction in the SST series
alone bounds the quadratic remainder, giving `toom_nec_series`.

**Differences from G-Toom**

1. The two counts above give different constants. The second covers the
   two-dimensional range `ε < 1/(32·12⁸)`.
2. *Connected system instead of a tree.* The explanation is a connected multiset of edges
   (`Web`), not a tree. As printed, the refinement adds an arrow `v_j → Excuse_j(v_j)` for each
   kept pole; when two poles coincide and have different excuses this closes a cycle with the
   tree below. Only connectedness and the edge count are used here.
3. *Spanning Lemma.* The paper takes a minimal tree in the intersection graph of clusters and
   forks and says only two- and three-element sets remain. Two forks can share a point, and
   then the minimal tree may contain no cluster through that point, which would leave it
   unexplained; also the set chosen to contain a pole `u_j` may be a fork. Here legs alternate
   fork, cluster, fork, …, so every fork endpoint is a pole of a spanned cluster (possibly with
   coincident poles, span 0).
4. *Span accounting.* "The refinement operation increases the span by 1" holds as an
   inequality: a fork with poles assigned by the Spanning Lemma has span `-1`, `0` or `1` but
   counts `1`. The invariant proved is `∑_j L_j(v_j) + R ≤ f`.
5. *Number of noise points.* The paper contracts arrows and asserts that the forks form a tree
   on the `n` noise nodes. Here `|F| = f + 1` is proved by induction from the disjointness of
   the point sets below distinct clusters (`HasLab.unique`, `card_union_lab`).
6. *Clusters* are defined in the whole arrow graph, not in the part reachable from the root,
   and an excuse need not come from a fixed pair: `E_j v` is any wrong input maximizing `L_j`.
7. A misprint: the definition of the `ε`-perturbation in G-Toom reads
   `P{η(x,t) = Tr(…) | E₀} ≤ ε`; `≠` is meant.

### Defects dominated by NEC majority with a product-bounded thermal set

Headline (`ToomDomination.lean`), with `Ω` any type with a σ-algebra:

```lean
theorem toom_nec_defects_dominated (P : Measure Ω) (Θ : Ω → Set (ℕ × (ℤ × ℤ)))
    (ζ : Ω → History (ℤ × ℤ) Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 104 ^ 4) →
      (∀ A : Finset (ℕ × (ℤ × ℤ)),
        P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ENNReal.ofReal ε ^ A.card) →
      (∀ᵐ ω ∂P, ζ ω 0 = fun _ => true) →
      (∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ℤ × ℤ),
        (t, i) ∉ Θ ω → necStep (ζ ω t) i = true → ζ ω (t + 1) i = true) →
      ∀ (t : ℕ) (i : ℤ × ℤ), P {ω | ζ ω t i = false} ≤ ENNReal.ofReal (4 * ε)
```

In words: `Θ ω` is a random set of updates (the "thermal set") and `ζ ω` a random field of
marks on space-time, `true` for a good site and `false` for a defect. Assume that for every
finite set `A` of updates the probability that all of `A` lies in `Θ` is at most `ε^|A|`, that
almost surely the field starts all-good, and that almost surely a site with two good inputs is
written good off `Θ`: if the update `(t, i)` is not in `Θ` and at least two of the sites `i`,
`i + (0,1)`, `i + (1,0)` are good at time `t` (that is, `necStep (ζ ω t) i = true`), then `i`
is good at time `t + 1`. Then for `ε < 1/(2·26⁸)` every site at every time is a defect with
probability at most `4ε`.

- *Indexing.* An update `(t, i)` carries the input time, as in `violSetT`: `(t, i) ∈ Θ ω`
  frees the mark `ζ ω (t+1) i`, and `(t, i) ∉ Θ ω` constrains it by the marks at time `t`.
- *What is not assumed.* Nothing about the mark written at an update in `Θ`, or at a site with
  fewer than two good inputs (it may be good). `ζ` is not a noisy NEC history: off `Θ` it may
  differ from NEC majority upwards. Neither `ζ` nor the events `{ω | p ∈ Θ ω}` need be
  measurable; on a set that is not measurable `P` is the outer measure. `P` need not be a
  probability measure (the product bound with `A = ∅` gives `P(Ω) ≤ 1`), and `0 ≤ ε` is not
  used.
- *Flips.* There is no separate statement for dynamics with global flips. When the marks are
  taken relative to the ordered period-two state the flips are already removed, and the
  hypothesis on `ζ` is the one above.

| Name | File | Statement |
|---|---|---|
| `lowHistory_le_of_good` | `ToomDomination.lean` | for a monotone step `F`: if `ζ` starts all-`true` and `ζ (t+1) x = true` whenever `(t,x) ∉ Θ` and `F (ζ t) x = true`, then `lowHistory F Θ ≤ ζ` pointwise (one-sided form of `lowHistory_le`) |
| `nec_exists_thermal_set` | `ToomDomination.lean` | deterministic statement: under the two conditions on `ζ`, `ζ (t+1) i = false` implies `∃ n ≥ 1, ∃ F ∈ Cand n (t,i)` with `F ⊆ Θ` |
| `measure_defect_succ_le` | `ToomDomination.lean` | `P{ζ (t+1) i = false} ≤ ∑ₙ 2·26^{8n}·ε^{n+1}` |
| `toom_nec_defects_dominated_ennreal` | `ToomDomination.lean` | the theorem for `ε : ℝ≥0∞` with `26⁸ε ≤ 1/2` |
| `toom_nec_defects_dominated` | `ToomDomination.lean` | the headline above |
| `toom_nec_ennreal_of_defects_dominated` | `ToomDomination.lean` | `toom_nec_ennreal` again, obtained as the case `Ω =` histories, `Θ =` violation set, `ζ =` the history; a check that the two files index updates the same way |

**The proof.** For fixed `ω`, `ζ ω` dominates `lowHistory necStep (Θ ω)`, the history that starts
all-`true`, follows NEC majority off `Θ ω` and writes `false` on it (induction on time and
monotonicity of majority). Since the violation set of that history is contained in `Θ ω`
(`violSet_lowHistory_subset`), a defect of `ζ ω` at `(t+1, i)` is a `false` of the dominating
history, and `Toom.nec_exists_violated_set` gives a set `F ∈ Cand n (t,i)` inside `Θ ω`. From
there, the union bound over `F`, `Toom.card_Cand_le` and `peierls_sum_le` conclude the proof, as
in `measure_false_succ_le`. Instead of pushing `P` forward to histories and quoting
`toom_nec_productBounded_explicit`, the union bound is redone on `Ω`: the push-forward would need
`{ω | p ∈ Θ ω}` to be measurable, whereas the union bound uses only monotonicity and countable
subadditivity of `P`.

### Toom's theorem on the finite torus

Headline (`ToomTorus.lean`), with `Ω` any type with a σ-algebra and the torus `ZMod m × ZMod m`:

```lean
def necStepTorus (m : ℕ) : Step (ZMod m × ZMod m) Bool :=
  fun c i => maj (c i) (c (i.1, i.2 + 1)) (c (i.1 + 1, i.2))

theorem toom_nec_torus_defects_dominated (m : ℕ) (hm : 2 ≤ m) (P : Measure Ω)
    (Θ : Ω → Set (ℕ × (ZMod m × ZMod m))) (ζ : Ω → History (ZMod m × ZMod m) Bool) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 * 26 ^ 8) →
      (∀ A : Finset (ℕ × (ZMod m × ZMod m)),
        P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ENNReal.ofReal ε ^ A.card) →
      (∀ᵐ ω ∂P, ζ ω 0 = fun _ => true) →
      (∀ᵐ ω ∂P, ∀ (t : ℕ) (i : ZMod m × ZMod m),
        (t, i) ∉ Θ ω → necStepTorus m (ζ ω t) i = true → ζ ω (t + 1) i = true) →
      ∀ (t : ℕ) (i : ZMod m × ZMod m), P {ω | ζ ω t i = false} ≤
        ENNReal.ofReal (4 * ε +
          2 * ((t : ℝ) + m - 1) * m ^ 2 * 26 ^ (m - 1) * ε ^ ((m + 11) / 12))
```

For the torus the inputs at `i`, `i + (0,1)` and `i + (1,0)` are taken modulo `m ≥ 2`.
The product bound is assumed for finite sets of torus updates. For `ε < 1/(2·104⁴)` every site `i` at
every time `t` is a defect with probability at most

  `4ε + 2(t + m − 1)·m²·26^{m−1}·ε^{⌈m/12⌉}`

(`(m + 11) / 12` in `ℕ` is `⌈m/12⌉`). The same indexing and the same remarks on what is not
assumed (measurability, values written on `Θ`, flips) apply as in the previous section.

- `toom_nec_torus_defects_dominated_rpow`: the bound
  `4ε + 2(t + m − 1)·m²·(26·ε^{1/12})^{m−1}`, the form `C₁ε + poly(t,m)·(C₂ε^c)^{m−k}` with
  `C₁ = 4`, `C₂ = 26`, `c = 1/12`, `k = 1`, `poly(t,m) = 2(t + m − 1)m²`.
- `toom_nec_torus_manuscript_form` gives `50ε + 48·288³·t·m²·(288·ε^{1/12})^{m−4}`
  for every `m ≥ 4` and `t ≥ 0`. The range above includes `ε < 1/(32·12⁸)` in the manuscript.
- `toom_nec_torus_gacs_form` gives `48ε + 24tm²(288ε^{1/12})^m` for `m ≥ 2`
  and all `t ≥ 0`. This is the two-dimensional specialization with `r = 12` of
  the finite-size estimate in G-Toom. The formalization concerns the two-dimensional rule.

| Name | File | Statement |
|---|---|---|
| `Toom.torusProj`, `Toom.ptProj`, `Toom.necStep_lift` | `ToomTorus.lean` | reduction of sites and updates modulo `m`; NEC majority on `ℤ²` of an `m`-periodic configuration is NEC majority on the torus |
| `Toom.Spread`, `Toom.Web.spread`, `Toom.reach_spread` | `ToomTorus.lean` | a connected system of `ℓ` edges, and the visited set of a walk of `ℓ` steps, have coordinate spread (time and both space coordinates) at most `ℓ` |
| `Toom.Spread.injOn_ptProj` | `ToomTorus.lean` | a set of spread `< m` has distinct images on the torus |
| `Toom.reach_shiftPt`, `Toom.reach_split` | `ToomTorus.lean` | walks are invariant under space translations; a walk of `k + j` steps is a walk of `k` steps followed by one of `j` steps |
| `Toom.exists_block` | `ToomTorus.lean` | separator by pigeonhole: if `F` lies on a walk of `ℓ` steps, some walk of `L ≥ 1` steps visits at least `|F|/(⌊ℓ/L⌋ + 1)` points of `F` |
| `Toom.block_size_arith` | `ToomTorus.lean` | with `ℓ = 8f`, `L = m − 1`, `|F| = f + 1` and `4f ≥ m`, that number is at least `m/12` |
| `Toom.blockFamily`, `Toom.card_blockFamily_le` | `ToomTorus.lean` | the `k`-subsets of visited sets of walks of `m − 1` steps starting in `[0, S) × [0, m)²`; at most `S·m²·13^{m−1}·2^m` of them |
| `Toom.exists_noise_set_spread` | `ToomTorus.lean` | `exists_noise_set` with two more facts read off `expl_of_cluster`: the `n` noise points also belong to `treeCand (n-1)` and have times at most that of the root and spread at most `4(n − 1)` |
| `Toom.nec_exists_thermal_set_spread` | `ToomTorus.lean` | the same for a dominated field on `ℤ²` (`nec_exists_thermal_set` with the time and spread bounds) |
| `Toom.torus_defect_explained` | `ToomTorus.lean` | deterministic statement on the torus: a defect at `(t + 1, i mod m)` gives either a set `F` in both `Cand n (t, i)` and `treeCand (n-1) (t, i)` with distinct torus images all in `Θ`, or a set of `blockFamily m (t + m) ⌈m/12⌉` with distinct torus images all in `Θ` |
| `measure_torus_event_le` | `ToomTorus.lean` | the product bound applied to the image of a set on which the projection is injective |
| `measure_defect_torus_succ_le` | `ToomTorus.lean` | `P{ζ (t+1) i = false} ≤ ∑ₙ 2·104^{4n}·ε^{n+1} + (t + m)·m²·13^{m−1}·2^m·ε^{⌈m/12⌉}` |
| `measure_defect_torus_zero` | `ToomTorus.lean` | no defects at time `0` |
| `toom_nec_torus_ennreal` | `ToomTorus.lean` | the theorem for `ε : ℝ≥0∞` with `104⁴ε ≤ 1/2` |
| `toom_nec_torus_defects_dominated`, `toom_nec_torus_defects_dominated_rpow`, `toom_nec_torus_manuscript_form`, `toom_nec_torus_gacs_form` | `ToomTorus.lean` | the headline and the three corollaries above |

**The proof.** Lift `ζ ω` to the `m`-periodic field `j ↦ ζ ω t (j mod m)` on `ℤ²` and `Θ ω` to
its preimage under reduction modulo `m`; the lifted field satisfies the hypotheses of the
previous section (`necStep_lift`). A defect at `(t + 1, i)` therefore has `n ≥ 1` noise points
in `Cand n (t, ĩ)` for a lift `ĩ` of `i`, at input times `≤ t`, inside a connected system of at
most `4(n − 1)` edges. Two distinct points of `ℤ²`-space-time with the same torus image have
the same time and differ by a nonzero multiple of `m` in a space coordinate.

- For `4(n − 1) < m` the noise points have distinct images, so the product bound gives
  `ε^n`. The rooted count `2·104^{4(n−1)}` gives at most `4ε` in total.
- *Large explanations*, `4(n − 1) ≥ m`: the noise points lie on the walk of `8(n − 1)` steps of
  `Cand`. Cut into blocks of `m − 1` steps, one block visits at least
  `n/(⌊8(n − 1)/(m − 1)⌋ + 1) ≥ m/12` of them; keep `⌈m/12⌉`. Their images are distinct because
  the block has spread `≤ m − 1`. The block starts within `m − 1` time steps of one of these
  noise points, hence at a time `< t + m`, and after a translation by `mℤ²` (which changes no
  image) at a space point of `[0, m)²`. There are at most `(t + m)·m²·13^{m−1}·2^m` such sets,
  each of probability at most `ε^{⌈m/12⌉}`.

`13^{m−1}·2^m = 2·26^{m−1}` and `t + m` for a defect at time `t + 1` give the headline.

**Differences from G-Toom.** (1) The separator is not the Tree
Separator Theorem: blocks of the closed walk that tours the explanation replace subtrees. A
block is not a subtree, but its visited set has spread `≤ m − 1`, which is all that the
injectivity of the projection needs, and blocks are counted as walks (`26` per step against
`2r² = 288` for trees). (2) A block is rooted at its first point, not at a noise point; the
time of that point is within `m − 1` of a noise time, which gives `t + m` instead of `t` start
times. (3) The small regime is `4(n − 1) < m`, from the spread of the connected system, not the
length `8(n − 1)` of the walk; this is what makes the weight `m/12` rather than `m/16`.

### Collective readout on a torus

Under the same domination hypotheses, suppose `ε ≤ 52⁻¹²`. A probe is the graph of
a specified function from columns to rows, so it reads one bit per column.
A tie counts as a failure. [Collective.lean](Gacs/Collective.lean) proves these bounds.

| Event | Upper bound | Declaration |
|---|---|---|
| A given probe fails at `t+1` | `(199/200)^m + (t+m)m² 2⁻ᵐ` | `toom_nec_torus_probe_majority` |
| The full array fails at `t+1` | `m(199/200)^m + (t+m)m² 2⁻ᵐ` | `toom_nec_torus_majority` |
| Some row or the full array fails at some time from 1 through `H` | `Hm(199/200)^m + (H+m)m² 2⁻ᵐ` | `toom_nec_torus_majority_until` |

Outside the common event `torusBlockEvent`, each defect has a witness with distinct
projected updates. An intersecting witness of no greater size must start within
a bounded horizontal distance per mark, so a witness of size `n` accounts for
at most `32n` probe sites (`Toom.count_intersections`). Selecting in decreasing
size order leaves disjoint witnesses containing at least `m/64` marks altogether
when the probe fails. The product bound on those distinct marks and a weighted
sum over choices give the first exponential term. A failed full majority implies
a failed row, and the one separator event for the whole time interval is charged
only once. See [Collective readout](../manuscript/chapters/collective-readout.tex)
for the more general argument and its physical applications.

### Coherent gates and their recorded outcomes

The quantum proofs are for finite experiments. A basis index `a : Ω` describes
the spins, ancillary systems and records. A state `v : Hybrid.Ket Ω` is a complex
vector with the Euclidean norm, and `‖Hybrid.select B v‖²` is the probability of
an outcome in `B` for a normalized state. The input may include a bath that each
gate can revisit. Only the input letters needed for the calculation have to
start in their prescribed states.

In [Wiring.lean](Gacs/Wiring.lean) each stage writes one new bank of symbols from
the other. A symbol is sampled when its central input is read in the next stage,
or at the final cut. Sampling need only put a label in a fresh register that is
then isolated. A finite diagram may describe a complete torus or a finite set
of updates on the infinite lattice, closed under the predecessors needed to
compute them. Outside those updates, the history is completed by the exact
rule. This allows the same predicates on histories to be used on either lattice.

The hypotheses of [Experiment](Gacs/Quantum.lean) constrain individual nonzero
entries of the reference and perturbed gates, their action on norms, and the
initial and final normalization. On reference entries the input bank is held,
a write computes the required letter, and a capture stores the pre-gate value.
A perturbed gate can change the spins in its support. Sealed records must stay
unchanged. Each gate and its reference are additive contractions, with
`‖(Aᵢ − Bᵢ)v‖ ≤ bᵢ ‖v‖`. This includes linear isometries on the occupied
subspaces extended by zero outside them.

* `Hybrid.Expansion.weighted` expands only until the first difference at a gate
  incident to one test. That gate pays for every remaining test it can affect.
  For simultaneous failures on a finite list, the amplitude is bounded by the
  reciprocal of the product of the test weights, provided that at each test
  the sum of incident costs times the product of weights affected by each
  gate is at most one.
* `Hybrid.Experiment.productBounded` proves the product bound for the history
  law obtained from the actual output vector. For a common weight `z ≥ 1`
  the probability parameter is `z⁻²`. If there are at most `D` arguments and
  each site is read by at most `D′` outputs, it suffices that the sum of
  `bᵢ z^((D′+1)|Xᵢ|)` over gates touching one site in one stage be at most
  `1/(D+1)`. Here `Xᵢ` is the support in physical cells.
* At `z = 52⁶`, `Hybrid.Experiment.majority` and
  `Hybrid.Experiment.majority_until` give the full-array and simultaneous
  bounds in the table above as squared output norms. The latter refers to
  the joint distribution of all the indicated records.
* Given `Gacs1986Theorem`, `Hybrid.clock_output` constructs a local rule,
  comparison and starts for each period. It bounds the actual output mass on
  the wrong bit of any chosen cyclic word, at any observed site and full period.

No lower bound on the probability of any individual history is required.
[The circuit realization in Section 6](../manuscript/chapters/reliable-clocks.tex)
gives the gate construction and also a continuous-time version. The statements
in Lean use the wiring and gate hypotheses above. They do not construct a
Stinespring dilation from a given channel or treat Lindblad evolution.

### Power tails and why the type of noise matters

A single operation on many sites can make joint violation probabilities
much larger than the product bound. Two theorems treat this case. In both,
uniformity means that for every target error `δ > 0` there is a strictly
positive strength `ρ` that works at every time, on all the allowed supports,
at every observed site. The start is all true on the square lattice.

1. For classical disturbances, [BurstLaw.lean](Gacs/BurstLaw.lean) allows a
   finite list of bursts, each with a finite support of updates and a cost.
   Their activation law must obey the product bound with those costs. A
   marked update is set to false, which gives the smallest possible history
   by monotonicity. For each update the sum of costs of incident bursts of
   size at least `k` must be at most `ρ k⁻ᵖ`.
   **`Bursts.stable_iff` proves that uniformity holds exactly for `p > 2`.**
   For the upper bound, [Resolution.lean](Gacs/Resolution.lean) and
   [WalkCover.lean](Gacs/WalkCover.lean) group witnesses at resolutions
   chosen according to how many remaining tests an operation affects. The
   argument in [PowerOutput.lean](Gacs/PowerOutput.lean) sums over sizes.
   For the lower bound [BurstCross.lean](Gacs/BurstCross.lean) constructs
   independent Bernoulli bursts. Two crossing line segments force a triangle
   of wrong sites. At each of `J` scales a fresh interval of times gives
   total activation cost `min(ρ,1)/128`, and no update has to pay at two
   scales. This gives error arbitrarily close to one at a specified site.
2. For a circuit the sum is over the changes in norm of the gates touching a
   particular cell within one stage and acting on at least `k` cells.
   **`Hybrid.Coherent.site_threshold` proves uniformity for every `p > 1`.**
   The earlier `Hybrid.Power.site_threshold` at `p > 2` uses an expansion of
   amplitudes that works for much more general norms. The sharper proof uses
   the Hilbert space structure. [Diagonal.lean](Gacs/Diagonal.lean) compares
   expectations at one gate by considering the part of a diagonal observable
   above the minimum in each sector of fixed untouched bits.
   [CutBits.lean](Gacs/CutBits.lean) verifies how a discrepancy can be
   tracked without measuring the changing state. For any possible walk the
   cost is paid once on the walk and once in a surrounding region. Using a
   smooth maximum at different scales gives the estimate for all walks
   simultaneously in [ScoreCircuit.lean](Gacs/ScoreCircuit.lean).
   The volume of the region is proportional to the walk length times the
   squared radius, so balancing the costs saves one power of the radius.
   [CoherentThreshold.lean](Gacs/CoherentThreshold.lean) sums the bounds
   to obtain the sufficient estimate.

   The converse in [PulseCross.lean](Gacs/PulseCross.lean) gives
   **`Hybrid.Coherent.stable_iff`**. At scale `r` there are `r` stages
   with `r` crosses per stage. The centres lie on a diagonal, so no
   site is in more than two crosses at a stage. Each new rotation has
   sine `θ/(32r)`, where `θ = min(ρ,1)`. It takes a blank auxiliary
   label into a superposition of itself and a fresh label that specifies
   the new cross. Earlier nonblank labels are left alone. In each
   nonblank branch a single cross forces an error at the origin.
   With `J` scales the final probability of error is at least
   `1-exp(-J(θ/32)²)`. [FirstPulse.lean](Gacs/FirstPulse.lean)
   proves the norm statements, including the preservation of total mass.
   [PulsePlan.lean](Gacs/PulsePlan.lean) realizes the gates and the
   readout in the same wiring model as the upper bound. The basis
   labels encode the reachable spin and record histories. At each
   cut the maps are extended by zero off the admissible subspace.

For the physical models see [How many spins can one disturbance affect?](../manuscript/chapters/many-site-noise.tex)
and [Different stability thresholds for coherent and dissipative errors](../manuscript/chapters/coherent-threshold.tex).
Lean uses an ordinary exponential of a smoothed maximum with the largest
scale chosen to bound the length of a single walk. The resulting estimate
is summable in the size groups. The finite-size lifetime and the converse with
only spin gates have separate analytic proofs.

### Switching between the two ordered states in continuous time

In [Continuous readout](../manuscript/chapters/continuous-readout.tex)
each site measures the three inputs of the NEC rule at rate one and writes
the majority. On an `m` by `m` torus add a Hamiltonian of strength `h` times
the sum of the `m` Pauli strings that flip a whole row and a whole column
through `(i,-i)`. At the intersection the spin is flipped once. Write
`λ = 2mh²/(4m-4)`. From a constant start, compare the readout at `s/λ`
to the distribution that switches to the opposite constant string with
probability `(1-exp(-2s))/2` and otherwise stays at the initial string.

* `Readout.Square.scaled` proves a bound of `228 mh² exp(4s)` on the sum
  of the absolute errors over **every string** when `m ≥ 2`, `h > 0`,
  `16mh² ≤ 1` and `s ≥ 0`. `Readout.Square.switching_limit` takes the
  limit for any sequence with `mh² → 0`. In `Readout.Square.power_limit`
  this follows from `h = c m^(-p)` with `c > 0` and `p > 1/2`.
* `Readout.Spins.lindblad` acts on every pair of strings. The comparison
  begins with its exponential. `Readout.Spins.lift_generator` proves that
  one can index the reachable entries by the left string and the set of
  flips on which the two strings differ. With one flip the rate at
  which a read erases this difference is exactly `4m-4`.
* In `Readout.Model.switching` the error is controlled by correcting
  each ordered state, first by a coherence and then by the occupation
  of the classical process started from a flipped cross. The general
  theorem assumes a bound on this occupation. On the square torus
  `Readout.Square.recover` proves the bound by summing a decreasing
  weight over unconverted sites and using a logarithm to estimate
  the time to absorption.

The trace norm, multiple observation times, other dimensions and the
general stability threshold in continuous time have analytic proofs.

### What happens if another cross flips during growth?

In [Watching a quantum memory switch](../manuscript/chapters/watching-switches.tex)
the two-state description is replaced by a classical process on strings.
Each cross flips independently at rate `2h²/(4m-4)` while the ordinary
majority updates continue. For the same quantum system and `m ≥ 2` as
above take any `0 < h ≤ 1/4`. There is no upper bound imposed on `mh²`.

* For an arbitrary measured spin system `Readout.Spins.master_eq`
  decomposes the dynamics on pairs into all possible clock outcomes
  and a commutator. `Readout.Spins.law` gives reality, positivity
  and normalization of the diagonal. To prove positivity of the
  matrix exponential, `Readout.positive_master` first adds an arbitrarily
  small positive map and a scalar shift.
* `Readout.Spins.future` bounds the effect of a coherence on the later
  diagonal uniformly in the elapsed time. At a return to the diagonal
  the total probability is known. For a pair differing by one mask
  the weight is `4h/ℓ`, and for two or more it is `32h²/ℓ²` if the
  read rate of every nonempty difference is at least `ℓ ≥ 4Nh`, where
  `N` is the number of masks. On the square torus `ℓ = N = m` works.
* `Readout.Spins.poisson` starts from any string. Its hypotheses ask
  for a function that controls the number of possible changes,
  never increases in a classical update and increases by at most a
  given amount on a flip. `Readout.Square.activity` verifies these
  conditions for the number of disagreeing bonds. For a constant
  start, `Readout.Square.scaled_poisson` bounds the sum of absolute
  errors over all strings at time `s/λ` by `(1+5s+96s²)/m`.
  `Readout.Square.poisson_limit` lets the side grow without requiring
  the strengths to converge.
* `Readout.Square.early_simple` bounds the probability of a wrong
  majority at any chosen time `t ≥ 0` by `(1+15λt²)/m`. In
  `Readout.Square.early_limit` it tends to zero for `λt²/m → 0`
  as `m → ∞`. `Readout.Square.fails_iff` identifies the error with
  `majorityFailure` on the correctness string, so a tie counts.

These Lean results concern a single observation. The estimates for
records of repeated probes, the statistic of waiting times and the
fluctuations of a growing front are proved in the manuscript.

### Partial measurements during a coherent rotation

Suppose a controller knows which measurements have taken place, with their outcomes kept private. In [How much can a Hamiltonian learn from the times of local measurements?](../manuscript/chapters/clock-feedback.tex) two different distributions of spin strings give the same statistics on the sets being read. The following results are in `Gacs.Feedback`.

* In real amplitudes, `Coupling.local_read` gives mutually transposed maps that send either amplitude to the other after restriction to any of the read sectors. The law outside a coupling's region factors out. Different regions can overlap. Each term of the resulting generator is skew and has norm at most one by `skew` and `turn_cost`.
* The blank label couples to $N$ alternative labels with strength $h$ each. Between reads `solves` and `continuation` prove that the solution rotates at angular speed $\sqrt N h$. The reads form a sequence of refining partitions of the original strings. For each possible record `branch` calculates its final unnormalized vector. Summing those sectors gives $\sin^2(\sqrt N h t)$ for the probability of a nonblank label (`total_probability`), with the joint distribution of that label and the original values in `tested`.
* One generator can also handle a family of schedules. `Coupling.gram` constructs an orthogonal map by reflections when the inner products between all pairs of input columns agree with those between the corresponding output columns. With duplicate and current letters in separate coordinates, `Snapshot.overlap` computes that inner product on two read histories and `Snapshot.common` reduces the condition to equality of the string laws on unions of two read sets. `Snapshot.fixed` proves the vector formula for this generator with overwrites on arbitrary refining snapshots. Here each alternative can act on the full string space.
* For independent pieces with $k$-wise uniform colours, `Mask.repeated` proves the formula for $2k+1$ queried colours after addition of a shared random shift. On $B$ coordinates in a group of size $g$, `Mask.small_source` realizes order $k$ with a probability at least $1/((B g+1)^k+1)$ at the zero word. The proof uses Carathéodory's theorem on the answers to all small queries.
* In spatial coordinates $u=x+y,v=x-y$, `Paths.crossing` and `Paths.wedge` give intersections by order reversal. Given families of lifted directed paths lying within $W$ of the lines $a v\pm u=b+j M$, `Paths.Barrier.forced` bounds an avoiding path's length by $2M+W$ for $0\le W<M$ and $a>0$.

The article proves the physical representation of overwrites by these partitions using duplicates of the bits. The existence of long open crossings after random deletions, the torus construction and the Poisson time bounds are analytic. The physical application with separate supports also uses a factorization of the exterior. The controller may receive a list of sites touched during a preparation interval, with no access to timings inside that interval or during the rotation.

### Counting erroneous reads with arbitrary interaction matrices

In [The first erroneous read of a spin array](../manuscript/chapters/first-detection.tex) a test records whether an incoming value ever disagreed with its prescription. While the comparison is pending the label includes any live disagreement. A read can transfer a live disagreement into a record. The following results explain the role of that transfer.

* For the terms with one Hamiltonian insertion in each group, `Gacs.Detection.first_reads` bounds the joint moment of the counts by the volume of allowed insertion times multiplied by $(4/\gamma)^r$, where $r$ is the number of groups and $\gamma$ is a lower read rate. The hypotheses specify the support of the amplitudes before first detection and identify the squared norms at fixed insertion times with a solution of the sector equations. `Run.waiting` estimates an exponentially weighted mass through successive insertions. `expansion` sums a convergent series with the bounds on each insertion order.
* In a second proof, each recorded disagreement continues to receive auxiliary marks at rate $\gamma$. This makes the mark rate proportional to the count even when a label no longer refers to a live error. `Cut.joint` proves a drift inequality on vectors of real amplitudes from skew symmetry, norm bounds and preservation of other groups' counts. For absolutely continuous expectations with this record equation, `moments` gives a product of $8 h_i^2 \exp(9 T_i)/\gamma$, where $h_i\le1$ and $T_i$ bound strength and duration. It allows arbitrarily many tests per group. For overlapping groups `Generator.interaction` and `clearing` bound a matrix contribution and the simultaneous decrease at a shared mark, given the score comparisons in their statements.
* On a square torus, a full column of ones is protected by its own votes. `Gacs.Growth.Pulse.protect` accounts for the other ones kept by a pulse which can change only spins initially zero. From a protected column and a lower success probability per step, `PulseStep.fills` bounds the probability that even one zero is left. The chance of at least one initial success with a random count of available columns is estimated by `clean_blocks`.

The article derives the sector and mark equations for quantum measurements, checks the smooth score comparisons on families of walks, and gives the Hamiltonians and the upper and lower bounds for the lifetime. The Lean proofs address the estimates described here.

### Keeping a classical record after entanglement has disappeared

In [Classical memory after the loss of all entanglement](../manuscript/chapters/separable-memory.tex), a product measurement is followed by a random computation and preparation of product states. A difficulty is that the expansion used to compute one transition probability can have negative terms. For the finite calculation the following results are in `Gacs.LocalWeights`.

* `Control.deletion` bounds the change in a sum over subsets when one more disturbance is allowed. Contributions have an absolute product bound and factor when their spin supports are disjoint. If the sum of the absolute costs multiplied by $2^{|F|}$ through each spin is at most $\delta\le 1/8$, then all sums are positive. By `Footprints.compare` changing only contributions involving one spin costs a ratio at most $\exp(4\delta)$. Other multipliers per spin work under the stated growth hypothesis.
* For the real linear circuit in `ArrayCircuit`, a step acts on products as a product operation plus a signed multiple of another product operation, differing only on the indicated spins. The local operations are contractive in the specified size, the initial sizes are bounded, and each local terminal functional has a strictly positive reference value. Its absolute value on all allowed inputs is at most $M$ times the given lower bound. A signed coefficient $a_i$ on $F_i$ costs $|a_i|M^{|F_i|}$ before the support multiplier. `Read.value` evaluates the actual linear evolution, `Read.positive` gives strict positivity and `Read.compare` gives the two-sided bound on normalized probabilities when one end effect changes.
* `Frame.Branches.stochastic` takes a trace preserving map with two reconstruction identities and a finite expansion of each entry into such circuit readings with nonnegative classical factors. It proves that every column is a probability vector. `Frame.joint` reconstructs the map tensored with the identity on a reference. `Frame.Branches.separable` proves membership of the result in any pointed cone containing the prepared vectors tensored with positive reference vectors. It requires the reference vectors conditioned on each input effect to be positive.

These are statements about real vector spaces. The density matrix bases and local measurements, their norm bounds, the expansion of a continuous generator, the Poisson representation and the application to a chain with a stable classical field are proved in the manuscript.

### Conditioning when an environment retains quantum information

In `LocalWeights` the common deletion proof is
`Control.inCone_of_separated`. For an expansion with values in a
unital $C^*$-algebra, suppose that the empty contribution is the
identity and all contributions are self-adjoint with norm at most the
product of their local costs. Contributions on separated sets must
multiply and commute. Then `Control.Operator.controlled` bounds the
sum with prescribed insertions on both sides in operator order, and
`Footprints.compare_region` compares two sums agreeing away from a
region.

For positive effects labelled by error sets, `Tilt.posterior` applies
this to the moments obtained by weighting errors in that region by
a factor $z>1$ per error. `Tilt.conditioned` evaluates the resulting
order inequality on any purification, so the bound is proportional to
the actual record probability. `ArrayCircuit.OperatorRead.tilt` gives
one way to obtain the expansion from local linear maps. `Tilt.input`
and `Hybrid.Circuit.from_record` use the estimate to control the
next update when the input need only agree approximately with the
labels. The latter uses a path condition, charging the square root of
the input error parameter alongside the norms of changed gates.

Conversely, `Bath.Profiles.posterior` shows that a flag can be revealed
with arbitrarily high posterior probability from independent probes
if each has a likelihood ratio at least $1+c b$ at small coupling $b$
and the admissible lists of strengths have unbounded sums.
`Bath.lp_unbounded` verifies this for every finite power greater than
one. The single-probe response, the entanglement tests, the continuous
generators and the one-dimensional application are proved analytically
in [Classical records in a quantum memory with a persistent bath](../manuscript/chapters/bath-records.tex).

### Separation and partial traces for depolarizing spins

In [How long can a depolarizing spin system retain any entanglement with a reference?](../manuscript/chapters/entanglement-time.tex) the estimates use two different ways to handle a large support.

For a general pointed cone of a real vector space, `LocalWeights.Control.inCone` and `LocalWeights.Control.cone_deletion` give a two-sided order bound for a sum of operators. On each forced union the hypotheses give linear maps replacing its contents by the reference or by the signed local contribution. The first preserves the cone and the second is bounded in both signs by a multiple of the first. Both must have the specified action on disjoint contributions. In `LocalWeights.Interaction.sum_mem` the allowed multiple for a nonempty set $A$ of insertions is $C e^{g|\bigcup_{i\in A} F_i|}\prod_{i\in A} d_i$. The sum of $d_i e^{a|F_i|}$ through each spin is at most $\epsilon$, with $C\epsilon\le1/2$ and $4C\epsilon\le a-g$. This suffices for the whole sum to belong to the cone.

For the time-dependent result use real coefficients $v_p$ with a finite support $s(p)$ for each string $p$. The equation has diagonal drift $-|s(p)|v_p$ plus a sum of skew matrices. For a matrix on $F$ its norm is bounded by $2h$. An entry in row $p$ and column $q$ must vanish unless $s(q)\subseteq s(p)\cup F$ and $s(p)$ meets $F$. Write $E_S$ for the sum of squared coefficients with support in $S$. For $w>1$ suppose at each time the sum of $h w^{|F|}$ through each spin is at most $\epsilon$. Put $\kappa=2-4\epsilon\sqrt{w^2/(w^2-1)}$. In `Gacs.Depolarization`, `smoothing` proves for differentiable solutions and $\kappa\ge0$ that
\[
 E_S(0)\le b\,w^{2|S|}\ \text{for all }S
 \quad\Longrightarrow\quad
 E_S(t)\le b\,[1+(w^2-1)e^{-\kappa t}]^{|S|}.
\]
For $n$ sites and $\kappa>0$, `after_log` gives a bound $b\exp(w^2-1)$ on the full squared norm at time $(\log n)/\kappa$. The key estimates are `Turn.crossing` and `Peak.rate_scaled`. King’s hypercontractivity, the separable balls and the associated tests in the manuscript, and the examples proving necessity are outside this formalization.

### Depolarizing qubits near the threshold

[Section 28](../manuscript/chapters/critical-depolarization.tex) bounds the delay in the time at which a depolarizing chain loses entanglement with a reference. The formal statements concern two calculations in that proof.

* **Upper bound.** For $0<h^2\le3/4$ and $h>0$, `Critical.reconstruct` reconstructs a local Pauli table from pairs of physical Bloch vectors. At gain $(1-h^2)/3$ the unperturbed coefficients are uniform. A single insertion has zero diagonal at an affected site, which reduces the cost from order $h^{-2}$ to order $h^{-1}$ there. With the local control hypotheses on the supports $F_i$, the bounds $|a_i|(40/h)^{|F_i|}\le b_i$ and the trace condition, [`Critical.Drive.Small.separable`](Gacs/QubitSeparation.lean) expresses the entire finite array as a probability mixture of products.
* **Lower bound.** Starting with the singlet entries at $t=\log 3$, [`Critical.Witness.pair_integral`](Gacs/QubitPairs.lean) reflects the two insertion times and combines the four contributions to the matrix element. [`pair_sign`](Gacs/QubitPairs.lean) proves its strict sign. In [QubitWitness.lean](Gacs/QubitWitness.lean), `determinant` gives persistence of a negative determinant under a continuous change of the rescaled time. The shared-spin and repeated-interaction identities are `shared_edge` and `repeated_edge`.

The identification with the channel, estimates of higher orders, passage to continuous dynamics and final bounds on the time and entanglement per spin are analytic.

### Sparsity (G-86 Lemma 4.1, corrected proof)

| Name | File | Statement |
|---|---|---|
| `Sparse.mono` (S1), `sparse_empty`, `Sparse.succ` | `Sparse.lean` | subsets of `k`-sparse sets are `k`-sparse; `∅` is; `k`-sparse ⇒ `(k+1)`-sparse |
| `exists_tile_of_window` (S2)(a) | `Sparse.lean` | every `k`-window lies in a `k`-tile |
| `tile_disjoint_of_fst`, `tile_disjoint_of_snd` (S2)(b) | `Sparse.lean` | tiles whose indices differ by ≥ 2 in a coordinate are disjoint |
| `tile_index_mem` (S2)(d), `tile_index_of_window` (S2)(c) | `Sparse.lean`, `SparseProb.lean` | index ranges of the `k`-tiles meeting a `(k+1)`-tile (`m` of them) or a `k`-window (9) |
| `sparse_of_tiles` (S3) | `Sparse.lean` | if `G ∩ J` is `k`-sparse for every `k`-tile `J`, `G` is `k`-sparse |
| **`exists_disjoint_bad_tiles`** (`la:lem:twotiles`) | `Sparse.lean` | `¬Sparse (k+1) G` ⇒ two disjoint `k`-tiles `J₀, J₁` with `¬Sparse k (G ∩ J₀)`, `¬Sparse k (G ∩ J₁)` |
| `exists_witness` (W + count) | `SparseProb.lean` | for `B` in a `k`-tile: a family of ≤ `witnessCount k` subsets of `B`, each of `2^k` points, one of which lies in every non-`k`-sparse subset of `B` |
| `sparseBound_eq`, `witnessCount_mul_le` | `SparseProb.lean` | `s_k = (2/m²)(2w²m²ρ)^{2^k}`; `N_k ρ^{2^k} ≤ s_k` |
| `measure_not_sparse_le` | `SparseProb.lean` | `μ{¬Sparse k (E ∩ B)} ≤ N_k · ρ^{2^k}` for `B` in a `k`-tile |
| `measure_not_sparse_le_closed` | `SparseProb.lean` | the same with `(2/m²)(2w²m²ρ)^{2^k}` |
| `measure_not_sparse_le_windows` (`la:thm:sparsity`) | `SparseProb.lean` | for `B` covered by `N` `k`-windows: `≤ 9N·(2/m²)(2w²m²ρ)^{2^k}` |
| `ProductBounded.subset_errorSet_le`, `ProductBounded.measure_not_sparse_le` | `SparseProb.lean` | `ProductBounded` gives the hypothesis for `errorSet`; the bound for the violated updates of a history |
| `StableTrajectory.gacsPerturbation` | `Statements.lean` | a trajectory stable against `ProductBounded` noise is stable against `GacsPerturbation` noise |

Exact form of the main bound (`measure_not_sparse_le_closed`): for `T, P, w > 0`, any measure
`μ` on any measurable space `Ω`, any `E : Ω → Set (ℤ × ℤ)`, `ρ ≥ 0` real with
`μ{ω | H ⊆ E ω} ≤ (ofReal ρ)^|H|` for all finite `H`, any `k` and any `B` contained in some
`k`-tile,

    μ{ω | ¬Sparse T P w k (E ω ∩ B)} ≤ ofReal( 2/m² · (2·w²·m²·ρ)^(2^k) ),   m = (2T+1)(2P+1).

**Formulation.** The bound is stated for an abstract random set `E : Ω → Set (ℤ × ℤ)` because
that is all the proof uses, and then specialised to `errorSet` of a history; the general form
also applies to a two-sided-time model like Gács's. **Measurability.** None is assumed. `μ` is
applied to arbitrary sets (outer measure), and only monotonicity and finite subadditivity are
used: the bad event is contained in the finite union of the events `{H ⊆ E}`, `H` in the
witness family, to which the hypothesis applies directly.

**Comparison with the corrected sparsity proof.** The lemma "Two disjoint bad tiles"
(`la:lem:twotiles` in the majority-vote manuscript), the facts (S1)–(S3), (W), the recursion for
the witness sums and the theorem "Sparsity under the product bound" (`la:thm:sparsity`) are
formalized as written, and the lemma is true as stated. The only differences are of formulation:

1. (S2)(b) is proved in the direction used (index distance ≥ 2 ⇒ disjoint), not as an "iff".
2. (S2)(c), (S2)(d) are proved as index-range statements; the counts 9 and `m` are the sizes of
   those ranges.
3. The corrected proof defines `s_k` as the value of the witness sum on a `k`-tile and uses
   translation invariance (S2)(e). Lean does not use (S2)(e): `exists_witness` bounds the size of a
   witness family for any set inside any `k`-tile by `witnessCount k`, and `sparseBound` is
   the majorant defined by the recursion with equality.
4. The pair count is `C(m,2)` in `witnessCount` (unordered pairs of distinct tiles, via the lex
   order on indices), bounded by `m²/2` in `witnessCount_mul_le`.
5. `la:thm:sparsity` is proved for `B` *covered by* `N` windows (`B ⊆ ⋃ I_n`), which includes unions.

### Strict estimates, minimum size and deterministic correction

For `A = 2w²m²`, `A⁴ρ ≤ 1`, `ρ > 0` and `N ≥ 1`,
`measure_not_sparse_lt_exponent` gives a strict bound by
`Nρ^{2^(k−1)+1/2}` at every level `k ≥ 1`.
[SparseSharp.lean](Gacs/SparseSharp.lean) proves that `2^k` points are necessary
for a violation in a window. For `P ≥ 5` they suffice even in one time slice.
Putting probability `ρ^{2^k}` on that configuration and the remaining mass on the
empty set obeys the product bound (`exists_product_sparsity_lower`).
In particular for one window at level zero the probability can equal `ρ`,
which rules out the strict printed estimate there. This concerns failure of the
sparsity test. A trajectory can still have the correct value when the test fails.

[Descent.lean](Gacs/Descent.lean) separates the deterministic step from the probability
estimate. For each requested site and time, `SparseDescent` specifies in advance
a region at every level covered by `N` windows. In each history a top-level assertion
holds, and sparsity in each next lower region implies the corresponding lower
assertion from the preceding one. At level zero this yields the desired symbol.
For `Aρ ≤ 1/2`, the probability of failure of any of these tests is at most
`72 N w²ρ` by `measure_bad_scale_le`. This proves `SparseDescent.stable` for
a fault-free trajectory.

The proposition `HierarchicalRule` asks for a finite-alphabet rule and such a trajectory
whose values at successive times differ at every site. Its one-step advance is also
stable, by prepending a noiseless row (`StableTrajectory.advance`). Thus
`HierarchicalRule.gacs` and `HierarchicalRule.refutes` give the two-trajectory statement
and the refutation of positive rates under this deterministic hypothesis.
It remains to exhibit the rule and prove the hypothesis in Lean.

### Which variant the induction needs

`GacsPerturbation.productBounded` is proved from the **v2 elementary form** (and hence from v1).
One obstacle is that the event "all earlier updates of `A` are violated" is not in `past t`,
since violations of updates `(t-1, y)` involve `η(y, t)`. On a cylinder that fixes `η(·, t)` on a
window containing those `y`, however, the event coincides with an event of `past t`, and because
the window in Gács's definition is arbitrary, one can sum over the window values
(`measure_inter_le_of_cyl`). Here the printed index restriction `0 < i < n` costs nothing.

### Why the converse fails

The counterexample in `Converse.lean` uses the alphabet `Bool`, the identity rule and the
all-`false` start. With probability `1 - ε²` nothing happens, while with probability `ε²` site 0
flips at step 0 and site 5 flips at step 1. Since both violated updates occur together with
probability `ε²`, `ProductBounded ε` holds; yet given that site 0 is `true` at time 1, update
`(1, 5)` is violated with probability 1. The difference is that `ProductBounded` bounds joint
fault probabilities, whereas Gács's condition bounds the conditional fault probability given the
past and the current inputs. A noise model that only delivers `ProductBounded` therefore does not
meet the hypothesis of `GacsTheorem` (the 2000 paper). It does meet the hypothesis of
`Gacs1986Theorem` (the 1986 paper), which is exactly `ProductBounded`, and by
`StableTrajectory.gacsPerturbation` the 1986 conclusion also covers every `GacsPerturbation`
trajectory.

## Discrepancies and ambiguities in the sources

1. **Conditioning events.** G-v1 allows all events through the input row.
   In the elementary form of G-v2, the input window is prescribed separately and
   the other event may concern the previous rows. For finite measures on a finite
   alphabet, `GacsPerturbation.fullPast` extends the estimate to every event through
   the input row by approximating it by events in finitely many columns.
   Together with `GacsPerturbationV1.toV2` this proves `gacsPerturbation_iff_v1`.
2. **Index range.** Both versions print `0 < i_1 < ⋯ < i_k < n` with window `x_0, …, x_{n+1}`,
   so `x_n` is never a fault site although its neighbourhood is in the window; the PCA
   definition on the same page uses `i = 1, …, n`. Formalized as printed. Allowing `i ≤ n`
   gives an equivalent condition for a finite alphabet (sum over the value at one more site).
3. **Filtration.** G-v1 uses `A_t = A(C × [0,t])`. G-v2 allows any filtration containing it
   (Definition 2.12, line 1132). Formalized with the natural filtration, which admits the most
   trajectories.
4. **`A_{<0}`.** As printed, `A_{<t} = ⋃_{u<t} A_u` is empty for `t = 0`, which would make the
   v2 elementary condition vacuous at the first step. `past 0` is the trivial σ-algebra.
5. **Conditional probability.** The printed side condition is `μ(H) > 0`, but the conditioning
   event is `H ∩ {window values}`. Formalized multiplicatively.
6. **PCA definition.** G-v2 conditions on `H ∈ A_{t-1}`; G-v1 prints `A_{t-T}` with `T` not
   defined at that point. In G-v2 the product contains `\ol P(η, …)` with the random `η`.
7. **G-v1 typo.** "`P(s,r) ≤ 1-ε` whenever `s = Tr(r)`" (intr.tex §2.4); G-v2 has `≥`.
8. **"Remembers".** G-v1: `μ{η(x,t).F = s} > 2/3`. G-v2 Definition 3.1:
   `μ{η(x,t).F ≠ s} < f(t) + O(ε)`, with `ε` fixed by an existential quantifier, so `O(ε)` has
   no literal meaning. G-v1 Theorem 2.5 speaks of a "transition function"; G-v2 Theorem 3.1 of
   a "probabilistic transition matrix that remembers a field in a self-organizing way", where
   remembering for a matrix is "defined similarly".
9. **Random test prices.** In G-v2, in the subsection on strong
   trajectories, take a fair coin as the first test. At a later time
   choose the dummy test after heads and the killer after tails.
   With prior event the whole space, the expected product of
   indicators is $1/2$, while that of the displayed bounds is $1/4$
   (`Predictable.Example.random_price`). Even a deterministic bound
   on a sum of products of realized prices can undercharge a union
   (`Predictable.Example.selection`). The text identifies random
   rectangles with the argument for colony birth. These examples
   concern that method of composing random tests. They do not apply
   to the elementary condition `GacsPerturbation` or to the 1986
   product bound.
