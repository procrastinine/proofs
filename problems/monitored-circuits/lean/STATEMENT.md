# What the Lean proofs establish

To compare a theorem in [Memory in monitored quantum circuits](../manuscript/monitored-circuits.pdf) with its formal statement, follow the margin link to Appendix J. You can then search [the index](formalization.yaml) by LaTeX label to find the source files. The names below omit the common `Monitored.` prefix.

## How much rank can pass through a measurement record?

Fix the wiring, the local dimension $d$ and a record of basis outcomes. Pinning the measured legs leaves a matrix $K$ from the input to the surviving outputs. If the minimum cut has size $C$, its rank is at most $d^C$. To prove equality for generic gates, one can route $C$ independent indices through the wiring and exhibit a nonzero minor. The entries selected by the free indices at each gate must be distinct. This is how the formalization represents a consistent record.

In [Reference.lean](Monitored/Reference.lean), `Wiring.Record.reference_all_ae` gives the rank of the unnormalized reference Gram matrix for a register of dimension $s$ after Haar encoding. It equals $\min(s,d^C)$ almost surely, simultaneously for all consistent records of this wiring. Normalization by a positive scalar preserves rank. For $s=2$, the reference remains entangled exactly when $C>0$. The manuscript takes a countable intersection to treat all depths.

## Why is the critical lifetime linear?

Write $h=1-e^{-g}$ with $g>0$. On a ring of size $N$, each independent layer makes $\lfloor gN\rfloor$ nearest-neighbour draws with replacement and measures $\lfloor hN\rfloor$ distinct sites. Thus $N-\lfloor hN\rfloor$ sites remain unmeasured.

The proof in [CriticalTime.lean](Monitored/CriticalTime.lean) starts from `Row.Cylinder.Critical` in [Contiguity.lean](Monitored/Contiguity.lean). Both hypotheses concern independent horizontal and vertical bonds with probabilities $h$ and $1-h$.

* The crossing probability for a cylinder of height and circumference $N$ stays bounded away from zero and one.
* At each admissible scale, expose the bonds in an annulus. The chance that **some** filling of the remaining bonds can make the central bond pivotal is at most $C B^{-\mu}$, where $B$ is the scale ratio and $\mu>1$. The filling may depend on the exposed bonds.

From these inputs, `Row.Cylinder.critical_time` proves survival bounds at the two exact counts. For the encoded qubit, `Row.Cylinder.z_one_encoded` gives $\log(\sum_t S_N(t))/\log N\to1$, with $S_N(t)$ the probability of exact survival. The local dimension may vary with $N$. Appendix D proves the independent estimates on paper. This accounts for the different markings of Proposition D.11 and Theorem 3.3.

## Why can entropy decay earlier?

A narrow connection can preserve rank while strongly suppressing a singular value. [Compression.lean](Monitored/Compression.lean) constructs a measurable approximation of rank at most one. In [Filters.lean](Monitored/Filters.lean), `design_filter_series` applies it to a chain with $s$ internal random filters and two independent outer filters under explicit moment assumptions. The same replacement works for every finite family of linear observations. The expected squared error is at most $(d/(d+1))^{s/2}$ times the original expected squared signal. Finding enough compulsory filters in a random circuit is the geometric part of Chapter 5.

## Where the scaling arguments continue on paper

* [Response.lean](Monitored/Response.lean) separates bounds on a finite graph from the power counting for a distant band. The square-lattice specialization at $67/24$ needs a two-sided constant-factor estimate for the one-arm probability. Lean does not supply that estimate.
* [Renewal.lean](Monitored/Renewal.lean) proves convergence for a renewal sequence bounded above and away from zero with a positive one-step return. `Renewal.Law.two_ends` allows a free piece at each end. Chapter 13 identifies the renewal sequence and proves the Poisson approximation for the last surviving qudits.
* [PauliThreshold.lean](Monitored/PauliThreshold.lean) proves the qubit jump criterion used in Chapters 20 and 21. The passage to the limiting spectrum is in the manuscript.

For the remaining correspondences, including the proofs about changes to the measurement schedule, see [Appendix J](../manuscript/chapters/lean-entries.tex). The [build guide](README.md) explains how to check the names, modules and axioms.
