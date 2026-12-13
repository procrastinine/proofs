# Spin memory and many-body localization in one dimension

[Main paper](mbl.pdf) · [Spin memory in equation (1.2)](mbl.pdf#page=4) · [Theorem 1.1 on the Heisenberg chain](mbl.pdf#page=4) · [Theorem 1.2 on permanent memory](mbl.pdf#page=5) · [Relation to previous work](mbl.pdf#page=9) · [LaTeX source](mbl.tex)

An infinite spin chain starts at infinite temperature with one spin polarized. Does the spin retain any of that polarization forever? Our example throughout is the spin-½ Heisenberg chain with unit exchange and independent longitudinal fields uniform on \([-W,W]\). We fix \(W\) before taking the infinite-volume limit, then consider arbitrarily late times.

Given any positive power of time, we can fix the disorder strength large enough that this power bounds the second spatial moment of the spin profile up to a constant. The bounds exclude ordinary spin diffusion and an absolutely integrable local autocorrelation. They allow the spin to lose all its memory eventually.

All three conclusions of [Theorem 1.1](mbl.pdf#page=4) have a [Lean proof](../lean/Mbl/Heisenberg/Theorem.lean). You can compare the [statement in terms of spin measurements](../lean/Mbl/Heisenberg/Statement.lean) directly with page 4. The [proof guide](../lean/STATEMENT.md#why-long-intervals-suffice) explains why exponentially accurate local charge corrections suffice, even though Chapters 4 and 5 give a stronger spectral construction.

## High entanglement at rare cuts

[Theorem 1.3](mbl.pdf#page=6) rules out an entropy bound uniform over all bonds, at **every fixed disorder strength**. For any \(0<\epsilon<1\), almost surely every sufficiently long box of \(N\) sites containing the origin has at least \(N^{1-\epsilon}\) cuts chosen from the fields. At each one, the min-entropy exceeds \(c\log\log N\) for a fraction of eigenstates tending to one. For the Heisenberg and XXZ chains this holds with any bounded i.i.d. law of the longitudinal fields. It applies also to a central energy window of sufficiently large fixed width at half filling. In any of these eigenbases, [Theorem 6.5](mbl.pdf#page=96) shows that all but a fraction \(\exp(-N^{1-\epsilon})\) of the vectors have this growing min-entropy at almost every selected cut. A fixed matrix product bond dimension cannot approximate these states at fixed global fidelity.

The proof uses [energy transport in a nearly uniform interval](mbl.pdf#page=86). A second argument gives [a logarithmic bound in the interval length](mbl.pdf#page=97) for individual states near the top of the spectrum. The selected cuts may occupy a vanishing fraction of the chain. Both results allow a bound on the disorder-averaged entropy at a fixed cut.

## What would prove a permanent record?

The location of the bond matters. Even a single [central energy window at half filling](mbl.pdf#page=44) would suffice if a fixed positive fraction of its states had bounded min-entropy at one prescribed bond. There is another route if the small entanglement occurs at many bonds. By [Theorem 3.3](mbl.pdf#page=34), a family of proportion as small as \(\exp(-\sqrt N)\) would suffice when each state has bounded min-entropy at a positive fraction of the bonds. These are tests for the chain at nonzero disorder.

Measure the number of up spins on the left of a bond before and after evolution in the unpolarized trace state. Take the elapsed time to be the absolute difference of two independent uniform times in \([0,T]\). If the probability of equal counts stays above **any positive constant** along arbitrarily large \(T\), [every site retains permanent memory](mbl.pdf#page=20) in almost every sample. [Theorem 2.3](mbl.pdf#page=17) explains the general principle. In a spatially ergodic chain either the distributions of net transfer stay tight uniformly over all times, or their probability in every bounded range vanishes in long time averages.

For the Heisenberg chain, [equation (2.31)](mbl.pdf#page=23) gives an equivalent test for tightness. In growing boxes, seek a positive fraction of orthogonal states of definite total magnetization and vanishing energy uncertainty. Each state needs a probability bounded away from zero for **one value of the left count**, which may depend on the state. There is no restriction on entanglement within that sector. [Theorem 2.9](mbl.pdf#page=29) gives a lower bound for this weight at strong disorder. It decays as the requested energy resolution improves, so the question of permanent memory in this chain remains open.

## What if magnetization can change?

[Theorem 3.2](mbl.pdf#page=33) applies to spatially ergodic finite-range chains at infinite temperature, even without spin conservation. Suppose that at one bulk cut a positive fraction of approximate eigenstates retain a largest squared Schmidt coefficient bounded below independently of volume. Their energy uncertainties must go to zero. Then energy transfer stays tight and every local observable with a nonzero tracial overlap with the energy retains permanent memory. In the Heisenberg chain the field gives this overlap for the longitudinal spin at every site, almost surely.

| Where to read | How the argument proceeds |
| --- | --- |
| [Part I](mbl.pdf#page=3) | [Theorem 2.1](mbl.pdf#page=11) bounds the transfer distribution for every initial state, including a domain wall. [Theorem 2.5](mbl.pdf#page=21) relates transfer to approximate eigenstates. [Theorem 2.8](mbl.pdf#page=26) shows why one cannot ask for probability tending to one in a fixed window. [Theorem 3.14](mbl.pdf#page=53) uses energy to bound local relaxation even without spin conservation. |
| [Part II](mbl.pdf#page=60) | [Theorem 4.1](mbl.pdf#page=61) constructs a localized eigenbasis on selected intervals and controls the probability of finding them. A longer interval gives a more accurate correction. At fixed disorder one may need to search farther to find it. |
| [Part III](mbl.pdf#page=85) | [Proposition 6.2](mbl.pdf#page=87) turns a conserved current into an entanglement estimate. [Theorem 6.7](mbl.pdf#page=102) bounds decay rates for a boundary reservoir. [Theorem 6.8](mbl.pdf#page=103) shows how many spins can still be read at polynomial times. [Chapter 7](mbl.pdf#page=106) uses Quantum Sun to ask when a finite thermal region can keep growing. |

In Quantum Sun the contact strengths are prescribed. For \(s\) spins at each distance \(r\), [Theorem 7.1](mbl.pdf#page=107) gives permanent spin memory for contacts decaying as \(\alpha^r\) when \(2^{s/2}\alpha<1\), under the stated field assumptions. The theorem gives no converse. In the Heisenberg chain the effective couplings as thermal regions grow remain to be determined. The [conclusion](mbl.pdf#page=110) returns to the measurement at the original bond.

The [appendix on energy windows](mbl.pdf#page=112) gives a direct comparison between local measurements near the center of the spectrum and in a product state. It explains how the required window width depends on the propagation bound.

## Building the manuscript

Run `latexmk -pdf mbl.tex` in this directory. The main paper is self-contained and has no numerical prerequisites. See the [Lean statement guide](../lean/STATEMENT.md) for the results checked in Lean and the [index](../lean/formalization.yaml) for individual statements.

[Supplementary studies and special cases](supplement/README.md) are separate. The main argument uses none of their model-specific conclusions.
