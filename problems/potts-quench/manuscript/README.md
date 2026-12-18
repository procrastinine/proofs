# Conformal limits, quantum magnets and Potts spectra

This folder contains seven papers on critical lattice magnets and quantum spin chains. You can read each paper independently. Keep the PDFs together to follow links between papers, and use the [build script](build.rb) to resolve those references when typesetting the collection.

## Papers

| Paper | System and main result | External inputs |
| --- | --- | --- |
| [**Square-lattice quantum Ising**](quantum-ising.pdf) ([source](quantum-ising.tex)) | For a nearest-neighbour magnet in $2+1$ dimensions, the spin pair decays faster than inverse distance by a fixed power. With time units chosen from the spectrum, [every sequence of lengths](quantum-ising.pdf#nameddest=theorem.23.4) tending to infinity has a subsequence with an interacting, gapless limit. A [two-sided power bound](quantum-ising.pdf#nameddest=theorem.25.1) on the low-energy spectral weight of one spin applies in the original magnet. A positive threshold for that spin on [any momentum set of positive area](quantum-ising.pdf#nameddest=theorem.27.2) would force the time unit to be comparable to length. One can also [test for this growth using spin averages at two prescribed times](quantum-ising.pdf#nameddest=proposition.27.4). The limit is invariant under spatial rotations. Whether it satisfies the [criterion for rotations mixing space and time](quantum-ising.pdf#nameddest=theorem.28.1) remains open. | [Section 1](quantum-ising.pdf#nameddest=section.1) specifies the quantum Ising sharpness, infrared and continuity results and the finite-graph covariance inequality. The classical cubic-lattice conformal limit is not assumed. |
| [**Conformal invariance of planar Potts models**](conformal-potts.pdf) ([source](conformal-potts.tex)) | Spin and bond correlations for the three- and four-colour quantum chains in the ground state and at positive temperature in the scaling limit. For the classical square lattice we obtain conformal covariance on simply connected domains. [The boundary conditions depend on the number of colours.](#which-conformal-limits-were-already-known) | At three colours only the interface formula and nested loop limit use interface preprints. At four colours the field results use [three planar height estimates](conformal-potts.pdf#nameddest=theorem.G.1.1). |
| [**XXZ and Heisenberg spin correlations**](xxz.pdf) ([source](xxz.tex)) | Zero-field spin-$\tfrac12$ XXZ chain for every $0<\Delta\le1$, including the isotropic Heisenberg point $\Delta=1$: all-order joint Möbius-covariant limits of all three staggered spin components, real-time spacetime distributions, mutual-information decay and susceptibility near $\Delta=1$. | Six-vertex integer-height correlation and crossing inequalities specified in Section Z.1 (plane covariance is derived from transfer rows). |
| [**The golden chain and tricritical Ising**](golden-chain.pdf) ([source](golden-chain.tex)) | Microscopic golden (Fibonacci) chain: unconditional derivation of both Virasoro actions at $c=7/10$ and all separated Euclidean moments of the $\Delta=3/40$ tricritical Ising order field. Chapter ADE extends the order-field construction to $m\ge4$ height chains ($M(m,m+1)$). | None for the golden chain (Chapter Path). Chapter ADE uses the twisted spectra from [Chapter Z](xxz.pdf). |
| [**Chiral currents in rational SU($d$) chains**](currents.pdf) ([source](currents.tex)) | Infinite-chain ground states of rational $\mathrm{SU}(d)$ chains: all-order conformal limits of uniform spin and bond currents to $\mathrm{SU}(d)_1$ and $\mathrm{SU}(2)_{2S}$ Kac–Moody currents, and bond energy to the Sugawara stress tensor for $S=1/2,1,3/2$. | Commuting transfer rows and equilibrium susceptibility identities from the companion [su3-kpz manuscript](../../su3-kpz/manuscript/su3-kpz.pdf). |
| [**Long-range critical fields**](long-range-ising.pdf) ([source](long-range-ising.tex)) | Cubic-lattice quartic models with fractional Laplacian $(-\Delta)^{s/2}$ at $s=(3+\epsilon)/2$ for $n=1,2,3$ components: full conformal covariance (including inversions) for spin and $\varphi^2$, classical and oscillator-bath quantum Ising realizations, and real-time continuation. | Critical point and coupling interval of Slade and two-point bound of Lohmann, Slade and Wallace, specified in the paper. |
| [**The spectrum of Potts rings**](critical-potts.pdf) ([source](critical-potts.tex)) | From the finite quantum Hamiltonian we obtain the three-colour spectrum and thermal linear response, and the four-colour ground energy and gaps. We also study real cluster weights, logarithmic corrections at four colours and coexistence above four colours. | The [full four-colour multiplicities](critical-potts.pdf#nameddest=theorem.F.1.1) use the height estimates of Chapter G. The [first gap](critical-potts.pdf#nameddest=theorem.Y.1.1) is independent of these estimates. |

## Which conformal limits were already known?

The [comparison on page 3](conformal-potts.pdf#nameddest=potts.comparison) distinguishes a classical spin on the square lattice from a spin evolved by a quantum Hamiltonian. Pei's preprints of 16 December 2026 for [three colours](https://hexagonmath.org/2612.02810v2) and [four colours](https://hexagonmath.org/2612.02812v1) identify conformal field theories generated by classical plane spins under the inputs stated there. Their finite-energy states arise by reflecting continuum spins in a circle.

| System | Prior results | What is derived here |
| --- | --- | --- |
| Classical, three colours | Pei treats [mixed spins in the plane](https://doi.org/10.5281/zenodo.24289951) and [free-boundary loops in a square](https://doi.org/10.5281/zenodo.25267725). | Interior spin and energy products transform under conformal maps of [any proper simply connected domain](conformal-potts.pdf#nameddest=theorem.Dom.1.2) with free or fixed boundary. When the whole boundary is prescribed, finitely many colour changes can distinguish [the banks of a slit](conformal-potts.pdf#nameddest=theorem.Dom.13.1). [Mixed free and fixed arcs](conformal-potts.pdf#nameddest=theorem.Dom.12.1) require a bounded Jordan domain with uniform marked boundary convergence. |
| Classical, four colours | [Chen and Xia](https://arxiv.org/abs/2605.31374v2) treat a single balanced spin in the plane. [Averous and coauthors](https://arxiv.org/abs/2610.08507v1) give the free-boundary loop limit and state covariance of centred spins in simply connected domains. | From the height estimates we obtain [cluster partitions](conformal-potts.pdf#nameddest=theorem.G.5.1), mixed spin and energy correlations, and [alternating arcs](conformal-potts.pdf#nameddest=theorem.G.7.2) on Jordan domains. |
| Quantum, three and four colours | [Dasmahapatra and coauthors](https://arxiv.org/abs/hep-th/9304150) predicted the three-colour spectrum from the Bethe equations. The classical plane constructions above identify fields after taking the continuum limit. | We identify the [lattice spin and nearest-neighbour bond at different imaginary times](conformal-potts.pdf#page=2) and count the levels of the finite ring in the scaling limit. At three colours we also compute [fixed-aspect thermal traces with insertions](conformal-potts.pdf#nameddest=theorem.V.1.1) for even circumference. The four-colour field limits and full level count use the planar height estimates. |

## Lean formalization

The Lean 4 project in [`../lean/`](../lean/README.md) derives the three-state ring spectrum and thermal linear response from finite Hamiltonians. At four colours the proofs include the ground energy, the first gap and the threefold multiplicity of the first excited level. The full four-colour level count and the domain results are given in the manuscripts. To inspect the formal statements, start with the [ring definitions](../lean/Quench/Headline/Defs.lean), the [main theorems](../lean/Quench/Headline/Main.lean) and the [statement guide](../lean/STATEMENT.md). The [formalization index](../lean/formalization.yaml) records the status of the numbered results in the chapters it indexes, and margin marks in [critical-potts.pdf](critical-potts.pdf) and [conformal-potts.pdf](conformal-potts.pdf) link to appendices that give the corresponding Lean declaration names.

## Contents of the multi-chapter papers

### [Conformal invariance of planar Potts models](conformal-potts.pdf)

- **C** &nbsp; [Three colours on cylinders and in the plane](conformal-potts.pdf#nameddest=study.classical-potts) · [source](conformal/classical-potts.tex)
- **G** &nbsp; [Four colours on cylinders and in the plane](conformal-potts.pdf#nameddest=study.classical-four) · [source](conformal/classical-four.tex)
- **B** &nbsp; [The leading effect of a distant boundary](conformal-potts.pdf#nameddest=study.potts-boundaries) · [source](conformal/potts-boundaries.tex)
- **W** &nbsp; [Energy inequalities and the response to a change of angle](conformal-potts.pdf#nameddest=study.potts-stress) · [source](conformal/potts-stress.tex)
- **D** &nbsp; [The thermal field and three-point functions at three colours](conformal-potts.pdf#nameddest=study.potts-energy) · [source](conformal/potts-energy.tex)
- **V** &nbsp; [The complete spin and energy matrices at three colours](conformal-potts.pdf#nameddest=study.potts-fields) · [source](conformal/potts-fields.tex)
- **A** &nbsp; [Lattice amplitudes for the three-state spin and bond](conformal-potts.pdf#nameddest=study.potts-amplitudes) · [source](conformal/potts-amplitudes.tex)
- **OPE** &nbsp; [Mixed correlations from a pair of spins](conformal-potts.pdf#nameddest=study.potts-pairs) · [source](conformal/potts-pairs.tex)
- **Dom** &nbsp; [Conformal covariance with free or fixed boundary colours](conformal-potts.pdf#nameddest=study.domains) · [source](conformal/domains.tex)
- **Ring** (Appendix) &nbsp; [Changing the lattice angles and the thermal preparation](conformal-potts.pdf#nameddest=study.potts-thermal) · [source](potts/potts-thermal.tex)

### [The spectrum of Potts rings](critical-potts.pdf)

- **L** &nbsp; [Three-state rings, finite networks and spin release](critical-potts.pdf#nameddest=study.critical-potts) · [source](potts/critical-potts.tex)
- **Y** &nbsp; [Ground energies and first gaps for all cluster weights](critical-potts.pdf#nameddest=study.twists) · [source](potts/twists.tex)
- **F** &nbsp; [The full four-colour spectrum from height correlations](critical-potts.pdf#nameddest=study.four-characters) · [source](potts/four-characters.tex)
- **X** &nbsp; [The isolated low levels above four colours](critical-potts.pdf#nameddest=study.coexistence) · [source](potts/coexistence.tex)

## Building the PDFs

With Ruby, a full TeX Live installation, Poppler and qpdf installed, run `ruby build.rb` in this directory. The script checks [formalization.yaml](../lean/formalization.yaml), compiles all seven papers until cross-references settle, verifies every internal and cross-paper PDF link, and replaces the PDFs only after all checks pass.
