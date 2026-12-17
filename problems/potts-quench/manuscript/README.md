# Conformal limits, quantum magnets and Potts spectra

This folder contains seven standalone papers on critical lattice magnets and quantum spin chains. Each paper compiles cleanly on its own, and companion papers share cross-references when kept in the same directory.

## Papers

| Paper | System and main result | External inputs |
| --- | --- | --- |
| [**Square-lattice quantum Ising**](quantum-ising.pdf) ([source](quantum-ising.tex)) | Nearest-neighbour transverse-field Ising Hamiltonian in $2+1$ dimensions: anomalous Euclidean decay $G_{J_c}(x,t)\le C(1+\lvert x\rvert+\lvert t\rvert)^{-1-\lambda}$ ($\lambda>0$) and a subsequential gapless, non-Gaussian scaling limit with spatial rotation invariance and alternating even cumulants. | None (derived directly from the spin Hamiltonian) |
| [**Conformal invariance of planar Potts models**](conformal-potts.pdf) ([source](conformal-potts.tex)) | Critical square-lattice Potts model at three and four colours: all-order spin and energy correlations on the plane, cylinders and simply connected domains with free, fixed and mixed boundary arcs (including opposite banks of a slit), plus the exact three-point constant. | Three colours: transfer-matrix derivation needs no loop preprints (only the final chordal interface profile and nested $\mathrm{CLE}_{24/5}$ theorem use external interface preprints). Four colours (Chapter G): planar height estimates. |
| [**XXZ and Heisenberg spin correlations**](xxz.pdf) ([source](xxz.tex)) | Zero-field spin-$\tfrac12$ XXZ chain for every $0<\Delta\le1$, including the isotropic Heisenberg point $\Delta=1$: all-order joint Möbius-covariant limits of all three staggered spin components, real-time spacetime distributions, mutual-information decay and susceptibility near $\Delta=1$. | Six-vertex integer-height correlation and crossing inequalities specified in Section Z.1 (plane covariance is derived from transfer rows). |
| [**The golden chain and tricritical Ising**](golden-chain.pdf) ([source](golden-chain.tex)) | Microscopic golden (Fibonacci) chain: unconditional derivation of both Virasoro actions at $c=7/10$ and all separated Euclidean moments of the $\Delta=3/40$ tricritical Ising order field. Chapter ADE extends the order-field construction to $m\ge4$ height chains ($M(m,m+1)$). | None for the golden chain (Chapter Path). Chapter ADE uses the twisted spectra from [Chapter Z](xxz.pdf). |
| [**Chiral currents in rational SU($d$) chains**](currents.pdf) ([source](currents.tex)) | Infinite-chain ground states of rational $\mathrm{SU}(d)$ chains: all-order conformal limits of uniform spin and bond currents to $\mathrm{SU}(d)_1$ and $\mathrm{SU}(2)_{2S}$ Kac–Moody currents, and bond energy to the Sugawara stress tensor for $S=1/2,1,3/2$. | Commuting transfer rows and equilibrium susceptibility identities from the companion [su3-kpz manuscript](../../su3-kpz/manuscript/su3-kpz.pdf). |
| [**Long-range critical fields**](long-range-ising.pdf) ([source](long-range-ising.tex)) | Cubic-lattice quartic models with fractional Laplacian $(-\Delta)^{s/2}$ at $s=(3+\epsilon)/2$ for $n=1,2,3$ components: full conformal covariance (including inversions) for spin and $\varphi^2$, classical and oscillator-bath quantum Ising realizations, and real-time continuation. | Critical point and coupling interval of Slade and two-point bound of Lohmann, Slade and Wallace, specified in the paper. |
| [**The spectrum of Potts rings**](critical-potts.pdf) ([source](critical-potts.tex)) | Finite-size scaling spectra and thermal linear response of critical Potts rings: $c=4/5$, $x_\sigma=2/15$, $x_\varepsilon=4/5$ at $q=3$ and $c=1$, $x_\sigma=1/8$ at $q=4$ (Lean-verified), real cluster weights $0<q\le4$, logarithmic corrections at $q=4$, and phase coexistence for $q>4$. | Chapter F (full four-colour multiplicities) uses the planar height inputs of [Chapter G](conformal-potts.pdf#nameddest=study.classical-four). |

## Lean formalization

The Lean 4 project in [`../lean/`](../lean/README.md) proves the three- and four-state Potts ring spectra and three-state thermal linear response end to end from the finite-dimensional ring Hamiltonians. To inspect the formal statements, start with the [ring definitions](../lean/Quench/Headline/Defs.lean), the [main theorems](../lean/Quench/Headline/Main.lean) and the [statement guide](../lean/STATEMENT.md). The [formalization index](../lean/formalization.yaml) records the status of every numbered statement in the Potts spectrum and conformal papers, and margin marks in [critical-potts.pdf](critical-potts.pdf) and [conformal-potts.pdf](conformal-potts.pdf) link directly to the corresponding Lean declarations.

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
