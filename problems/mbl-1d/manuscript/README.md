# Spin memory and many-body localization in one dimension

[Collected paper](mbl.pdf) · [AC conductivity separation](ac-conductivity.pdf) · [Dephasing and qubit storage](dephasing.pdf) · [Rare-cut entanglement](rare-cuts.pdf) · [Subdiffusion (Lean-verified)](subdiffusion.pdf) · [Lean project](../lean/README.md)

An infinite spin-$\tfrac12$ Heisenberg chain with unit exchange and independent longitudinal fields uniform on $[-W,W]$ starts at infinite temperature with one spin polarized. Does that spin retain any polarization forever when $W$ is fixed before taking the infinite-volume limit? Permanent memory in this chain remains open, and the papers in this folder establish rigorous transport, absorption, dephasing and entanglement theorems directly from the microscopic Hamiltonian.

## Standalone papers

Each standalone PDF preserves the chapter, equation and theorem numbering of the [collected paper](mbl.pdf). Keep the PDFs in the same directory so cross-chapter links resolve into `mbl.pdf`.

| Paper | Main results | Lean status |
| --- | --- | --- |
| [**Many-spin resonances and AC conductivity**](ac-conductivity.pdf) (Chapter 8, [source](chapters/resonances.tex)) | At large fixed $W$ and sufficiently small $\nu>0$, Theorem 8.1 bounds the current spectral weight of the infinite Heisenberg chain from below by $c_W d\,\nu^{2-\alpha}\log^2(1/\nu)$ on $[\nu-d,\nu+d]$ for $\nu^2\le d\le\nu/4$ and some $\alpha>0$. On $[\nu,2\nu]$ this yields a lower bound of order $\nu^{3-\alpha}\log^2(1/\nu)$, which exceeds the XX upper bound of order $\nu^3\log^3(1/\nu)$. | Manuscript proof only |
| [**Microscopic dephasing and qubit storage**](dephasing.pdf) (Chapter 9, [source](chapters/dephasing.tex)) | Start with all spins along $X$ and take the infinite-volume limit first. Write $D=\log(2W)$ and $k=\log t/D$. As $k\to\infty$ with $k=o(D)$, the entropy per cut grows as $3k/5$ bits in probability. The next term $-\sqrt{8/(125\pi)}\sqrt{k}$ and the law of the Schmidt weights require $k=o(D^{2/3})$. A block approaches the maximally mixed state for $\ell/k\to v<6/5$ (Theorems 9.1 and 9.6). Theorems 9.11 and 9.12 and Corollary 9.14 address storage and spin echoes.                                                                                                                                                                      | Manuscript proof only |
| [**High entanglement at rare cuts**](rare-cuts.pdf) (Chapter 6, [source](chapters/boundary.tex)) | For the spin-$1/2$ XXZ chain with nonzero transverse exchange and bounded i.i.d. longitudinal fields, fix $0<\varepsilon<1$. Almost surely every sufficiently large box of $N$ sites containing the origin has a set of at least $N^{1-\varepsilon/2}$ cuts determined by the fields. In any energy eigenbasis, all but a fraction $\exp(-N^{1-\varepsilon})$ of the vectors have min-entropy at least $c\log\log N$ at a fraction of this set tending to one (Theorems 1.3 and 6.5). | Partially formalized in Lean |
| [**Subdiffusive transport and slow relaxation**](subdiffusion.pdf) (Chapters 1–5, [source](subdiffusion.tex)) | At large fixed $W$ with $\zeta=\exp(-c\log W\log\log W)$: spin second moment $m_2(t)\le C_W(1+\lvert t\rvert)^\zeta$, domain-wall transfer tail $\le 2e^{-u}$ beyond $K(1+\lvert t\rvert)^\zeta$, and finite-$\beta$ connected autocorrelation lower bound $\ge B T^{-\zeta}$ (Theorem 1.1). Also includes the tightness-versus-escape dichotomy (Chapters 2–3). | **Theorem 1.1 verified in Lean 4** ([statement](../lean/Mbl/Heisenberg/Statement.lean), [proof](../lean/Mbl/Heisenberg/Theorem.lean)) |

For the storage problem the spins outside the register start in the maximally mixed state. If $\ell/k\to v$, the optimal number of qubits per unit $k$ tends to $(v-1)_+$. At fixed large $W$, with high probability over the fields, a prescribed register of $\ell\le c_0D$ spins has one-qubit fidelity at most $1/2+W^{-c}$ at most times in every sufficiently long window. Classical bits remain readable up to $\exp(\exp(c_3D\log D))$. A midpoint pulse can refocus a single spin, while the protocol for $\ell$ spins uses $2^\ell$ free periods.

## Additional chapters in the collected paper

In the [collected paper](mbl.pdf), the following chapters consider how permanent memory can be detected and when it can be proved.

- [**Chapter 7**](chapters/avalanche.tex) treats the Quantum Sun model. Under the coupling and conditional density bounds in Theorem 7.1, $2^{s/2}\alpha<1$ controls the [probability of a change in the exterior spins](../lean/Mbl/Sun/Avalanche.lean). If the fields are also uniformly bounded, the [infinite-temperature time averages of the autocorrelations](../lean/Mbl/Sun/AvalancheAtom.lean#L122) of all added spins almost surely have a common positive lower bound.
- [**Chapter 10**](chapters/records.tex) characterizes permanent memory $M_\infty$ at half filling through energy windows and eigenstate rank shifts. Theorems 10.1, 10.3 and 10.8 include the extraction of independent conserved signs when $M_\infty>0$.
- [**Appendix A**](chapters/windows.tex) compares local measurements in a central energy window with measurements in a product state.

## Lean formalization

All three conclusions of Theorem 1.1 have a complete Lean 4 proof in [`../lean/Mbl/Heisenberg/Theorem.lean`](../lean/Mbl/Heisenberg/Theorem.lean). You can read the statement directly in pure Mathlib in [`../lean/Mbl/Heisenberg/Statement.lean`](../lean/Mbl/Heisenberg/Statement.lean). See the [Lean README](../lean/README.md), [statement guide](../lean/STATEMENT.md) and [formalization index](../lean/formalization.yaml) for the full scope.

## Building the manuscripts

With Ruby, a full TeX Live installation, Poppler and qpdf installed, run `ruby build.rb` in this directory. The script compiles `mbl.tex` and all four standalone papers until references settle, checks for undefined or multiply-defined references, and replaces the PDFs only after all checks pass.
