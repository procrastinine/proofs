# Spin memory and many-body localization in one dimension

[Collected paper](mbl.pdf) · [AC conductivity separation](ac-conductivity.pdf) · [Dephasing and qubit storage](dephasing.pdf) · [Rare-cut entanglement](rare-cuts.pdf) · [Subdiffusion (Lean-verified)](subdiffusion.pdf) · [Lean project](../lean/README.md)

An infinite spin-$\tfrac12$ Heisenberg chain with unit exchange and independent longitudinal fields uniform on $[-W,W]$ starts at infinite temperature with one spin polarized. Does that spin retain any polarization forever when $W$ is fixed before taking the infinite-volume limit? Permanent memory in this chain remains open, and the papers in this folder establish rigorous transport, absorption, dephasing and entanglement theorems directly from the microscopic Hamiltonian.

## Standalone papers

Each standalone PDF preserves the chapter, equation and theorem numbering of the [collected paper](mbl.pdf). Keep the PDFs in the same directory so cross-chapter links resolve into `mbl.pdf`.

| Paper | Main results | Lean status |
| --- | --- | --- |
| [**Many-spin resonances and AC conductivity**](ac-conductivity.pdf) (Chapter 8, [source](chapters/resonances.tex)) | In the infinite-volume random-field Heisenberg chain at large fixed $W$, the equilibrium current spectral weight on $[\nu-d,\nu+d]$ satisfies $S_J(I)\ge c_W d\,\nu^{2-\alpha}\log^2(1/\nu)$ with $\alpha=s/\log(2W)>0$, strictly exceeding the free-fermion (XX) Mott upper bound $C_W\nu^3\log^3(1/\nu)$ at low frequency without assuming MBL (Theorem 8.1). | Manuscript proof only |
| [**Microscopic dephasing and qubit storage**](dephasing.pdf) (Chapter 9, [source](chapters/dephasing.tex)) | Directly from the Heisenberg Hamiltonian: in the joint scaling limit $k=\log t/\log(2W)$ ($1\ll k\ll\log(2W)$, infinite volume first), exact leading entanglement growth $3k/5$ bits across a cut with $-\sqrt{8/(125\pi)}\sqrt{k}$ correction and Brownian-minimum Schmidt law, block thermalization for $\ell<(6/5)k$, and optimal passive storage rate $(\ell/k-1)_+$. At fixed large $W$, passive one-qubit storage on $\le c_0\log(2W)$ spins fails (fidelity $\le 1/2+W^{-c}$) in every long time window, while classical bits survive up to $\exp(\exp(cD\log D))$ and a midpoint spin echo recovers the qubit (Theorems 9.1, 9.6, 9.11, 9.12). | Manuscript proof only |
| [**High entanglement at rare cuts**](rare-cuts.pdf) (Chapter 6, [source](chapters/boundary.tex)) | For random-field XXZ and Heisenberg chains at every fixed $W>0$ and any bounded i.i.d.\ field law, almost surely every large $N$-site box has at least $N^{1-\varepsilon}$ cuts where all but an $\exp(-N^{1-\varepsilon})$ fraction of any eigenbasis has min-entropy at least $c\log\log N$, ruling out uniform area laws and fixed-bond-dimension MPS approximations globally (Theorems 1.3 and 6.5). | Partially formalized in Lean |
| [**Subdiffusive transport and slow relaxation**](subdiffusion.pdf) (Chapters 1–5, [source](subdiffusion.tex)) | At large fixed $W$ with $\zeta=\exp(-c\log W\log\log W)$: spin second moment $m_2(t)\le C_W(1+\lvert t\rvert)^\zeta$, domain-wall transfer tail $\le 2e^{-u}$ beyond $K(1+\lvert t\rvert)^\zeta$, and finite-$\beta$ connected autocorrelation lower bound $\ge B T^{-\zeta}$ (Theorem 1.1). Also includes the tightness-versus-escape dichotomy (Chapters 2–3). | **Verified in Lean 4** ([statement](../lean/Mbl/Heisenberg/Statement.lean), [proof](../lean/Mbl/Heisenberg/Theorem.lean)) |

## Additional chapters in the collected paper

The [collected paper](mbl.pdf) also includes:

- **Chapter 7** ([avalanche.tex](chapters/avalanche.tex)): permanent tracial spin memory in the Quantum Sun model whenever $2^{s/2}\alpha<1$ (Theorem 7.1, verified in [Mbl/Sun/Avalanche.lean](../lean/Mbl/Sun/Avalanche.lean)).
- **Chapter 10** ([records.tex](chapters/records.tex)): energy-window and eigenstate rank-shift characterizations of permanent memory $M_\infty$ at half filling (Theorems 10.1, 10.3 and 10.8), including extraction of independent conserved signs when $M_\infty>0$.
- **Appendix A** ([windows.tex](chapters/windows.tex)): comparison between local measurements in a central energy window and in a product state.

## Lean formalization

All three conclusions of Theorem 1.1 have a complete Lean 4 proof in [`../lean/Mbl/Heisenberg/Theorem.lean`](../lean/Mbl/Heisenberg/Theorem.lean). You can read the statement directly in pure Mathlib in [`../lean/Mbl/Heisenberg/Statement.lean`](../lean/Mbl/Heisenberg/Statement.lean). See the [Lean README](../lean/README.md), [statement guide](../lean/STATEMENT.md) and [formalization index](../lean/formalization.yaml) for the full scope.

## Building the manuscripts

With Ruby, a full TeX Live installation, Poppler and qpdf installed, run `ruby build.rb` in this directory. The script compiles `mbl.tex` and all four standalone papers until references settle, checks for undefined or multiply-defined references, and replaces the PDFs only after all checks pass.
