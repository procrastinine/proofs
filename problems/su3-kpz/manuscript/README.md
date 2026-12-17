# Superdiffusion in rational spin chains

[Reading guide](papers/reading-guide.pdf) · [All papers in one PDF](su3-kpz.pdf) · [Formal verification](papers/verification.pdf) · [Lean project](../lean/README.md)

A small excess of spin in the isotropic Heisenberg chain spreads over a distance of order $t^{2/3}$. Other magnets share this exponent. Which conservation law explains it, and how much of the fluctuating spin field does it determine?

The [first three pages of the guide](papers/reading-guide.pdf) give the main answers, a map of the papers and suggested starting points. The guide continues with the comparison to earlier work, open questions and assumptions in Sections 99–101. You can also choose a paper below. Its first page describes the observable, the physical setting and the other results used in the proof.

## Which conservation laws determine the exponent?

| Paper | Question | Sections |
| --- | --- | --- |
| [1. The Yangian criterion for spin superdiffusion](papers/01-yangian.pdf) | How does a two-site commutator give $z=3/2$ at finite temperature? When can a static covariance vanish? | 1–14 |
| [2. When integrable spins diffuse](papers/02-exceptions.pdf) | What distinguishes three spin-one bonds? What does the dispersion near zero momentum predict? Which noisy models give diffusion? | 16–18, 21–24, D |
| [3. Spin and charge in Hubbard and supersymmetric chains](papers/03-electrons.pdf) | How can a local correction to the Yangian restore the argument? What can equilibrium Bethe equations tell us in continuum theories? | 15, 25–27 |
| [4. How a magnetic field restores ballistic transport](papers/04-magnetic-field.pdf) | How do a weak field and a thermal cancellation compete? | 19–20, 48–50, 58–61, E |

## Which features of the spin pulse are universal?

| Paper | Question | Sections |
| --- | --- | --- |
| [5. From quantum exchange to a limiting spin profile](papers/05-colour-profile.pdf) | Does the rescaled two-point function converge at each fixed $d$, including its curvature at zero? | 28–40 |
| [6. The spin field of quantum and classical chains](papers/06-spin-field.pdf) | What is the joint law of the field and the spin transferred through a cut? | 41–47 |
| [7. Spin transport in a polarized chain](papers/07-polarization.pdf) | When does a spin inside a partially occupied block reduce to a chain with fewer colours? | 51–57 |
| [8. Susceptibility and the width of a spin pulse](papers/08-temperature.pdf) | How does susceptibility set the width, and how long must a cold chain take to reach it? | 62–63 |

## How can one distinguish the limiting fields?

A measurement of the **joint field** rules out a countable sum of independent stationary KPZ modes for all $d\ge2$ in the exchange problem. The **two-point function** alone poses a different question. For unpolarized exchange the proof in Paper 12 applies at every fixed $d\ge10^{200}$. The unpolarized cases $d=2,3,4$ remain open. The separate result for two unequally occupied doublets uses a polarized state.

| Paper | Question | Sections |
| --- | --- | --- |
| [9. Random matrices and colour transport](papers/09-random-matrices.pdf) | How does the number of colours affect the matrix evolution? | 64–75 |
| [10. Fluctuations of matrix growth and the spin response](papers/10-fluctuations.pdf) | Which component of the covariance is the same in every dimension? | 76–83 |
| [11. Spin fluctuations beyond stationary KPZ](papers/11-kpz-field.pdf) | What do two block measurements tell us about independent KPZ modes? What can rotated spin probes exclude? | 84–86 |
| [12. A two-point test for the stationary KPZ profile](papers/12-kpz-profile.pdf) | When can the pulse shape alone distinguish the two laws for every fitted width? | 87–94 |
| [13. Equations for the spin pulse](papers/13-evolution.pdf) | Which equations govern the many-colour limit, the finite-colour correction and physical time? | 95–98 |

Two companions give [bounds from a single sequence of auxiliary spins](papers/auxiliary-spins.pdf) (Appendices A–C) and the [index of formal proofs](papers/verification.pdf) (Appendix F). The latter distinguishes the analytic claims from the precise statements proved in Lean. In particular the formal two-point comparison uses $d\ge10^{250}$.

## Following a reference

The papers and the [collected edition](su3-kpz.pdf) have the same section, equation and theorem numbers. Each paper has its own page numbers, contents and references. To use links between papers, keep the PDFs from [papers](papers/) together in a PDF reader that supports local document links. For a browser or a reader that blocks these links, the collected edition has internal links throughout.

## Typesetting

All the proofs are in [su3-kpz.tex](su3-kpz.tex). The LaTeX files in [papers/](papers/) contain the introductions, the reading guide and the shared formatting. Each introduction specifies which sections to take from the collected text. For verification marks and the appendix, the [catalog](../lean/formalization.yaml) is authoritative. After editing an entry, run `ruby ../lean/manuscript_table.rb` to regenerate the corresponding LaTeX.

To compile the collected edition, run `latexmk -pdf su3-kpz.tex` in this directory. For the separate papers run `uv run --no-project papers/build.py` with TeX Live installed. The [build script](papers/build.py) combines each introduction with its sections, compares the numbering with the collected edition and checks the destinations of the links before replacing the PDFs. You can check the existing links separately with `uv run --no-project papers/build.py --check`.
