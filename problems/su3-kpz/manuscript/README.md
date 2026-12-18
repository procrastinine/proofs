# Superdiffusion in rational spin chains

**[One-page overview](papers/00-overview.pdf)** · [Collected edition](su3-kpz.pdf) · [Background, methods and Lean proofs](papers/reference.pdf) · [Lean project](../lean/README.md)

## A general Yangian theorem

How far does a small excess of spin spread in time $t$? A conservation law for ordered pairs of spins gives a length $t^{2/3+o(1)}$, or dynamical exponent $z=3/2$. For an invariant nearest-neighbour bond on identical irreducible spins with compact simple symmetry, a calculation on two sites decides whether the law applies. When it does, the exponent holds at zero field for every finite inverse temperature $\beta$, including infinite temperature ($\beta=0$). For finite-range interactions conserving the same pairs, at most one $\beta$ can be exceptional.

**[01 · Which models pass the Yangian test?](papers/01-yangian.pdf)** Every SU($d$) permutation chain passes, including the spin-½ Heisenberg chain at $d=2$. Other examples include the higher-spin Takhtajan–Babujian chains, rational orthogonal and symplectic vector chains and chains with exceptional symmetry. The [model guide](su3-kpz.pdf#page=2) also explains why three integrable spin-one interactions can give different transport laws.

**[Random swaps restore diffusion](su3-kpz.pdf#page=298)** even though they conserve every colour charge. At infinite temperature, adding swaps at any fixed rate $r>0$ to permutation exchange of strength $J$ changes the long-time exponent from $3/2$ to $2$. The pulse becomes Gaussian with diffusion constant $D=r+J^2/r$.

For spin-½ XXZ, $\Delta=1$ gives Heisenberg. Just above $\Delta=1$, [Appendix D](su3-kpz.pdf#page=1397) gives infinite-temperature lower bounds on the integrated second moment up to times of order $(\Delta-1)^{-3/2}$. The asymptotic diffusion coefficient at fixed $\Delta>1$ remains open here.

## SU($d$) exchange, from pulse shape to polarization

In a permutation chain, each site has $d$ possible colours and neighbouring sites exchange them. More generally, the spin at each site can be labelled by a diagram of boxes. One box gives the permutation chain. For SU(2), a row of $2S$ boxes gives spin $S$. The profile theorem allows any number of equal-length rows from one to $d-1$. This is what *rectangular representation* means.

| Paper | Main result | Sections |
| --- | --- | --- |
| [02 · What shape does an SU(d) pulse take?](papers/02-sud-profile.pdf) | At fixed $d$ the limiting shape is common to these spins with rational exchange. Equilibrium susceptibility sets the width at each temperature. | 28–47, 62–63 |
| [03 · Does SU(d) spin transport follow KPZ?](papers/03-sud-kpz.pdf) | Two block measurements distinguish the fluctuations from sums of independent stationary Kardar–Parisi–Zhang (KPZ) modes at every $d\ge2$. For $d\ge10^{200}$ the pulse shape alone excludes even mixtures of centred KPZ curves. | 84–94 |
| [04 · A nonlocal law for SU(d) spin transport](papers/04-sud-evolution.pdf) | At fixed $d$ even perfect knowledge of the initial spin along one axis misses part of the transfer. In the many-colour limit a linear dispersive equation predicts the whole pulse. | 95–98, 64–83 |
| [05 · Magnetic fields in rational spin chains](papers/05-sud-field.pdf) | A weak field restores ballistic transport along the field. In the SU($d$) permutation chain two equally occupied colours can still exchange spin on the $t^{2/3}$ scale. The weak-field lower bound extends to other symmetry groups. | 19–20, 48–61, E |

**[What the 46-qubit experiment tests](papers/02-sud-profile.pdf#page=2)** compares spin exchange with [measurements by Google Quantum AI and collaborators](https://arxiv.org/pdf/2306.09333#page=5). The variance of spin crossing one bond grew consistently with $t^{2/3}$. As the initial imbalance decreased, the skewness approached zero, as expected from reflection symmetry. Stationary KPZ gives the same exponent and a skewed transfer law.

The unpolarized pulse shape at $d=2,3,4$ is a separate question. [Simulations in Section 93](su3-kpz.pdf#page=1203) compare transfers at **two** bonds and suggest small differences from KPZ even after fitting the width. The limiting differences remain conjectural. The [two-bond data](colour_circuit.csv) and [one-bond kurtosis](colour_kurtosis.csv) include sampling errors.

**[What a second spin direction reveals](su3-kpz.pdf#page=1247)** is a physical test of the evolution law in Paper 04. In the Heisenberg chain, prepare weak spin pulses along $x$ and $y$ on two disjoint intervals and measure $z$-spin later. Exchanging the two axes reverses the part of the signal proportional to both pulse strengths.

## A corrected Yangian charge for electrons

**[06 · A Yangian charge for the Hubbard chain](papers/06-hubbard.pdf)** adds a local spin current to the ordered pairs to account for electron hopping. For every nonzero interaction and finite inverse temperature we obtain $z=3/2$ for spin at zero field and charge at half filling. In the supersymmetric $t$–$J$ chain, spin superdiffusion coexists with ballistic particle transport. The proofs are in Sections 15 and 25–27.

## Finding a proof

For a browser, open the [collected edition](su3-kpz.pdf). The first bookmark, **Main results and Lean proofs**, groups the results in the order of the six papers. The rest of the bookmarks follow the proofs in section order. From any proof the footer takes you back to the overview, the models or the experimental comparison. To follow links between separate papers, keep the PDFs together in a reader that supports local links.

The section, equation and theorem numbers agree across editions. Paper 01 contains Sections 1–14, 16–18, 21–24 and Appendix D. The [reference volume](papers/reference.pdf) contains the discussion and assumptions in Sections 99–101, the auxiliary-spin methods in Appendices A–C and the [Lean index in Appendix F](su3-kpz.pdf#page=1407).

The [overview](papers/00-overview.pdf) links the main results to their Lean sources. The [theorem guide](../lean/CORE.md) explains the scope of each formal proof. For example, the formal two-point comparison tests a single stationary reference curve at every width for $d\ge10^{250}$.

## Building the PDFs

The proofs are in [su3-kpz.tex](su3-kpz.tex). Each [paper introduction](papers/) names the sections to include and groups them for its contents page. The [catalogue](../lean/formalization.yaml) determines the verification marks and the statement index. After editing an entry, run `ruby ../lean/manuscript_table.rb` to regenerate those parts of the manuscript.

With TeX Live and `uv` installed, run these commands from this directory.

```sh
latexmk -pdf su3-kpz.tex
uv run --no-project papers/build.py
uv run --no-project papers/build.py --check
```

The [build script](papers/build.py) compares the paper numbering with the collected edition before replacing the PDFs. The last command checks the opening pages, bookmarks and links in the existing PDFs without rebuilding them.
