# Lean 4 project for the SU(d) permutation chain manuscript

This Lean 4 project checks a large part of the manuscript *Superdiffusive colour transport with dynamical exponent 3/2 in the SU(d) permutation chain at infinite temperature, and integrable chains with non-Abelian symmetry that diffuse* ([PDF](../manuscript/su3-kpz.pdf), [source](../manuscript/su3-kpz.tex)). Its main subject is the infinite SU(d) permutation chain, whose sites carry the fundamental representation $\mathbb C^d$: for every $d\ge2$ and every nonzero traceless Hermitian one-site charge, it proves the uniform current bound, the first-moment floor and the three-halves transport exponents. In other words, the charge transferred through one bond has variance $t^{2/3+o(1)}$, the second spatial moment of the correlation grows as $t^{4/3+o(1)}$, and the diffusion constant is infinite. Beyond Part I, the project also proves the SU(d) mixture structure of the law of the transferred charge, the diffusive transfer variance of the singlet-projector chain and the diffusion constant $r+J^2/r$ of coherent exchange with random swaps. Finally, the conclusions of Part I are proved for every chain with a two-eigenvalue Lax family, which includes the SU(d) chains on the exterior powers of $\mathbb C^d$.

## What is checked

Every numbered statement of the manuscript is listed in [`formalization.yaml`](formalization.yaml), with its status and the Lean theorems that prove it; the meaning of each status is explained in the [repository README](../../../README.md#status-of-a-statement). In that file, as in this README and in the Lean docstrings, a statement is named by its LaTeX label, such as `thm:bond` or `sec:lax`, which can be found by searching `su3-kpz.tex` for `\label{thm:bond}`. Some labels also carry the prefix of the section they belong to, for example `kz:` for the section labelled `kz:sec`. To go from a printed number to the Lean names, the appendix table "Formal verification" of the PDF is the easiest route, since it lists every numbered statement by its number.

A statement with several parts, such as `lem:K` (i)–(iv), has one entry per part in the yaml, so the table below counts entries rather than statements.

| Part of the manuscript | Entries | proved | other route | partial | not formalized |
| --- | ---: | ---: | ---: | ---: | ---: |
| I. The SU(d) permutation chain | 139 | 105 | 8 | 24 | 2 |
| II. Integrable chains with non-Abelian symmetry | 127 | 18 | 2 | 14 | 93 |
| III. Other symmetry groups and site representations | 114 | 14 | 1 | 10 | 89 |

Only two entries of Part I are not formalized. One is part (iv) of `lem:charge-current`; the other is the external result `ext:BR` (cited result (6) of the manuscript), the continuity of the Baik–Rains and Tracy–Widom distributions, which are not defined in Lean. For this reason the formal version of `cor:no-BR` takes the two tail bounds of `lem:BR-tails` as hypotheses of that theorem. An entry marked partial proves some of the parts of a statement or a restricted form of it, as described in the yaml, and nothing is assumed as an axiom.

In its section "Assumptions and cited results", the manuscript lists the published theorems it cites. Of these, the Lean proof avoids the first three (the Lieb–Robinson bound, Nelson's theorem and direct integrals): it builds the unitary group on the Hilbert space from the exponential series on local operators, and then works with the unitary groups of the fibres. Cited result (4), Pieri's rule with the decomposition of $\mathrm{End}(\mathrm{Sym}^t\mathbb C^d)$, is proved in `Kpz/Inputs` in the form that the argument uses, as identities for the Casimir operator; the decompositions themselves are not stated. The same folder also proves the textbook theorems of Bochner and Lévy and the spectral theorem for unitary groups, with the help of Bochner's theorem for finite measures from [TauCeti](https://github.com/TauCetiProject/TauCeti) and the Stone reconstruction from [Physlib](https://github.com/leanprover-community/physlib). TauCeti also supplies the highest-weight theory of GL(n, ℂ), which the proof of the mixture structure (`Kpz.Mixture.exists_label`) uses.

For the three main theorems, there are also versions stated with finite matrices only, in files that import nothing but Mathlib, and [STATEMENT.md](STATEMENT.md) states them in words. As for the manuscript, its appendix table and margin marks are generated from `formalization.yaml` by `ruby manuscript_table.rb`, which needs only Ruby's standard library (with `--check`, it only reports whether the manuscript is up to date).

## Checking

To check the project, only [elan](https://github.com/leanprover/elan) has to be installed: this Lean version manager fetches the version pinned in `lean-toolchain` (4.36.0) on first use, and `git` and `curl` are needed as well. Then, in this folder:

```sh
lake exe cache get   # once: downloads the prebuilt Mathlib pinned in lake-manifest.json
./verify.sh
```

On its first run, `lake exe cache get` clones Mathlib, TauCeti, Physlib and their dependencies into `.lake/packages`, at the revisions pinned in [`lake-manifest.json`](lake-manifest.json), and downloads the compiled Mathlib. After that, the first `./verify.sh` compiles the project itself and the parts of TauCeti and Physlib that it uses. On a 12-core laptop, starting from a fresh clone, `lake exe cache get` took 2 minutes and the first `./verify.sh` about 20 minutes, and `.lake` then took up about 15 GB; later runs only rebuild what has changed. Without the cache step, Lake would also compile Mathlib from source, which takes hours more.

Three things happen in `verify.sh`. It first builds the library and the challenge statements (`lake build Kpz ComparatorChallenges`). Then [`Audit.lean`](Audit.lean) checks that every project declaration depends on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and that `Kpz.lean` imports every file under `Kpz/`. Finally, [`CheckChallenges.lean`](CheckChallenges.lean) compares the three Mathlib-only statements in `ComparatorChallenges/` with the theorems that the library proves. Because the challenge files are written in the Comparator format, their theorems are proved with `sorry`, and the build prints three warnings ``declaration uses `sorry` `` for them; these files are not part of the library, whose audit rejects any `sorry`. Besides these, the build prints about 2,500 other warnings, mostly about deprecated Mathlib names and linter suggestions, but only errors make `verify.sh` fail. A record of a run is kept in [`VERIFICATION.txt`](VERIFICATION.txt).

Since the project is checked only with the pinned versions of Mathlib, TauCeti and Physlib, `lake update`, which moves them, should not be run (TauCeti itself asks for the newest Mathlib). If the build starts compiling Mathlib files, the cache was not used; in that case, check that `lake --version` in this folder reports Lean 4.36.0, and run `lake exe cache get` again. While editing, a single module can be checked with `lake build Kpz.Singlet.Main` (for any module name), or with `lake env lean Kpz/Singlet/Main.lean` once its imports are built.

In `ComparatorChallenges/`, the `.json` files are configurations for [Comparator](https://github.com/leanprover/comparator), a tool that rechecks a statement and its proof in a sandbox; its README explains how to run it. Comparator works only on Linux, and `verify.sh` does not run it. Since they set `enable_nanoda` to `false`, Comparator would not also recheck the proofs with nanoda, an independent type checker.

## Directory map

| Directory | Content |
| --- | --- |
| `Kpz/` (root files) | Explicit constants (`Defs`), elementary estimates (`Asymp`, `Estimates`) and the main Part I theorems for the permutation chain (`Main`). |
| `Kpz/Inputs` | The inputs from representation theory and analysis, proved: endomorphisms of a symmetric power, Pieri's rule, Bochner's and Lévy's theorems, the spectral resolution. |
| `Kpz/Lax` | Lax operators with auxiliary space `Sym^s ℂ^d`, the one- and two-site formulas, coherent states and the reflection channel (sec:lax). |
| `Kpz/Setting` | The space `ℓ²(words)`, the infinite-volume dynamics of every Hermitian nearest-neighbour bond, its correlations and finite-volume dynamics (unchanged when a constant is added to the bond), and the permutation chain as the swap bond (sec:setting). |
| `Kpz/Fibre` | Translation fibres, the fibre dynamics, the spectral measures `I_k` and `S_k`, and the Ward identity. |
| `Kpz/Rows` | Transfer rows of a gate, the rows of the permutation chain, charge rows, absorption and localization (sec:rows). |
| `Kpz/Rows/Finite` | Finite channels with arbitrary gate subsets: interchange, Pieri sectors, hitting times. |
| `Kpz/CurrentBound` | The frame algebra, the block estimate, fresh registers and the one-row bound behind thm:current (sec:current). |
| `Kpz/LaxChain` | The abstract argument of Part I on the chain interface: current bound, floor, spreading, frequency and spatial moments; regular chains (bounded current moments, weakly continuous `I_k`). |
| `Kpz/ZeroMomentum` | The zero-wavevector inputs and the second moment from below (kz:sec). |
| `Kpz/Transport` | The transport theorems of the permutation chain (sec:spreading) and the relaxation clocks (sec:clocks), as instances of statements for every regular chain: spatial, frequency and current moments, logarithmic averages, cuts, time windows, clocks, the joint theorem. |
| `Kpz/Experiment` | Finite open chains, the two-measurement experiment (also for a general bond), domain walls, the law of the transferred charge, brickwork circuits of two-qubit fSim gates (sec:transfer-law, prop:fsim). |
| `Kpz/Mixture` | The SU(d) mixture structure of the transfer law, through the characters of the irreducible constituents (thm:mixture). |
| `Kpz/Rep` | Fixed vectors of a group acting by isometries, used instead of Haar averages: the projection onto the fixed vectors lies in the closed convex hull of every orbit and commutes with equivariant maps; a class function of a unitary representation as a positive combination of irreducible characters (proof of thm:mixture); every unitary matrix as exp(iH) with H Hermitian. |
| `Kpz/Headline` | The Mathlib-only statement `ThreeHalvesTransport` and its proof. |
| `Kpz/Singlet` | The singlet-projector chain (sec:singlet): the transfer variance (thm:singlet-bond), the hidden conserved density, the anchored generator and the Euler limit (sec:hidden), the height function, the tree geometry of the colour chain and the moments of its depth (sec:singlet-gauss). |
| `Kpz/Singlet/Gauss` | Steps towards thm:singlet-gauss: moments of every order of the depth (lem:walk (i)), the projection onto the endpoint geodesic (lem:projection), twists at one or two bonds (lem:twist), factorization of distant twists (lem:factorize), the central limit theorem for the colour chain (lem:markov-clt), the rate in lem:height (iii), and a Lieb–Robinson bound with the size of the core as a prefactor. |
| `Kpz/TraceState` | The normalized trace of a finite chain as a state on its matrix algebra: local operators, operator and Hilbert–Schmidt norms, characteristic-function estimates (lem:chf) and the block central limit theorem (lem:block-clt). |
| `Kpz/Noise` | Coherent exchange with random swaps and the other dissipative and classical dynamics (sec:noise). |
| `Kpz/LaxFamily` | Two-eigenvalue Lax families, the permutation and exterior-power families, their settings and rows, with absorption, reality, localization, the one-row bound and the bound for the localized vector for every family, the symmetries, charge independence, Ward identity and domain-wall response for every setting, the conclusions of Part I for every family and for the exterior-power chains with every nonzero charge, and the case a = d - 1 as the permutation chain (sec:groups-axioms, sec:wedge). |
| `ComparatorChallenges` | The three Mathlib-only statements with configurations for `leanprover/comparator`. |
