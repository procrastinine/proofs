# Rigorous results in many-body physics

This repository contains manuscripts with proofs about quantum and classical many-body systems, together with Lean 4 projects in which parts of these proofs are checked by computer. None of the manuscripts has been peer reviewed yet.

## Problems

Each problem has its own folder under `problems/`, with a short name: in su3-kpz, KPZ refers to the Kardar–Parisi–Zhang universality class, whose dynamical exponent 3/2 the manuscript proves for every SU(d), not only SU(3), while it leaves open whether the scaling function is the KPZ one; in pca-langevin, PCA stands for probabilistic cellular automata.

| Folder | Topic | Manuscript | Lean |
| --- | --- | --- | --- |
| [su3-kpz](problems/su3-kpz) | Transport at infinite temperature in the SU(d) permutation chain (for d = 2, the spin-1/2 Heisenberg chain), with dynamical exponent 3/2 | [Superdiffusive colour transport with dynamical exponent 3/2 in the SU(d) permutation chain at infinite temperature, and integrable chains with non-Abelian symmetry that diffuse](problems/su3-kpz/manuscript/su3-kpz.pdf) | [lean](problems/su3-kpz/lean/README.md) |
| [edge-spin-resonances](problems/edge-spin-resonances) | Resonant flips of the first spin of an open Ising chain with next-nearest-neighbour coupling | [Which couplings let the first Ising spin flip resonantly? Edge-spin resonances in the open Ising chain with next-nearest-neighbour coupling](problems/edge-spin-resonances/manuscript/edge-spin-resonances.pdf) | [lean](problems/edge-spin-resonances/lean/README.md) |
| [gacs-1d](problems/gacs-1d) | Toom's stability theorem for north-east-centre majority, proved in Lean; Gács's one-dimensional theorems, stated | none | [lean](problems/gacs-1d/lean/README.md) |
| [pca-langevin](problems/pca-langevin) | A memory protected by Toom's majority rule in Langevin oscillators and in open quantum systems | [Majority-vote memory at positive temperature: driven and time-independent, classical and quantum](problems/pca-langevin/manuscript/majority-vote-memory.pdf) | none (it uses gacs-1d) |
| [monitored-circuits](problems/monitored-circuits) | Monitored quantum circuits with long-range gates | [Long-range monitored circuits: the Sak criterion, minimum cuts and counterexamples](problems/monitored-circuits/manuscript/monitored-circuits.pdf) | none |
| [potts-quench](problems/potts-quench) | Relaxation after a weak thermal quench of the critical Ising and Potts chains | [Weak thermal quenches at one-dimensional quantum critical points: what is proved about relaxation rates and scaling dimensions](problems/potts-quench/manuscript/potts-quench.pdf) | none |
| [mbl-1d](problems/mbl-1d) | Level spacings in the Quantum Sun model of many-body localization | [The smallest level spacing in the Quantum Sun model](problems/mbl-1d/manuscript/quantum-sun-gaps.pdf) | none |

Inside a problem folder, there are at most two subfolders. Its manuscript is in `manuscript/`, as a LaTeX source file and the compiled PDF. When some of the proofs rely on computer-assisted checks, the scripts that carry them out are kept in the same folder, along with a `README.md` that explains how to run them; some manuscripts call these scripts "ancillary files", which is the name arXiv uses for files distributed with a paper. Where there is a Lean 4 project, it is in `lean/`, and besides the Lean sources you will find there

- a `README.md` on what the project proves, how it is organized and how to check it,
- a `STATEMENT.md` that explains the main definitions and theorems in words,
- a `formalization.yaml` that gives, for the statements of its source, their status and the Lean theorems behind them,
- and a `VERIFICATION.txt` with a record of a run of `verify.sh`.

Every manuscript has a section, with a title such as "Assumptions and cited inputs", that lists the published results it uses. Beyond these, only the potts-quench manuscript makes assumptions: some of its results depend on one of three hypotheses, which are stated in its section "Hypotheses", and its introduction marks each result accordingly.

## The Lean projects

Three of the problems have a Lean project, and their scope varies a lot.

- In **su3-kpz**, most of Part I of the manuscript is formalized. Its `formalization.yaml` has 139 entries for Part I, one for each numbered statement or, when a statement has several parts, for each part; of these, 105 are proved as written, 8 by another route and 24 in part. The project also covers the dissipative section and the singlet-projector chain of Part II and, from Part III, the conclusions of Part I for every chain with a two-eigenvalue Lax family, which include the exterior-power chains. In the manuscript's appendix "Formal verification", the table and the margin marks are generated from the project's `formalization.yaml`.
- **edge-spin-resonances** is devoted to Theorem A of its manuscript, the classical selection rule for edge-spin resonances, and proves all three of its parts: the selection rule with its lower bound, a witness at the bound, and the absence of resonances when the coupling ratio is irrational or has an even numerator.
- **gacs-1d** has no manuscript of its own. Its main result is Toom's stability theorem for the north-east-centre majority rule, proved on the square lattice and on the finite torus in the forms that the majority-vote manuscript (pca-langevin) uses, while Gács's one-dimensional theorems, after which the folder is named, are only stated.

No project assumes a statement as an axiom, and this is enforced: `verify.sh` fails if a proof uses `sorry` or any axiom beyond Lean's three standard ones.

### Status of a statement

To show how much of a source is covered, each `formalization.yaml` gives one of four statuses to the statements it lists: in su3-kpz, every numbered statement of the manuscript, part by part; in edge-spin-resonances, every numbered theorem, proposition, lemma and corollary; and in gacs-1d, the statements of the sources that the Lean files state or use. In the su3-kpz manuscript, the same statuses appear in the table of the appendix and as marks in the margin next to the statements.

| Status in `formalization.yaml` | In the su3-kpz table | Meaning |
| --- | --- | --- |
| `proved` | full | Proved as written, up to restatements that do not weaken it, such as explicit values for constants or several Lean theorems for one statement. Margin mark **Lean** when every part of a statement is proved. |
| `other-route` | route | The Lean development reaches the conclusion, or the use that the manuscript makes of the statement, through different objects. For example, su3-kpz builds the dynamics from the exponential series on local operators, so the statements about the closure of the Liouvillian are replaced by statements about the unitary group. A statement whose parts are all `other-route` or `not-formalized` gets no margin mark. |
| `partial` | part | Some parts of the statement, or a restricted form, are proved; the yaml note says what is missing. Margin mark **(Lean)** when some part of a statement is proved or partly proved, but not every part is proved. |
| `not-formalized` | — | Not formalized. |

### How the Lean code was written

The Lean code was written by AI coding agents. Lean checks every proof, but it cannot tell whether a Lean statement says what the manuscript says; that can only be judged by reading the statement. To make this reading easier, each project comes with a `STATEMENT.md` that explains its main Lean statements in words, and the three main theorems of su3-kpz are also written in files that import nothing but Mathlib, so that you can read them without the rest of the project.

## Checking the Lean proofs

To check a project, you only need [elan](https://github.com/leanprover/elan), the Lean version manager, which downloads the pinned Lean version (4.36.0) the first time it is used; `git` and `curl` are needed as well. Then run, in one of the `lean/` folders,

```sh
lake exe cache get   # once: downloads the prebuilt Mathlib
./verify.sh
```

Thanks to the first command, Mathlib does not have to be compiled. The second one builds the project and then checks which axioms every declaration depends on, failing if anything beyond Lean's three standard axioms appears. Although the three projects use the same Lean version and the same Mathlib commit, they are independent of each other, and each of them keeps its own copy of Mathlib in its `.lake` folder. Please do not run `lake update`, because it would move the pinned dependencies.

A first check takes some time and disk space:

| Project | Disk after the first build | First `./verify.sh` after `lake exe cache get` |
| --- | --- | --- |
| su3-kpz | about 15 GB | about 20 minutes on a 12-core laptop (it also compiles parts of the libraries [TauCeti](https://github.com/TauCetiProject/TauCeti) and [Physlib](https://github.com/leanprover-community/physlib)) |
| edge-spin-resonances | about 7 GB | a few minutes |
| gacs-1d | about 7 GB | a few minutes |

For su3-kpz, the three main statements are also written in the format of [Comparator](https://github.com/leanprover/comparator), a tool that rechecks a statement and its proof in a sandbox. Because Comparator needs Linux, `verify.sh` does not run it; instead, it compares the same statements with the proved theorems inside Lean.

## Running the computer-assisted checks

The scripts that come with the manuscripts are written in Python and need version 3.10 or later. Most of them use only the standard library; some need numpy, and two in edge-spin-resonances also need [python-flint](https://github.com/flintlib/python-flint), version 0.9, which provides the Arb library for ball arithmetic. A script is run from its `manuscript/` folder, for example as `python3 -I -B critical_check.py` in `problems/pca-langevin/manuscript`. The option `-I` runs Python in isolated mode, so that environment variables and the user's own site-packages cannot change what a script imports, and `-B` keeps it from writing `__pycache__` folders. Because of `-I`, packages installed with `pip install --user` are not found, so numpy and python-flint should be installed in a virtual environment or system-wide. What each script checks, what it needs and how to run it is explained in the `README.md` of that folder, and in more detail in the manuscript itself. For su3-kpz, no scripts are included: the numerical checks reported in its appendix "Numerical checks of algebraic identities" are not used by any proof.

## Compiling the manuscripts

Each manuscript is a single `.tex` file that compiles with `pdflatex` and the packages of a standard TeX Live installation. To settle the cross-references, `pdflatex` has to be run three times, or `latexmk -pdf` once.
