# EdgeSpin: Lean proof of the selection rule for edge-spin resonances

This Lean 4 project, built on Mathlib, proves Theorem A of the manuscript ([PDF](../manuscript/edge-spin-resonances.pdf)), "Selection rule and order", which is stated in the section "Setting and results" under the LaTeX label `thm:classical` and proved in the section "The classical selection rule and the order". Its Lean development is organized around three statements, which correspond to the three parts of the theorem:

- (A1) the selection rule and lower bound, `selection_and_lower_bound`, is Theorem A(b) with the buffer condition placed on the set of flipped sites;
- (A2) the witness at the bound, `existence_at_bound`, is Theorem A(c);
- (A3) the irrational and zero cases, `no_degeneracy_irrational_or_zero`, are Theorem A(a) for an irrational ratio or `J₂ = 0`.

In addition, parts (a)–(c) of Theorem A are proved exactly as the manuscript states them (`parity_selection`, `no_degeneracy_irrational_or_even`, `order_bound`, `witness_induced_path`). Each definition and theorem is explained in plain terms in `STATEMENT.md`. For every numbered theorem, proposition, lemma and corollary of the manuscript, `formalization.yaml` records the status, together with the main declarations, their axioms and the differences from the manuscript; the status words are explained in the [repository README](../../../README.md#status-of-a-statement). Statements are named there by their LaTeX labels, such as `thm:classical`, which can be found by searching `../manuscript/edge-spin-resonances.tex` for `\label{thm:classical}`.

## Running the check

To check the project, only [elan](https://github.com/leanprover/elan) has to be installed: this Lean version manager fetches the version pinned in `lean-toolchain` (4.36.0) on first use, and `git` and `curl` are needed as well. Then, in this folder:

```sh
lake exe cache get   # once: downloads the prebuilt Mathlib pinned in lake-manifest.json
./verify.sh
```

On its first run, `lake exe cache get` clones Mathlib and its dependencies into `.lake/packages` and then downloads the compiled Mathlib, about 7 GB in total, after which the project itself builds in a few minutes on a laptop. Without the cache step, Lake would compile Mathlib from source, which takes hours.

Inside `verify.sh`, `lake build` first compiles the `EdgeSpin` library, and `lake env lean Audit.lean` then runs an audit. This audit prints the axioms of the main theorems and walks every declaration in every `EdgeSpin` module; it fails if any axiom other than `propext`, `Classical.choice` and `Quot.sound` appears (so `sorry` and `native_decide` are rejected), or if a file under `EdgeSpin/` is missing from `EdgeSpin.lean`. A record of a run is kept in `VERIFICATION.txt`.

Since the project is checked only with the pinned versions of Mathlib and its dependencies, `lake update`, which moves them, should not be run. If the build starts compiling Mathlib files, the cache was not used; in that case, check that `lake --version` in this folder reports Lean 4.36.0, and run `lake exe cache get` again. While editing, a single module can be checked with `lake env lean EdgeSpin/<Module>.lean`, once its imports are built (for example with `lake build EdgeSpin.CutBound`).

## Files

| File | Content |
|---|---|
| `EdgeSpin/Defs.lean` | All definitions used in the theorem statements |
| `EdgeSpin/BondChange.lean` | Bond-change identity, parity of `Δn₁`, `|Δn_d| ≤ C_d` (the number of cut bonds of range `d`), reduced-ratio arithmetic |
| `EdgeSpin/CutBound.lean` | `C₂ ≤ n`, `C₁ + C₂ ≤ 2n` for connected processes |
| `EdgeSpin/LowerBound.lean` | (A1) `selection_and_lower_bound`, (A3) `no_degeneracy_irrational_or_zero`, Theorem A(a) `parity_selection`, `no_degeneracy_irrational_or_even` |
| `EdgeSpin/Witness.lean`, `EdgeSpin/WitnessChain.lean` | The block word, its bond changes, and the choice of blocks |
| `EdgeSpin/Main.lean` | (A2) `existence_at_bound`, Theorem A(b) `order_bound`, A(c) `witness_induced_path`, `least_degree`, `resonance_iff_odd`, `K_eq_ceil` |
| `formalization.yaml` | Status of every numbered statement of the manuscript, in the [Mathlib Initiative `formalization.yaml` format](https://github.com/mathlib-initiative/formalization.yaml) |
| `Audit.lean`, `verify.sh` | Axiom audit and the one-command check |
