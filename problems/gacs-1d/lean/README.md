# Gacs: Toom's theorem for north-east-centre majority, proved; Gács's 1D theorems, stated

This Lean 4 project, built on Mathlib, proves Toom's stability theorem for NEC (north-east-centre) majority on `ℤ²` under product-bounded noise: every site is wrong with probability at most `4ε` when `ε < 1/(2·26⁸)` (`toom_nec_productBounded_explicit`; `toom_nec_productBounded` is the form with unnamed constants). This bound is also proved for a random field that is dominated off a product-bounded set and, with an error term exponentially small in `m`, on the finite torus `(ℤ/m)²` (`toom_nec_torus_defects_dominated`). These are the forms of Toom's theorem that the majority-vote manuscript ([`../../pca-langevin/manuscript`](../../pca-langevin/manuscript)) uses. In addition, the project proves bridging lemmas between the noise models of Gács and of Toom, as well as the sparsity lemma of Gács's 1986 paper under the product bound. Gács's one-dimensional non-ergodicity theorem, the positive rates conjecture and Gács's 1986 theorem, after which the folder is named, are written as propositions (`def … : Prop`) but are not proved.

Every definition and theorem is explained in plain terms in `STATEMENT.md`, which also gives the source of each and the discrepancies found between the two arXiv versions of Gács's paper. For every statement of the sources that the Lean files state or use, `formalization.yaml` records the status, together with the main declarations, their axioms and the differences from the sources; the status words are explained in the [repository README](../../../README.md#status-of-a-statement).

## Running the check

To check the project, only [elan](https://github.com/leanprover/elan) has to be installed: this Lean version manager fetches the version pinned in `lean-toolchain` (4.36.0) on first use, and `git` and `curl` are needed as well. Then, in this folder:

```sh
lake exe cache get   # once: downloads the prebuilt Mathlib pinned in lake-manifest.json
./verify.sh
```

On its first run, `lake exe cache get` clones Mathlib and its dependencies into `.lake/packages` and then downloads the compiled Mathlib, about 7 GB in total, after which the project itself builds in a few minutes on a laptop. Without the cache step, Lake would compile Mathlib from source, which takes hours.

Inside `verify.sh`, `lake build` first compiles the `Gacs` library, and `lake env lean Audit.lean` then runs an audit. This audit prints the axioms of the proved lemmas and of the stated propositions and walks every declaration in every `Gacs` module; it fails if any axiom other than `propext`, `Classical.choice` and `Quot.sound` appears (so `sorry` and `native_decide` are rejected), or if a file under `Gacs/` is missing from `Gacs.lean`. A record of a run is kept in `VERIFICATION.txt`.

Since the project is checked only with the pinned versions of Mathlib and its dependencies, `lake update`, which moves them, should not be run. If the build starts compiling Mathlib files, the cache was not used; in that case, check that `lake --version` in this folder reports Lean 4.36.0, and run `lake exe cache get` again. While editing, a single module can be checked with `lake env lean Gacs/<Module>.lean`, once its imports are built (for example with `lake build Gacs.Noise`).

## Files

| File | Content |
|---|---|
| `Gacs/CA.lean` | Histories, steps, violation sets; radius-1 rules on `ℤ`; NEC majority |
| `Gacs/Gauge.lean` | π-gauge lemma |
| `Gacs/Monotone.lean` | `lowHistory` and pointwise domination |
| `Gacs/Noise.lean` | `ProductBounded`, `past`, `GacsPerturbation` (v2), `GacsPerturbationV1` |
| `Gacs/ProductBound.lean` | `GacsPerturbation → ProductBounded`, same-time bound, v1 → v2 |
| `Gacs/Bridge.lean` | Measure forms of the gauge and domination lemmas |
| `Gacs/Converse.lean` | Counterexample: `ProductBounded` does not imply `GacsPerturbation` |
| `Gacs/Sparse.lean` | Gács 1986 Section 4: windows, `Sparse`, tiles, (S1)–(S3); the lemma "Two disjoint bad tiles" (`la:lem:twotiles` in the majority-vote manuscript) |
| `Gacs/SparseProb.lean` | Witness families and the sparsity bound under the product bound |
| `Gacs/Statements.lean` | `Remembers`, `GacsTheorem`, `StableTrajectory`, `Gacs1986Theorem`, PCA, `PositiveRatesConjecture`, `ToomNECProductBounded` |
| `Gacs/ToomWalk.lean` | Walk graph on updates, `Web`, closed tours, candidate sets `Cand` and their count |
| `Gacs/ToomTree.lean` | Three connected terminals span a centre and three legs of distinct clusters (`exists_Y`) |
| `Gacs/ToomDet.lean` | Excuses, clusters, cause graph, explanations; `exists_noise_set` |
| `Gacs/Toom.lean` | Excuses for NEC majority, the Peierls sum, `toom_nec_productBounded` and the flipped versions |
| `Gacs/ToomDomination.lean` | `toom_nec_defects_dominated`: a field that is written good off a product-bounded thermal set wherever two inputs are good has defect probability `≤ 4ε` |
| `Gacs/ToomTorus.lean` | Toom's theorem on the torus `(ℤ/m)²`: lifting, explanations with spread, the block separator, `toom_nec_torus_defects_dominated` and its corollaries |
| `formalization.yaml` | Status of every statement of the sources, in the [Mathlib Initiative `formalization.yaml` format](https://github.com/mathlib-initiative/formalization.yaml) |
| `Audit.lean`, `verify.sh` | Axiom audit and the one-command check |
