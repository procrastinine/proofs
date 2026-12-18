# Spin memory and many-body localization in one dimension

[Main paper](../manuscript/mbl.pdf) · [Guide to the proofs in Lean](STATEMENT.md) · [Statement index](formalization.yaml)

## Theorem 1.1 in Lean

How far can an initially polarized spin spread in a disordered Heisenberg chain? At sufficiently strong fixed disorder, [Theorem 1.1](../manuscript/mbl.pdf#page=4) rules out ordinary spin diffusion. It also bounds the number of spins transferred across a domain wall and gives a lower bound on memory at each finite inverse temperature. The lower bound decreases with time, so permanent memory remains open.

For the exact claim, start with [Statement.lean](Mbl/Heisenberg/Statement.lean). It imports only Mathlib and defines the Hamiltonian and all three measurements in terms of finite matrices and their limits. The proof of [`Mbl.Heisenberg.heisenberg_subdiffusion`](Mbl/Heisenberg/Theorem.lean) derives the bounds from the independent uniform fields and unit exchange. The [guide](STATEMENT.md#theorem-11-in-the-heisenberg-chain) explains how the proof handles long intervals, and [Corollaries.lean](Mbl/Heisenberg/Corollaries.lean) gives the implications for diffusion and late-time relaxation.

For the connection to permanent memory, [SpinMemory.lean](Mbl/Heisenberg/Interpretation/SpinMemory.lean) shows that the infinite-temperature memory converges to its infimum over positive averaging times. You can also start from [an arbitrary initial state](STATEMENT.md#transfer-for-other-initial-states) and bound the change between two measurements of the spin count across a cut.

## Other results

To see what would suffice for a permanent record, measure the change in the number of up spins on one side of a bond. The assumptions vary among the following results.

* At a fixed time scale a probability strictly above one half gives a [quantitative spin bound](Mbl/Retention/Spin.lean) from joint measurement data. Along arbitrarily long windows [any fixed positive fraction suffices](Mbl/Counting/TwistLaw.lean) given the rotation comparison, convergence and joint laws.
* For discrete charge measurements the [one-count equivalence](Mbl/Counting/QuasimodeLattice.lean) assumes weak convergence of transfer and the tightness or escape alternative. The [energy argument](Mbl/Counting/EnergySchmidtLimit.lean) uses Schmidt weights without requiring a conserved spin component.
* For the [rare cuts](../manuscript/mbl.pdf#page=113), Lean verifies the [independent interval count](Mbl/Counting/RarePattern.lean), the [power estimate from the comparison hypotheses](Mbl/Counting/PowerDecayUniform.lean) and the [exceptional fraction from local observations](Mbl/Counting/MultipleCuts.lean). The physical locality estimates and central energy window argument are incomplete in Lean.
* The [search for long intervals](Mbl/Intervals/Search.lean) and the [bound for a charge measurement](Mbl/Counting/Intervals.lean) allow a range that grows with time. These more general theorems take local tests and charge approximations as inputs. The [bulk response](Mbl/Transport/Bulk.lean) and [local spectrum](Mbl/Limits/LocalSpectrumRandom.lean) results also have hypotheses beyond those checked for Theorem 1.1.
* For a finite bath with the couplings and conditional field densities of the [Quantum Sun model](../manuscript/mbl.pdf#page=139), Lean bounds the [probability of a change in the exterior spins](Mbl/Sun/Avalanche.lean). When the fields are also uniformly bounded, Lean proves [positive memory for all added spins](Mbl/Sun/AvalancheAtom.lean#L122). The effective couplings of a growing thermal region in the Heisenberg chain remain unknown.

For the assumptions in each proof, see the [statement guide](STATEMENT.md) and the [guide to additional spectral results and special cases](SUPPLEMENT.md). The [index](formalization.yaml) distinguishes the numbered results of the collected paper from those of the companion work *Spectral questions and special cases*.

## Checking the proofs

With [elan](https://github.com/leanprover/elan) installed, run these commands in this folder. The first downloads precompiled dependencies for a fresh copy. The [Lean toolchain](lean-toolchain) and [Mathlib revision](lakefile.toml) are pinned.

```sh
lake exe cache get
./verify.sh heisenberg
```

This builds Theorem 1.1, checks its type and axioms, then exports the proof and its dependencies for replay by the Lean kernel. Replay uses a temporary file of about half a gigabyte. For just the build, run `lake build Mbl.Heisenberg.Theorem`.

To check the entire project, including the corollaries, run `./verify.sh` without arguments. It builds [Mbl.lean](Mbl.lean) and runs [Audit.lean](Audit.lean). The audit requires every source module under `Mbl/` to be imported and rejects any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. The [recorded output](VERIFICATION.txt) includes auxiliary lemmas.
