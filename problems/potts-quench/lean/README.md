# The critical Potts chain and quench response in Lean

Each colouring of a ring indexes a row and a column of its Potts Hamiltonian. From this finite matrix, Lean gives the first correction to the ground energy and the first gap at three and four colours. For three colours the proofs also determine the limiting multiplicities and the linear spin response after a magnetic field is switched off.

- To see what a statement means, read the [definitions](Quench/Headline/Defs.lean) and [main theorems](Quench/Headline/Main.lean). For instance, the [gap](ComparatorChallenges/Gap.lean) is defined using the two smallest distinct eigenvalues and the [quench](ComparatorChallenges/JointQuench.lean) uses a derivative of an actual Gibbs measurement.
- To follow the reasoning, start with the [spectrum and spin response of a three-state ring](../manuscript/critical-potts.pdf#nameddest=study.critical-potts) or the [guide to the proofs](STATEMENT.md). The [companion paper](../manuscript/conformal-potts.pdf) treats the correlation functions and explains how [changing the thermal preparation](../manuscript/conformal-potts.pdf#nameddest=study.potts-thermal) affects the signal. The [guide to finite fields and pulses](guide/protocols.md) gives the hypotheses for other experiments.
- To check the scope of a proof, use the [alignment with the chapters](formalization.yaml). It records the exact Lean names and any restrictions. [Verification](#checking-the-proofs) checks the alignment against the compiled library and compares the independent statements with their solutions.

## How the results fit together

| Physical question | Guide to the proof | Scope |
| --- | --- | --- |
| What follows from the three-state Hamiltonian? | [Spectrum](guide/chain.md) · [Spin response](guide/spin.md) | Ground energy correction, first doublet, next distinct level, scaled spin weights, state revivals and response on long rings and the line |
| Which arguments extend to other numbers of colours? | [Rings](guide/rings.md) · [Four colours](guide/bethe.md) · [Networks](guide/networks.md) | Ground energy and first gap for four colours, twisted energies and finite-graph comparisons for every integer \(q\ge2\) |
| Which conformal data are fixed? | [Characters](guide/chain.md#resolving-the-next-excitation-and-the-rest-of-the-spectrum) · [Fields](guide/fields.md) | Limiting levels from the matrices. Further results about local fields take explicit correlation or algebraic data as hypotheses |
| How does the thermal spin response use a classical cylinder? | [Spin response](guide/spin.md) · [Transfer estimates](Quench/Classical.lean) | The three-colour chain calculation uses estimates on long cylinders. For the square-lattice spin laws and boundary arguments, see [Chapter C](../manuscript/conformal-potts.pdf#nameddest=study.classical-potts) and [Chapter Dom](../manuscript/conformal-potts.pdf#nameddest=study.domains). |
| When is the quench universal? | [Linear response](guide/linear.md) · [Thermal times](guide/thermal.md) · [Finite fields](guide/protocols.md) | Criteria in terms of equilibrium spectra, correlations and bounds on the perturbations |
| What do measurements determine? | [Local experiments](guide/measurements.md) · [Spin pairs](guide/fields.md#can-spin-measurements-determine-the-energy-scale) | Tests for equality of signals, identification of a preparation and extraction of an energy scale |

## Checking the proofs

With [elan](https://github.com/leanprover/elan), Git, Ruby and curl installed, run these commands from this directory.

```sh
lake exe cache get
./verify.sh
```

The first command downloads compiled dependencies. Lean is pinned to version 4.36.0 and Mathlib to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. To reproduce the build, keep the versions in the manifest.

The script builds [Quench.lean](Quench.lean) and the independent statements. [Audit.lean](Audit.lean) checks that every source file under `Quench/` is imported and checks the dependencies of every declaration there. It rejects axioms beyond propositional extensionality, classical choice and quotient soundness.

### Independent statements

Each question is paired with a [Comparator](https://github.com/leanprover/comparator) configuration. The question files use `sorry` in the theorem bodies, so the separate build of the questions emits warnings. These files are outside the proof library. [CheckChallenges.lean](CheckChallenges.lean) loads each question independently and compares definitions and theorem types with the library. It checks that these statements use only the listed definitions and external declarations, and checks the solution's axioms. It also requires a question for every public theorem in the main statement file. This comparison runs locally in Lean. It does not perform a sandboxed Comparator replay.

The question files and their configurations are generated from [the Hamiltonian definitions](Quench/Headline/Defs.lean) and [the theorems](Quench/Headline/Main.lean). If a public definition or theorem changes, run `ruby challenges.rb` to update the questions. Lean independently compares the elaborated definitions, statements and proof dependencies.

### From a numbered statement to Lean

In a manuscript with formal results, click `Lean` in the margin to find the declarations for a complete result. A link marked `(Lean)` goes to the part that has been proved and an explanation of the restriction. For each chapter, [formalization.yaml](formalization.yaml) gives the labels, scope and source modules.

Edit that file first when adding a result or changing its status. Run `ruby manuscript_table.rb` to regenerate the margin links and appendix tables in both Potts papers. After a prose edit, `ruby manuscript_table.rb --locate` can update the line numbers of existing labels. The command `ruby manuscript_table.rb --check` checks the correspondence without changing files.

After compiling the library, `./verify.sh` also checks the cited theorem names and their modules against the Lean environment. These checks can detect a stale reference. Deciding whether the mathematical statements correspond still requires reading them. [VERIFICATION.txt](VERIFICATION.txt) records the output.
