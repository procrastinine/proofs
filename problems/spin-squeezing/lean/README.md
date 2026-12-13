# Spin squeezing in Lean

This project studies the spin noise of interacting magnets. Starting from a polarized product, [WeakAxisFirst](Squeezing/WeakAxisFirst.lean) proves the first squeezing minimum for spin halves on exchange graphs, including periodic dipolar squares. The anisotropy tends to zero as the sample grows. For the XY quench at fixed exchange on a dipolar square or nearest-neighbor cube the large-size gain remains open. A separate group of results relates equilibrium order to measurements after a thermal preparation.

[Statements and hypotheses](STATEMENT.md) · [Complete import list](Squeezing.lean) · [Verification](VERIFICATION.txt)

## Checking the proofs

Use Lean 4.36.0 with the Mathlib revision in [lakefile.toml](lakefile.toml). From this directory run

```sh
./verify.sh
```

This command builds the library with Lake and runs [Audit.lean](Audit.lean). The audit checks that every source module in the library directory is included and collects the transitive axioms for every declaration in those modules. The allowed axioms are propositional extensionality, classical choice and quotient soundness. The number reported at the end counts theorem declarations, including auxiliary lemmas.

For a single result you can build its module, for instance with `lake build Squeezing.WeakAxisFirst`. All names in the guide are relative to the namespace `Squeezing`.

## Where to start

* For the [first minimum](Squeezing/WeakAxisFirst.lean), the [finite-size comparison](Squeezing/WeakAxisAngularComparison.lean) controls the spin on the entire polarized product. The [periodic array theorem](Squeezing/WeakAxisPeriodic.lean) uses the actual inverse powers of the distance, including the inverse cube on a square. The [choice of readout axis](Squeezing/WeakAxisMinimumTilt.lean) uses the same comparison.
* For a spin-half chain, [WeakAxisPower](Squeezing/WeakAxisPower.lean) proves scalable squeezing from the fully polarized product under a fixed-in-time exchange chosen close to isotropy. The anisotropy tends to zero as the length grows. [WeakAxisFinite](Squeezing/WeakAxisFinite.lean) bounds the error for each finite chain.
* With growing spin per site, [SpinWaveCriterion](Squeezing/SpinWaveCriterion.lean) bounds the gain from normal modes given the estimates on the error in their spin readings.
* For a polarized product, [ChargeLimitUniversal](Squeezing/ChargeLimitUniversal.lean) bounds the gain allowed by conservation of the axial spin. [ChargeLimitDecision](Squeezing/ChargeLimitDecision.lean) characterizes the input polarization needed if all charge-preserving unitaries are allowed.
* For a thermal sample, [SpectrumDecision](Squeezing/SpectrumDecision.lean) relates the spectrum of rotations to the spin motion at two delays. [VelocityStationary](Squeezing/VelocityStationary.lean) bounds fluctuations of time derivatives directly from the Hamiltonian. With the specified thermal motion, [VelocityPointerDirect](Squeezing/VelocityPointerDirect.lean) gives a spin measurement after selecting the direction.
* When a selecting field is removed, [FieldReleaseStates](Squeezing/FieldReleaseStates.lean) bounds the loss of signal from a Gibbs or ground state. [FieldReleaseCharge](Squeezing/FieldReleaseCharge.lean) proves that the charge measurement retains its precision up to a constant factor for the stated times.
* For a controlled preparation, [FieldGroundSpin](Squeezing/FieldGroundSpin.lean) relates the response to a field to squeezing in the ground state. The full field ramp is an analytic result.

The [manuscript](../manuscript/spin-squeezing.pdf) presents the general results and their physical applications. The [statement guide](STATEMENT.md#special-cases) also describes proofs for more restricted models outside the paper.
