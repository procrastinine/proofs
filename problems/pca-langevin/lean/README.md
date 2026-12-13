# Memory from local correction in Lean

[Read the argument](../manuscript/majority-vote-memory.pdf) · [Find a proof](../manuscript/README.md) · [Check the precise statements](STATEMENT.md)

A local rule can be followed perfectly at a site that copies a neighbour’s mistake. This project distinguishes the probability of breaking the rule from the probability of reading the wrong answer. The Lean library is called `Gacs`. Its [source map](formalization.yaml) gives the manuscript labels, hypotheses and corresponding declarations, and [VERIFICATION.txt](VERIFICATION.txt) records the build and axiom audit.

**One bit on a square.** Each site takes the majority of itself and its neighbours to the north and east. Suppose the probability of failures at all updates in a specified set of size `n` is at most `εⁿ`. From an ordered start, Lean proves that if `ε ≤ 52⁻¹²`, the chance of a wrong majority in any row or the whole `m` by `m` torus in the first `H` steps is at most `Hm(199/200)ᵐ + (H+m)m² 2⁻ᵐ`. Ties count as failures. The [statement guide](STATEMENT.md#collective-readout-on-a-torus) also treats the readout of a coherent circuit.

**A clock on a line.** [Following a register through a permutation](Gacs/Registers.lean) preserves the bound on violations. Two stable trajectories that differ everywhere then give clocks of any integer period. The [four-register example](../manuscript/majority-vote-memory.pdf#page=4) illustrates the proof. Lean proves the probabilistic implication from deterministic correction, while the existence of the hierarchical rule remains an explicit premise.

**A whole message.** When local information can be erased, reading different letters in different regions forces correlations with the rest of the system. Lean bounds the times at which [any region can fall short](Gacs/AllRegions.lean), including for [local quantum measurements](Gacs/LocalProbe.lean) with a fresh component. The [realizations on a chain](../manuscript/majority-vote-memory.pdf#page=186) use additional analytic estimates and Gács’s published encoded-string theorem.

**Quantum dynamics.** The library also treats errors on many sites, switches under continuous measurement, conditioning on a persistent environment and loss of entanglement. For depolarizing qubits it checks a [positive decomposition](Gacs/QubitSeparation.lean) for finite expansions and the [sign of a second-order contribution](Gacs/QubitPairs.lean). The [statement guide](STATEMENT.md#depolarizing-qubits-near-the-threshold) identifies where the channel and limiting arguments are used.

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
| `Gacs/Conditional.lean` | The full-past bound and equivalence of the two perturbation conditions for finite measures on a finite alphabet |
| `Gacs/FaultBudget.lean`, `Gacs/FaultProduct.lean`, `Gacs/FaultGame.lean` | Exact product of worst-case scores under joint and conditional tests |
| `Gacs/PredictableTests.lean`, `Gacs/PredictableMaximum.lean`, `Gacs/AdaptiveSites.lean` | Predictable tests and an anytime estimate for queries on the line |
| `Gacs/StoppingExample.lean`, `Gacs/PredictableAllocation.lean` | Two obstructions to averaging random prices and a sufficient composition rule |
| `Gacs/Retries.lean`, `Gacs/RetryProtocol.lean` | Joint lower tails for interleaved attempts at runs of favorable choices |
| `Gacs/Bridge.lean` | Measure forms of the gauge and domination lemmas |
| `Gacs/Converse.lean` | Counterexample: `ProductBounded` does not imply `GacsPerturbation` |
| `Gacs/Sparse.lean` | Gács 1986 Section 4: windows, `Sparse`, tiles, (S1)–(S3); the lemma "Two disjoint bad tiles" (`la:lem:twotiles` in the majority-vote manuscript) |
| `Gacs/SparseProb.lean` | Witness families, the sparsity bound under the product bound and the strict estimate at positive levels |
| `Gacs/SparseSharp.lean` | The minimum number of faults that can violate sparsity, an example that attains it and the level-zero exception |
| `Gacs/Statements.lean` | `Remembers`, `GacsTheorem`, `StableTrajectory`, `Gacs1986Theorem`, PCA, `PositiveRatesConjecture`, `ToomNECProductBounded` |
| `Gacs/Registers.lean` | Moving registers, comparison of two stable trajectories and cyclic words |
| `Gacs/PCALaw.lean` | Trajectories from arbitrary initial laws by independent random tables of transitions |
| `Gacs/PositiveRates.lean` | Positive transition probabilities and the implication from remembering a bit to failure of ergodicity |
| `Gacs/Stationary.lean` | Invariant laws and cycles of least period `p` for the map that advances two steps |
| `Gacs/Descent.lean` | The sum over all scales and the implication from deterministic correction to stability |
| `Gacs/ToomWalk.lean` | Walk graph on updates, `Web`, closed tours, candidate sets `Cand` and their count |
| `Gacs/ToomTree.lean` | Three connected terminals span a centre and three legs of distinct clusters (`exists_Y`) |
| `Gacs/ToomDet.lean` | Excuses, clusters, cause graph, explanations; `exists_noise_set` |
| `Gacs/Toom.lean` | Excuses for NEC majority, the Peierls sum, `toom_nec_productBounded` and the flipped versions |
| `Gacs/ToomCount.lean` | Rooted trees, the quadratic correction to the one-site error and the series bound |
| `Gacs/ToomDomination.lean` | `toom_nec_defects_dominated`: a field that is written good off a product-bounded thermal set wherever two inputs are good has defect probability `≤ 4ε` |
| `Gacs/ToomTorus.lean` | Toom's theorem on the torus `(ℤ/m)²`: lifting, explanations with spread, the block separator, `toom_nec_torus_defects_dominated` and its corollaries |
| `Gacs/Collective.lean` | Disjoint sets of errors for probes, rows and the whole torus over a time interval |
| `Gacs/Hybrid.lean`, `Gacs/Born.lean` | Expanding until the first difference, selecting records and bounding Born probabilities |
| `Gacs/Wiring.lean`, `Gacs/Quantum.lean`, `Gacs/QuantumLocal.lean` | Nonzero entries of two-bank gates, a law on histories and the sufficient per-site budget |
| `Gacs/QuantumReadout.lean` | Collective readout and the clock comparison on the actual circuit output |
| `Gacs/Resolution.lean`, `Gacs/QuantumResolution.lean` | Varying the resolution of an error witness with the size of a disturbance |
| `Gacs/WalkCover.lean` | Covering walks through violated updates by regions at any resolution |
| `Gacs/PowerScale.lean`, `Gacs/PowerWalk.lean`, `Gacs/PowerOutput.lean`, `Gacs/PowerThreshold.lean` | A uniform single-site estimate under power tails for abstract histories and circuits |
| `Gacs/BurstLaw.lean`, `Gacs/BurstCross.lean` | Probability laws on disturbances, independent activations, expanding triangles and the sharp power |
| `Gacs/Diagonal.lean`, `Gacs/SoftMaximum.lean`, `Gacs/ScoreTree.lean` | Comparing diagonal observables at a gate and approximating a maximum over many witnesses |
| `Gacs/ScoreGate.lean`, `Gacs/ScoreCircuit.lean` | A probability bound for a circuit with a family of readout witnesses |
| `Gacs/CutBits.lean`, `Gacs/CutScores.lean` | Update discrepancies on live registers and on sealed records |
| `Gacs/CoherentScale.lean`, `Gacs/CoherentCost.lean`, `Gacs/CoherentWalk.lean`, `Gacs/CoherentThreshold.lean` | The two costs of a coherent gate and the stronger power threshold |
| `Gacs/FirstPulse.lean`, `Gacs/PulsePlan.lean`, `Gacs/PulseCross.lean` | A normalized sequence of rotations and the converse at power one |
| `Gacs/WeightedFlow.lean`, `Gacs/FlipRates.lean`, `Gacs/FlipDynamics.lean` | Error bounds for the matrix exponential and the generator in sectors labelled by spin differences |
| `Gacs/Passage.lean`, `Gacs/LogPassage.lean` | Occupation before absorption and a logarithmic drift bound on its duration |
| `Gacs/SwitchCorrection.lean`, `Gacs/Switching.lean` | Two corrected ordered states and the comparison with a Markov chain |
| `Gacs/MeasuredSpins.lean`, `Gacs/SpinEntries.lean` | The equation on all matrix entries and its reduction to difference sectors |
| `Gacs/CrossTorus.lean`, `Gacs/CrossDrift.lean`, `Gacs/CrossSwitch.lean` | Read rate, growth from one flipped cross and a switching law on the square torus |
| `Gacs/PositiveFlow.lean`, `Gacs/KrausFlow.lean`, `Gacs/OutputLaw.lean`, `Gacs/SpinLaw.lean` | Positivity of the exponential, the measured updates and conservation of probability |
| `Gacs/BackwardBound.lean`, `Gacs/ReturnWeight.lean`, `Gacs/Interpolate.lean` | An observation bound uniform in time and a comparison of two matrix exponentials |
| `Gacs/ClassicalFlow.lean`, `Gacs/AgeCorrection.lean`, `Gacs/ActiveCost.lean`, `Gacs/PoissonFlow.lean` | Classical jumps and the error of their approximation to measured dynamics |
| `Gacs/CrossIncidence.lean`, `Gacs/InterfaceLength.lean`, `Gacs/PoissonTorus.lean`, `Gacs/EarlyMajority.lean` | Simultaneous flips, a bound on disagreeing bonds and the time needed for a majority error |
| `Gacs/MatchedRead.lean`, `Gacs/LocalRead.lean` | Two conditional amplitudes coupled by a local norm-one map when read probabilities agree |
| `Gacs/LabelDrive.lean`, `Gacs/PartialRotation.lean`, `Gacs/ReadSequence.lean` | Simultaneous rotations, a differential equation and the joint law after successive partial measurements |
| `Gacs/CommonRotation.lean`, `Gacs/FixedRead.lean`, `Gacs/FixedDrive.lean` | A single coupling for a family of possible read sets, with overwrites and no timing signal during the rotation |
| `Gacs/MaskUniform.lean`, `Gacs/MaskSource.lean`, `Gacs/DirectedPaths.lean` | Repeated random shifts for limited independence, a polynomial probability at zero and crossings of directed paths |
| `Gacs/FirstDetection.lean`, `Gacs/DetectionHazard.lean`, `Gacs/DetectionWindows.lean` | Time of first detection and exponential moments of waiting times |
| `Gacs/DetectionIntegral.lean`, `Gacs/DetectionSeries.lean` | Integration over measurement records and summation of perturbation orders |
| `Gacs/MarkedCost.lean`, `Gacs/MarkedProduct.lean`, `Gacs/MarkedFlow.lean`, `Gacs/MarkedOverlap.lean` | Drift and joint moment of the number of errors, with an operator bound for overlapping interactions |
| `Gacs/ProtectedGrowth.lean`, `Gacs/ProtectedLine.lean`, `Gacs/LineReadout.lean` | Persistence of a line of ones and growth under a sequence of pulses |
| `Gacs/Deletion.lean` | A common induction for order bounds under deletion |
| `Gacs/OperatorWeights.lean`, `Gacs/OperatorRatio.lean`, `Gacs/PosteriorOrder.lean` | Local changes of a self-adjoint expansion and conditional errors for arbitrary input states |
| `Gacs/SpinOperators.lean`, `Gacs/OperatorCircuit.lean` | Operator readout of an array of local linear maps |
| `Gacs/UncertainInput.lean`, `Gacs/RecordInput.lean`, `Gacs/ConditionalGate.lean` | Conditional projections and a circuit estimate allowing input disagreements |
| `Gacs/BathBudget.lean` | Amplification of a weak signal through a shared environment |
| `Gacs/LocalWeights.lean`, `Gacs/Footprints.lean` | Positivity and local ratios for a sum of signed contributions |
| `Gacs/SiteResponse.lean`, `Gacs/SiteCircuit.lean`, `Gacs/ConditionalRead.lean` | A product expansion of linear maps and conditional single-spin reads |
| `Gacs/MeasurePrepare.lean` | The stochastic matrix, joint input with a reference and a cone of separable states |
| `Gacs/ConeWeights.lean`, `Gacs/ExponentialOrder.lean` | Two-sided inequalities for a sum of overlapping operators and an exponential cost per support |
| `Gacs/SpinProjection.lean`, `Gacs/SpinBoundary.lean` | Partial trace in string coordinates and the effect of an interaction crossing a cut |
| `Gacs/SpinEnvelope.lean`, `Gacs/PartialTraces.lean` | Decay of an exponential upper bound on the squared norms of all partial traces |
| `Gacs/QubitFrame.lean`, `Gacs/QubitReconstruction.lean`, `Gacs/QubitBounds.lean` | Physical Bloch vectors, reconstruction and bounds on local coefficients |
| `Gacs/QubitLines.lean`, `Gacs/QubitCost.lean`, `Gacs/QubitSeparation.lean` | An expansion of the whole array as a probability mixture of products |
| `Gacs/QubitWitness.lean`, `Gacs/QubitPairs.lean` | Reflection of insertion times, sign of the integral and a determinant test |
| `Gacs/RelativeEntropy.lean`, `Gacs/EntropyChain.lean`, `Gacs/MarginalEntropy.lean`, `Gacs/ProductEntropy.lean` | Relative entropy, marginal inequalities and tensorization for product references |
| `Gacs/Erasure.lean`, `Gacs/ErasedChannel.lean`, `Gacs/ErasedKernel.lean` | Thinning and contraction by a random update that ignores marked letters |
| `Gacs/IncidenceCoins.lean`, `Gacs/PositiveUpdate.lean` | Independent marks on inputs and exact reconstruction of parallel updates |
| `Gacs/FiniteMixing.lean`, `Gacs/Variation.lean`, `Gacs/PositiveMixing.lean` | Exponential forgetting from any initial law |
| `Gacs/Information.lean`, `Gacs/SpatialInformation.lean`, `Gacs/ErasureBudget.lean` | Mutual information with a classical message and loss over successive erasures |
| `Gacs/SpatialPCA.lean`, `Gacs/BinaryRate.lean`, `Gacs/SpatialCost.lean` | Rate from imperfect readout and a lifetime bound in terms of information shared across a cut |
| `Gacs/AllRegions.lean`, `Gacs/LocalProbe.lean` | A common bound for every cut and independent replacements in a product measurement |
| `Gacs/RankNorm.lean`, `Gacs/CorrelationGram.lean`, `Gacs/CorrelationMatrix.lean` | A contraction from the two normalized families of rows of a purification |
| `Gacs/CorrelationEntropy.lean`, `Gacs/CorrelationTrace.lean`, `Gacs/CorrelationBound.lean` | Jensen inequalities, a weighted square and the rank of the rearranged density matrix |
| `Gacs/CorrelationInformation.lean`, `Gacs/CorrelationSupport.lean` | Entropy of the three spectra, including zero eigenvalues |
| `Gacs/MarginalMatrix.lean`, `Gacs/DensitySpectrum.lean`, `Gacs/QuantumRank.lean` | Local basis changes and a bound on mutual information for any bipartite density matrix |
| `formalization.yaml` | Correspondence with the sources, in the [Mathlib Initiative `formalization.yaml` format](https://github.com/mathlib-initiative/formalization.yaml) |
| `Audit.lean`, `verify.sh` | Axiom audit and the one-command check |
