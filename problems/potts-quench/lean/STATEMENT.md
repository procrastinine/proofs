# Which statements are formalized?

For the three-state spin response you can read a theorem expressed entirely in terms of finite Hamiltonians, Gibbs states and a limiting function. Other results describe conditions under which an experiment in a different system must have the same response. In the latter case the hypotheses are part of the statement.

## What follows from the three-state Hamiltonian?

Start with [the definitions](Quench/Headline/Defs.lean) and [the statements](Quench/Headline/Main.lean) of the results about a periodic ring. Matrix entries are indexed by colourings of the sites. Both the exchange and the transverse field have coupling one. The energy convention adds \(2N\) to the sum of the negative exchange and field terms on \(N\) sites. The energies below are the successive distinct real eigenvalues, and a multiplicity is the complex dimension of the corresponding eigenspace.

| Quantity | Lean statement in `Quench.Headline` | Conclusion |
| --- | --- | --- |
| Bottom of the spectrum | [`energy_levels`](ComparatorChallenges/EnergyLevels.lean) | The minima defining \(E_0\) and \(E_1\) are attained on any nonempty ring. The ground space is one-dimensional. |
| Ground energy | [`ground_energy`](ComparatorChallenges/GroundEnergy.lean) | \(E_0/N\to e_\infty\) and \(N(Ne_\infty-E_0)\to\pi\sqrt3/5\). |
| First gap | [`gap`](ComparatorChallenges/Gap.lean), [`multiplicity`](ComparatorChallenges/Multiplicity.lean) | \(N(E_1-E_0)\to2\pi\sqrt3/5\). The eigenspace is two-dimensional for every \(N\ge1\). |
| Next distinct level | [`second_energy`](ComparatorChallenges/SecondEnergy.lean) | For large \(N\), \(E_2\) is simple with trivial translation and cyclic colour charge. The ratio of its gap from the ground state to the first gap tends to six. |
| Return of the state | [`state_return`](ComparatorChallenges/StateReturn.lean) | At time \(15N/v\), every unit vector returns up to the ground-state phase with an error tending uniformly to zero for bounded mean excess energy in units of \(v/N\). |
| Cosine field | [`linear_response`](ComparatorChallenges/LinearResponse.lean), [`joint_quench`](ComparatorChallenges/JointQuench.lean) | The derivative of the Gibbs experiment exists. After dividing by the uniform static response it tends to the explicit function of scaled momentum and time with \(x=2/15\). |
| Local field | [`point_quench`](ComparatorChallenges/PointQuench.lean), [`point_uniform`](ComparatorChallenges/PointUniform.lean) | After rescaling distance by the thermal length one profile works uniformly at every site, including the detector. |
| Infinite line | [`line_quench`](ComparatorChallenges/LineQuench.lean) | At fixed temperature the thermodynamic limit is unique. Its low-temperature limit gives the same normalized curve as the joint limit. |
| Static susceptibility | [`susceptibility`](ComparatorChallenges/Susceptibility.lean) | If \(b/\beta\to\rho>0\) and \(\beta\to\infty\), then \(\chi(b)/\chi(\beta)\to\rho^{26/15}\) on the line. |
| Initial loss and long-time decay | [`curve_asymptotics`](ComparatorChallenges/CurveAsymptotics.lean) | At fixed scaled momentum the loss starts as \(A T^{26/15}\). At zero momentum the tail is \(B T e^{-2T/15}\), where \(T=2\pi t/\beta\) and both constants are positive. |

Each link in the table opens a question containing the definitions and the theorem statement. The [solutions](Quench/Headline/Main.lean) identify those definitions with the objects used in the proofs. To check the solutions and their agreement with the questions, see [Checking the proofs](README.md#checking-the-proofs).

In the [spectrum extract](../manuscript/critical-potts.pdf), click a margin mark to see the corresponding declarations. Parentheses around `Lean` indicate a partial result. The [finite-network theorem](ComparatorChallenges/NetworkSpectrum.lean) gives multiplicity \(q-1\) at every size on a connected graph with positive transverse fields. It bounds the distance to neutral excitations. Simplicity of the first excited neutral line and the stronger bound from planar duality are proved in the text. [The alignment](formalization.yaml) specifies the scope of the Lean proof for each numbered result.


## From the Hamiltonian to the experiment

1. A row of spins defines a transfer matrix. The [periodic-ring estimates](guide/rings.md) compare its propagation energies to the eigenvalues of the quantum Hamiltonian. The [three-state calculation](guide/chain.md) uses fusion and rectangular traces to resolve the scaled energies, momenta, charges and multiplicities.
2. A trace with two spin insertions also measures the size of a transition. The [spin estimates](guide/spin.md) control this size on comparable rings, carry it to the thermal cylinder and identify the spectral weights measured by a field. [Regular variation](Quench/Three/Spin/Dilation.lean) compares the strengths at different sizes. The [susceptibility ratio](Quench/Three/Response/Regular.lean) follows by comparing the two thermal lengths.
3. In the [general spectral criteria](guide/linear.md), a support condition and a calibration determine a response. There are [separate tests at thermal times](guide/thermal.md). For the three-state spin these tests are derived from the finite matrices. For a [finite-strength protocol](guide/protocols.md) agreement of higher equilibrium correlations and control of their growth are relevant.

## Other models and measurements

- For **four colours**, the [ground energy](ComparatorChallenges/FourGroundEnergy.lean) has density \(2-8\log 2\) and correction \(-\pi^2/(6N)+o(1/N)\). The [first gap](ComparatorChallenges/FourGap.lean) times \(N\) tends to \(\pi^2/4\). The [guide to the Bethe equations](guide/bethe.md) explains how the two spectral branches are selected. For every integer \(q\ge 2\), [a nonzero twist](ComparatorChallenges/TwistedGap.lean) gives the periodic first excited energy as the twisted ground energy, and [the periodic eigenspace](ComparatorChallenges/PeriodicLevels.lean) has dimension \(q-1\).
- For **finite networks**, the [random-cluster argument](guide/networks.md) compares propagation in different colour sectors. It works with arbitrary positive transverse fields and nonnegative exchanges, with connectivity needed for strict separation.
- For the **three-colour thermal response**, the [long-cylinder estimates](Quench/Classical.lean) compare transfer in the two directions of a rectangle. The separate square-lattice calculations in [Chapter C](../manuscript/conformal-potts.pdf#nameddest=study.classical-potts) and their use in [Chapter Dom](../manuscript/conformal-potts.pdf#nameddest=study.domains) are presented in the manuscript.
- For **local conformal fields**, [the field and pair calculations](guide/fields.md) distinguish spectral multiplicities from matrix elements. For example, the four-colour energy dimension \(1/2\) follows in Lean from a specified balanced four-spin function and comparison estimates. Deriving those inputs for the four-state chain is a separate step in the paper.
- For **identifying a preparation**, the [measurement results](guide/measurements.md) specify which information on local susceptibility or microscopic symmetries is required. One can also ask how error accumulates over a sample, as in [the bounds on thermal discrimination](Quench/Measurement/ThermalDistance.lean).

Throughout the guides, unqualified declaration names refer to `Quench` and its subnamespaces. To locate a numbered statement, follow the margin mark in the corresponding [paper](../manuscript/README.md) or search for its LaTeX label in [formalization.yaml](formalization.yaml).
