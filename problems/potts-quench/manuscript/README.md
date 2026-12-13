# Potts models and the universality of quenches

Start with [**Potts models**](potts.pdf) for the derivation from a microscopic system, or [**Quenches**](quenches.pdf) for the question of which experiments have the same response. The [**spectrum extract**](critical-potts.pdf) contains the first part of *Potts models*. It compares the critical rings, including four colours, with the discontinuous transition above four, and includes the calculation for real cluster weights.

| Question | Three colours | Four colours |
| --- | --- | --- |
| What energies and momenta can one see on a ring? | [L. Finite matrices and the scaling spectrum](potts.pdf#nameddest=study.critical-potts) | [Y. First levels](potts.pdf#nameddest=study.twists) and [F. Higher levels](potts.pdf#nameddest=study.four-characters) |
| Which spin correlations survive in two dimensions? | [C. From the ring to the plane](potts.pdf#nameddest=study.classical-potts) and [Dom. Conformal domains](potts.pdf#nameddest=study.domains) | [G. From height differences to spin products](potts.pdf#nameddest=study.classical-four) |
| What happens after switching off a magnetic field? | [L. Weak response](potts.pdf#nameddest=study.critical-potts) and [D. Energy measurements](potts.pdf#nameddest=study.potts-energy) | [G. Weak response](potts.pdf#nameddest=study.classical-four) and [OPE. Mixed fields and magnetic preparation](potts.pdf#nameddest=study.potts-pairs) |
| How much of the field normalization is known? | [V. Matrix elements](potts.pdf#nameddest=study.potts-fields) and [A. Absolute lattice amplitudes](potts.pdf#nameddest=study.potts-amplitudes) | [G. Normalization by a lattice spin weight](potts.pdf#nameddest=study.classical-four) |

For three colours, [Chapter C](potts.pdf#nameddest=study.classical-potts) derives the [three-point ratio and the four-spin function](potts.pdf#nameddest=equation.C.10.4) with the same normalization in the plane and on long cylinders. The first correction when two pairs shrink fixes the energy normalization in [Chapter Dom](potts.pdf#nameddest=theorem.Dom.2.1).

## Spin and energy measurements near a boundary

For a sample with slits, start with the [three-colour domain theorem](potts.pdf#nameddest=theorem.Dom.1.2) and the [four-colour cluster law](potts.pdf#nameddest=theorem.G.5.1). Both take the mesh and the boundary approximation to their limits together. The domain arguments are on paper. At four colours the [height estimates](potts.pdf#nameddest=theorem.G.1.1) are external inputs. [Chapter G, Section 5](potts.pdf#nameddest=section.G.5) explains the distinction between the interface result in the recent Potts preprint and the point normalizations used here.

| Measurement | Three colours | Four colours |
| --- | --- | --- |
| Free rim or a single prescribed colour | [Disk expansion](potts.pdf#nameddest=theorem.Dom.7.1) and [two-site connections](potts.pdf#nameddest=corollary.Dom.8.2) | [All centred spins](potts.pdf#nameddest=theorem.G.5.1) and [energy formula](potts.pdf#nameddest=corollary.G.5.2) |
| A fixed arc and a free arc on a Jordan sample | [Conformal law without interfaces](potts.pdf#nameddest=theorem.Dom.12.1) and [profile using the chordal limit](potts.pdf#nameddest=corollary.Dom.11.2) | [Direct height calculation](potts.pdf#nameddest=theorem.G.7.1) |
| Several changes along a Jordan boundary | [Any sequence of the three prescribed colours and free arcs](potts.pdf#nameddest=theorem.Dom.12.1) | [Two arcs](potts.pdf#nameddest=theorem.G.7.1) and [alternation of two colours or one colour and free](potts.pdf#nameddest=theorem.G.7.2) |
| Opposite banks of a slit fixed to different colours | [Marked domain limit with every arc prescribed](potts.pdf#nameddest=theorem.Dom.13.1) | Open here |
| A path of modified couplings ending in the interior | [Disorder and energy](potts.pdf#nameddest=corollary.Dom.10.1) | [Neutral spin and disorder products](potts.pdf#nameddest=theorem.G.6.1) |

For the comparison with the 2015 Ising theorem, see [Chapter Dom, Section 1](potts.pdf#nameddest=section.Dom.1). At three colours [Section 12](potts.pdf#nameddest=section.Dom.12) first lets each prescribed arc choose a colour. [A Fourier sum](potts.pdf#nameddest=equation.Dom.12.4) then selects the desired colours. [Section 13](potts.pdf#nameddest=section.Dom.13) distinguishes the two sides of a slit by mapping them to the disk. It requires the whole rim to have prescribed colours. Only the [interface representation](potts.pdf#nameddest=theorem.Dom.11.1) and the explicit fixed-to-free profile use the additional chordal interface limit at three colours.

## Which conformal limits were already known?

A spin correlation records colours at chosen points. A loop ensemble records the paths separating primal and dual random clusters before any colours have been assigned. These are different observables, and their proofs have different inputs.

| Observable | Earlier work | What to read here |
| --- | --- | --- |
| Three-colour spins in the plane | [Pei, Theorem 1.1 and Proposition 4.1](https://www.alphaxiv.org/abs/2611.potts-spin-correlations-magnetization-field.pdf) give the Möbius law and a three-point ratio in terms of loops, using a whole-plane loop preprint. | [Chapter C](potts.pdf#nameddest=study.classical-potts) uses finite transfer matrices to relate the plane and cylinder limits and evaluates the ratio as a quotient of gamma functions. |
| Four-colour spins on a free sample | [Averous et al., Corollary 1.4](https://arxiv.org/abs/2610.08507v1) state covariance of all products of centred colour indicators. | [Chapter G, Section 5](potts.pdf#nameddest=section.G.5) derives the partition law with a separate normalization for singletons from planar height estimates. The same chapter treats a prescribed colour, energy measurements and changing arcs. |
| Four-colour FK interfaces | [Averous et al., Theorem 1.2](https://arxiv.org/abs/2610.08507v1) state convergence to CLE₄. [The October interface preprint](https://raw.githubusercontent.com/openai/math/main/preprints/Conformal-Limits-of-Critical-Square-Lattice-Random-Cluster-Interfaces-October-5-2026/paper.pdf) also treats whole-plane loops and the order of traversal of a chordal interface. | [Two spin products](potts.pdf#nameddest=theorem.G.8.1) yield two-sided four-arm bounds. [The loop argument](potts.pdf#nameddest=theorem.G.8.2) uses these bounds to control traversal and distinguish interior observations from convergence up to the boundary. |
| Three-colour FK interfaces | Proposition 15.7 of the October preprint identifies loops strictly inside a square. Theorem 15.8 treats the plane. | [Chapter Dom, Section 14](potts.pdf#nameddest=theorem.Dom.14.1) uses the square input and compares the energy to recover the nested CLE with parameter \(24/5\) in a free sample, including contacts with the rim. |

The domain and loop proofs are on paper. For either number of colours, whole collections require the boundary to be locally connected and the approximating graphs to stay close to the closed sample in addition to kernel convergence. This includes slit domains. With kernel convergence alone, the limits record visits to the interior in order, collapsing excursions outside the region observed. The [formalization index](../lean/formalization.yaml) distinguishes the Lean results from these arguments.

## From measurements to the spectrum and the response

The lowest levels in both columns follow from the quantum Hamiltonians. For the full four-colour spectrum and spin products, check the planar height estimates described in Chapter G. The logarithmic factors in the absolute four-colour field normalizations remain open. For other numbers of colours see the [finite network](chain/strict.tex), the [annular calculation for real cluster weights](potts.pdf#nameddest=study.twists) and the [transition above four](potts.pdf#nameddest=study.coexistence).

To compare different experiments, start with the [linear response criterion](quenches.pdf#nameddest=study.universal-response) and [thermal protocols](quenches.pdf#nameddest=study.thermal-protocols). A [release on a ring](quenches.pdf#nameddest=study.revivals) illustrates what can survive even in the absence of an applied field. For the inverse question of which preparations can be distinguished, compare [local means](quenches.pdf#nameddest=study.inverse-quench) with [measurements on a growing interval](quenches.pdf#nameddest=study.thermal-distance).

To check the scope of the quantum proofs in Lean, start with the [matrix definitions](../lean/Quench/Headline/Defs.lean) and [theorems](../lean/Quench/Headline/Main.lean), then use the [guide by subject](../lean/STATEMENT.md). The [table of numbered statements](../lean/formalization.yaml) gives the status of each step.

## [Potts models](potts.pdf)

[Introduction](potts/opening.tex) · [Spectrum table](potts/intro-1.tex) · [Outlook](potts/closing.tex)

### The spectrum of Potts rings

- **L** &nbsp; [Three-state rings, finite networks and spin release](potts.pdf#nameddest=study.critical-potts) · [source](potts/critical-potts.tex)
- **Y** &nbsp; [Ground energies and first gaps for all cluster weights](potts.pdf#nameddest=study.twists) · [source](potts/twists.tex)
- **F** &nbsp; [The full four-colour spectrum from height correlations](potts.pdf#nameddest=study.four-characters) · [source](potts/four-characters.tex)
- **X** &nbsp; [The isolated low levels above four colours](potts.pdf#nameddest=study.coexistence) · [source](potts/coexistence.tex)

### Spin correlations on the square lattice

- **C** &nbsp; [Three colours on cylinders and in the plane](potts.pdf#nameddest=study.classical-potts) · [source](potts/classical-potts.tex)
- **G** &nbsp; [Four colours on cylinders, in the plane and near a boundary](potts.pdf#nameddest=study.classical-four) · [source](potts/classical-four.tex)

### The effects of geometry and boundary conditions

- **S** &nbsp; [Rotation of the space-time plane and the response at short wavelengths](potts.pdf#nameddest=study.potts-spacetime) · [source](potts/potts-spacetime.tex)
- **Ring** &nbsp; [Changing the lattice angles and the thermal preparation](potts.pdf#nameddest=study.potts-thermal) · [source](potts/potts-thermal.tex)
- **B** &nbsp; [The leading effect of a distant boundary](potts.pdf#nameddest=study.potts-boundaries) · [source](potts/potts-boundaries.tex)
- **W** &nbsp; [Energy inequalities and the response to a change of angle](potts.pdf#nameddest=study.potts-stress) · [source](potts/potts-stress.tex)

### Three colours, the thermal field and conformal domains

- **D** &nbsp; [Energy measurements and their relaxation in the three-state chain](potts.pdf#nameddest=study.potts-energy) · [source](potts/potts-energy.tex)
- **V** &nbsp; [The complete spin and energy matrices at three colours](potts.pdf#nameddest=study.potts-fields) · [source](potts/potts-fields.tex)
- **A** &nbsp; [Lattice amplitudes for the three-state spin and bond](potts.pdf#nameddest=study.potts-amplitudes) · [source](potts/potts-amplitudes.tex)
- **Dom** &nbsp; [Three colours on simply connected samples and changes along a Jordan boundary](potts.pdf#nameddest=study.domains) · [source](potts/domains.tex)

### Four colours and the energy of a spin pair

- **OPE** &nbsp; [Mixed fields and the response to a magnetic preparation](potts.pdf#nameddest=study.potts-pairs) · [source](potts/potts-pairs.tex)

## [Quenches](quenches.pdf)

[Introduction](quenches/opening.tex) · [Guide to the experiments](quenches/guide.tex) · [Outlook](quenches/closing.tex)

### What fixes a response curve?

- **R** &nbsp; [Propagation, thresholds and the shape of linear response](quenches.pdf#nameddest=study.universal-response) · [source](quenches/universal-response.tex)
- **Point** &nbsp; [How long to observe a local release](quenches.pdf#nameddest=study.point-response) · [source](quenches/point-response.tex)
- **P** &nbsp; [Finite thermal protocols and equilibrium correlations](quenches.pdf#nameddest=study.thermal-protocols) · [source](quenches/thermal-protocols.tex)

### From a microscopic chain to a relaxation time

- **Q** &nbsp; [Thermal response, ordered states and tests of gap scaling](quenches.pdf#nameddest=study.potts-quench) · [source](quenches/potts-quench.tex)
- **U** &nbsp; [Calibration of local fields and loss from cold states](quenches.pdf#nameddest=study.quench-universality) · [source](quenches/quench-universality.tex)
- **I** &nbsp; [Spin and energy after magnetic release in Ising chains](quenches.pdf#nameddest=study.ising-quench) · [source](quenches/ising-quench.tex)

### Quenches of finite strength

- **M** &nbsp; [Magnetic preparation in the ground state](quenches.pdf#nameddest=study.magnetic-release) · [source](quenches/magnetic-release.tex)
- **Rev** &nbsp; [State revivals and the persistent spin signal on a ring](quenches.pdf#nameddest=study.revivals) · [source](quenches/revivals.tex)
- **E** &nbsp; [Energy transport and heating under repeated changes of speed](quenches.pdf#nameddest=study.energy-drives) · [source](quenches/energy-drives.tex)

### Which preparations can a measurement distinguish?

- **J** &nbsp; [Inferring a thermal preparation from local means](quenches.pdf#nameddest=study.inverse-quench) · [source](quenches/inverse-quench.tex)
- **Qd** &nbsp; [Discrimination on a growing region](quenches.pdf#nameddest=study.thermal-distance) · [source](quenches/thermal-distance.tex)
- **H** &nbsp; [Sensitivity to local interactions at fixed temperature](quenches.pdf#nameddest=study.thermal-quenches) · [source](quenches/thermal-quenches.tex)

### What can a local probe learn about distant couplings?

- **Def** &nbsp; [Scattering and thermal differences at a local defect](quenches.pdf#nameddest=study.defect-quench) · [source](quenches/defect-quench.tex)
- **T** &nbsp; [Exact equivalence and reconstruction in interacting spin chains](quenches.pdf#nameddest=study.transparent-quench) · [source](quenches/transparent-quench.tex)

## Building the PDFs

With Ruby, a full TeX Live installation, Poppler and qpdf installed, run `ruby build.rb` here. It checks the [formalization table](../lean/formalization.yaml), compiles the [Potts](potts.tex) and [quench](quenches.tex) volumes together until references settle and builds the [spectrum extract](critical-potts.tex) from the same [chapters](potts/spectrum.tex). Only after all checks have passed are the three PDFs replaced.

The chapter links in this guide use named PDF destinations. If a viewer opens the first page, select the chapter in the contents. Keep the two volumes together to follow links between them. The [Lean guide](../lean/README.md#from-a-numbered-statement-to-lean) explains how to update the margin links and theorem tables after changing a statement.
