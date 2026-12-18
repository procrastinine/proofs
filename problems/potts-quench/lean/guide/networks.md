# Finite ferromagnetic networks

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

A connection between two vertices of a random-cluster sample can be detected by two centred colour measurements. In the quantum problem one first works on a finite stack of time slices and then takes the limit of that representation.

## Boundary conditions and the finite Potts graph

The [boundary comparison paper](../../manuscript/conformal-potts.pdf#nameddest=study.potts-boundaries) uses finite random-cluster laws before passing to a fine time mesh. The definitions in `Quench.FK` allow arbitrary finite vertex and edge sets, including parallel edges and loops. In [FK.Wire](../Quench/FK/Wire.lean), a partition of the vertices specifies existing identifications, and opening edges adds their identifications by taking a lattice supremum. Connected components are the elements of the resulting quotient. [FK.Model](../Quench/FK/Model.lean) assigns a configuration its product of open-edge odds times \(q\) raised to the number of components, including isolated vertices. The cluster weight \(q\) can be any real number at least one, and the edge odds are nonnegative.

When two vertices are identified, the probability weights change and paths can use the new wire. [FK.Merger](../Quench/FK/Merger.lean) proves the merger density, the two contributions to the change in connection probability, and reciprocity. [FK.Reveal](../Quench/FK/Reveal.lean) derives the law conditional on the answer at one edge, both finite-energy bounds and the exact affine occupation identity used for the square lattice. From the smaller graph with that edge deleted, [FK.Order](../Quench/FK/Order.lean) proves stochastic order for simultaneous increases of the odds and the boundary partition, and positive association of arbitrary increasing tests.

[FK.Cut](../Quench/FK/Cut.lean) proves the domain Markov property by splitting the sum over edge subsets into the two parts of the graph. In [FK.Restriction](../Quench/FK/Restriction.lean) the induced partition restricts to the chart with its own vertex and edge labels. [FK.Coupling](../Quench/FK/Coupling.lean) gives an ordered coupling of the two full configurations, even when an increasing density is applied to the upper law. [FK.Disclosure](../Quench/FK/Disclosure.lean) represents an ordered boundary change on the cut at cost one. To retain every identical exterior answer with its lower-law probability, use the full lower law in the change of the induced partition at fixed edges. The change of the edge law with the upper partition rule held fixed has another ordered representation of mass one. This gives a total cost of two for the disclosure in Section 8. For a single new wire, `Model.remote` in [FK.Remote](../Quench/FK/Remote.lean) bounds the cost by the probability that both ends reach the cut plus \(q-1\) times their original connection probability. This is the first disclosure in the remote estimate. It works on arbitrary finite graphs. The subsequent geometric estimates require buffered planar crossings.

In [FK.Colour](../Quench/FK/Colour.lean), colouring vertices subject to the open edges becomes independent colouring of the quotient. [FK.Spin](../Quench/FK/Spin.lean) expands a finite Potts spin sum into cluster weights, proving the product rule for arbitrarily many marked spins, the cancellation at a lone centred mark and the two-spin identity. [FK.Bond](../Quench/FK/Bond.lean) gives the normalized bond covariance. It is the covariance of the two connection tests plus \(1/(q-1)\) times the probability that two distinct clusters both visit both pairs. This includes the term arising from direct use of a new identification.

For a local matrix insertion [FK.Split](../Quench/FK/Split.lean) uses separate vertices for the two sides of the cut. `Model.matrix_insertion` takes the ratio of the spin sum with the specified real matrix to the spin sum with the identity. It expresses this ratio as the intact random-cluster expectation of the test on the split graph. The test is bounded by \(q\) to the number of split sites times the largest absolute entry. The spatial bond gives \(q-1\) times a connection indicator and the transverse term gives \(q-1\) times the complement of the split-site connection.

[FK.Pattern](../Quench/FK/Pattern.lean) allows every compatible spin pattern, including repeated colours, on an arbitrary set of marked vertices. [FK.Pinning](../Quench/FK/Pinning.lean) computes its exact conditional probability after identifying the vertices of each colour. For an insertion invariant under a common colour permutation, [FK.Invariant](../Quench/FK/Invariant.lean) and [FK.Exterior](../Quench/FK/Exterior.lean) reduce the conditional spin sum to a linear combination of ordinary uncoloured sums. [FK.Shield](../Quench/FK/Shield.lean) bounds the price of conditioning by association. The combined theorem `Model.pattern_bound` takes two inputs. The uncoloured normalized insertion must have absolute value at most \(L\) for the wirings produced by the exterior records and by identifying any of the marked classes. A decreasing event of probability at least \(\varepsilon>0\) must prevent the inner box from joining distinct marked classes whenever the exterior has left them separate. The absolute value under the prescribed pattern is then at most \(2^{q^2} q^q L/\varepsilon\), independently of the number of marked vertices. A surrounding dual circuit gives the second input in the paper. The proof of this finite-graph reduction does not assume that the graph is planar.

## Ordered Gibbs traces as limits of random-cluster observables

At fixed spatial size, choose a finite list of imaginary-time intervals of positive lengths \(t_i\) and a real matrix \(Y_i\) after each interval. The quantum observable in [Potts.HeatRows](../Quench/Potts/HeatRows.lean) is
\[
 \frac{\operatorname{tr}\prod_i(e^{-t_iH}Y_i)}
      {\operatorname{tr} e^{-(\sum_i t_i)H}} .
\]
The order of the matrices is fixed. In [Potts.StripPaths](../Quench/Potts/StripPaths.lean) the matrix product expands into paths with separate spin labels on the two sides of every insertion. [FK.Mesh](../Quench/FK/Mesh.lean) constructs the edges of this graph, with a choice of a horizontal or diagonal bond and a positive step size on every layer. [FK.Trace](../Quench/FK/Trace.lean) computes the finite-mesh ratio as an ordinary random-cluster mean on the graph obtained by gluing all the cuts. Its observable is the split test determined by the \(Y_i\). For a product of one-site measurements, [FK.Marked](../Quench/FK/Marked.lean) gives the product of the corresponding cluster averages. Several marks may occupy the same site and time.

In [FK.Thermal](../Quench/FK/Thermal.lean), `Mesh.thermal_fk` and `Mesh.thermal_spins` pass to the quantum trace by refining the time mesh independently of the number of sites. Each strip can use either of the two geometries. This is a limit of discrete random-cluster expectations. It does not use an identification with a continuum Poisson process or estimates uniform in the spatial size.

[FK.Observables](../Quench/FK/Observables.lean) applies these identities to a pair of one-site tests and to the connected correlation of two normalized spatial bonds. The latter converges from a sum of nonnegative terms, so the quantum correlation is nonnegative for arbitrary spatial positions and imaginary-time separations on the finite ring.

[FK.Local](../Quench/FK/Local.lean) tensors a local insertion with the identity on the other sites. This leaves a split test with a bound depending only on the local support. [FK.Open](../Quench/FK/Open.lean) gives the exact path sum between any two fixed outer spin rows, including the numerator when the operator changes the spin at the cut. [FK.Comparison](../Quench/FK/Comparison.lean) applies `Model.pattern_bound` to these two rows and passes to the mesh limit. For the imaginary-time kernel \(P(u)=e^{u(E_N-H)}\), `Mesh.heat_bound` in [Response.HeatDomination](../Quench/Response/HeatDomination.lean) gives
\[
  \|P(u)YP(u)\|_{2\to2}\le 2^{q^2}q^q L/\varepsilon .
\]
Here the real local matrix \(Y\) is invariant under simultaneous colour permutations. The norm is on the complex Euclidean space. The same two geometric inputs as above are needed on sufficiently fine meshes for every pair of endpoint rows. The operator norm step follows from entrywise domination by the heat kernel \(P(2u)\).

## Signs and comparison through a change of couplings

In [FK.EnergyOperators](../Quench/FK/EnergyOperators.lean) the quantum Hamiltonian is the negative sum of spatial exchanges \(B_{ij}=q\delta_{a_i,a_j}-1\) and transverse terms \(T_i\) which change the colour at \(i\) to any different colour with weight one. Their local split tests are identified exactly. A useful convention is to orient the transverse observable as \(-T_i\), so that both measurements favour equality.

Consider two cuts in a finite graph. Let \(Z,Z_a,Z_b,Z_{ab}\) be its partition functions when neither, one or both of two distinguished pairs are identified. [FK.Determinant](../Quench/FK/Determinant.lean) proves \(ZZ_{ab}-Z_aZ_b\ge0\). At a spatial probe all sites are glued and the two tests of the distinguished pair for the identity and the measurement are \(1,q\delta-1\). At a transverse probe all other sites are glued and the tests are \(\delta,\delta-1\). Their coefficient determinants are \(q,1\), respectively. [FK.Probe](../Quench/FK/Probe.lean) and [FK.Signs](../Quench/FK/Signs.lean) show how these factors multiply the partition determinant to give a nonnegative connected numerator. [FK.Filters](../Quench/FK/Filters.lean) extends the inequality to positive linear combinations with arbitrary scalar offsets. [FK.QuantumSigns](../Quench/FK/QuantumSigns.lean) applies this argument to the quantum ring.

In fact the interactions can be on any finite network. In [FK.Network](../Quench/FK/Network.lean), the exchange coupling at each edge and the transverse coupling at each site are independent nonnegative numbers. [FK.NetworkPaths](../Quench/FK/NetworkPaths.lean) proves the inequality even when \(L=e^{-uH_A}\), \(R=e^{-vH_B}\) are formed from different such Hamiltonians and \(u,v\ge0\). In the connected trace
\[
 \frac{\operatorname{tr}(L X R Y)}{\operatorname{tr}(LR)}
   -\frac{\operatorname{tr}(LXR)\operatorname{tr}(LRY)}{\operatorname{tr}(LR)^2}
\]
the signs are nonnegative for \(B,B\) and \(T,T\), and nonpositive for \(B,T\) and \(T,B\). [Matrices.HeatOrder](../Quench/Matrices/HeatOrder.lean) and [FK.NetworkOrder](../Quench/FK/NetworkOrder.lean) give positivity of the denominator. [FK.Quench](../Quench/FK/Quench.lean) varies the length \(s\) of the \(H_A\) interval with the total length \(\beta\) fixed. The derivative of \(\operatorname{tr}(L X R)/\operatorname{tr}(LR)\) is the connected trace with \(Y=H_B-H_A\). Thus when \(A\) has larger exchange and smaller transverse fields than \(B\), this measurement is increasing in \(s\) for every positive combination of exchanges and negative transverse terms, with arbitrary centering. Its endpoint values give the comparison of the Gibbs states. These are imaginary-time inequalities.

[FK.Products](../Quench/FK/Products.lean) allows arbitrary finite products of such evolutions on either side. Thus [FK.Replacement](../Quench/FK/Replacement.lean) compares a change of the Hamiltonian on any chosen interval of the circle, keeping the other intervals fixed. In [FK.Profile](../Quench/FK/Profile.lean) put the measurement inside the region with the stronger exchange. Its expectation increases as either interface recedes at fixed total imaginary time, and lies between the two homogeneous Gibbs measurements. [FK.Envelope](../Quench/FK/Envelope.lean) compares signed measurements. If \(X\pm F\) and \(Y\pm G\) are oriented then \(|C(F,G)|\le C(X,Y)\) for the connected trace above. Under the same growth of the stronger interval, the change in \(F\) has absolute value bounded by the change in \(X\). One can take \(X=B_{ij}-T_i\) and \(F=B_{ij}+T_i\).

When all site fields are positive, [FK.Ground](../Quench/FK/Ground.lean) constructs a positive ground vector even if the spatial graph is disconnected. On the uniform critical ring, `Ground.ofVacuum` uses the earlier `Potts.Vacuum`. [Matrices.PositiveProjection](../Quench/Matrices/PositiveProjection.lean) proves convergence of a positive semigroup to its stationary rank-one projection by subtracting a fixed positive multiple of that projection at unit time. In [FK.Cold](../Quench/FK/Cold.lean) this gives the pure-state limit of the finite-temperature profile. [FK.GroundQuench](../Quench/FK/GroundQuench.lean) proves the corresponding monotonicity and signed comparison after that limit. In particular, for \(v(t)=e^{-tH_A}\Omega_B\), the ratio \(\langle v(t),Xv(t)\rangle/\|v(t)\|^2\) increases from the old ground measurement to the new one for every oriented \(X\), provided \(H_B-H_A\) is oriented. The argument also allows the two times on either side of \(X\) to tend independently to infinity. No uniform spectral gap or real-time monotonicity is asserted.

## Uniform magnetization and the first excited level

[FK.Exploration](../Quench/FK/Exploration.lean) compares two wirings which
may differ inside a single component of the larger wiring. Outside that
component a connection test can change by at most its probability of
reaching the component in the upper law. [FK.WireBound](../Quench/FK/WireBound.lean)
combines this exploration with the exact merger density. For real
cluster weight at least two, `Model.connectivity_cov` bounds a pair
of connection tests by the sum of just two cross-probabilities.
[FK.PartitionCov](../Quench/FK/PartitionCov.lean) uses association to
control both signs of a test by the change in its induced partition.
[FK.ColourBlocks](../Quench/FK/ColourBlocks.lean) proves conditional
independence of colours on two disjoint sets of components.
Together these give `Model.spin_mixing` in [FK.Mixing](../Quench/FK/Mixing.lean)
for arbitrary bounded functions of two lists of spins. Its prefactor
is two plus twice the product of the list sizes, times the sup norms.
The remaining sum of cross-probabilities equals a collective spin
covariance divided by the single-colour variance, as proved in
[FK.Magnetization](../Quench/FK/Magnetization.lean).

For any two diagonal insertions at the cuts,
[FK.MatrixMixing](../Quench/FK/MatrixMixing.lean) derives the same estimate
for the unnormalised connected trace. [FK.HeatMixing](../Quench/FK/HeatMixing.lean)
passes to products of heat kernels of possibly different ferromagnetic
Potts Hamiltonians on a finite network. With all transverse fields
positive, one of the arcs may be replaced by its ground projection.
[FK.GroundMixing](../Quench/FK/GroundMixing.lean) divides any excited
vector by the positive ground vector to obtain a diagonal insertion.
The resulting bound is uniform over all positive propagation times,
although the vector-dependent constant need not be uniform in size.
[Matrices.HeatLeading](../Quench/Matrices/HeatLeading.lean) extracts the first spectral
component of a nonzero vector. In [FK.Gap](../Quench/FK/Gap.lean),
`Network.Ground.first_exists` proves that for every nonempty finite
network, integer q at least two, nonnegative exchanges and positive
site fields, the sum of any nonzero centred one-colour function over
all sites has nonzero overlap at the first excitation of the full
Hamiltonian. It also supplies the long-time limit after factoring out
the first exponential.
