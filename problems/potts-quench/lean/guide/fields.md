# From conformal weights to local observables

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

Counting energy levels gives information about the possible dimensions of fields. A statement about local products also needs their matrix elements. This part of the formalization gives implications from specified stress, spin and comparison data and some of the finite identities used to fix the overall normalization.

## Chiral modes and four spin insertions

In [Fields.Virasoro](../Quench/Fields/Virasoro.lean) the starting point is a family of linear maps on a common complex inner product space. They obey the Virasoro commutator with real central charge \(c\) and adjoint relations. A normalized highest weight vector of weight \(2/5\) implies \(c\ge4/5\). [Fields.Lowering](../Quench/Fields/Lowering.lean) and [Fields.SpinModes](../Quench/Fields/SpinModes.lean) compute the action of the first two lowering operators on the ordered descendants of a primary of weight \(1/15\). The theorem `Virasoro.Primary.charge_of_multiplicity` in [Fields.CentralCharge](../Quench/Fields/CentralCharge.lean) uses a ten-dimensional upper bound on a space containing the eleven descendants at level six. It proves \(c=4/5\) and the exact level-two and level-six null relations. It does not assume a determinant factorization.

To determine the coefficients of a four-point function, [Fields.WardStencil](../Quench/Fields/WardStencil.lean) and [Fields.SpinEquation](../Quench/Fields/SpinEquation.lean) check the action at each power and factor the level-six equation. [Fields.OrderTwo](../Quench/Fields/OrderTwo.lean) proves that the remaining fourth-order operator has no kernel on either permitted progression of powers, starting at \(-1/15\) or \(8/15\). [Fields.Crossing](../Quench/Fields/Crossing.lean) uses reflection and recursion for the real gamma function. Given the absence of mixed powers and the unit vacuum coefficient in the other channel, it determines both amplitudes. In [Fields.SpinBranches](../Quench/Fields/SpinBranches.lean), `Virasoro.SpinEquation.four_spin` combines these results to determine the two infinite coefficient arrays, including the squared spin amplitude
\[
 \Gamma(3/5)^3\Gamma(1/5)\big/\big(\Gamma(2/5)^3\Gamma(4/5)\big).
\]
The formal result takes as inputs the two equations for the arrays and the two crossing conditions with the specified connection coefficients. Deriving the chiral operators from lattice measurements, passing from null vectors to those equations, and computing the analytic connection matrix are separate arguments.

## Can spin measurements determine the energy scale?

In [What two nearby spins reveal about energy relaxation](../../manuscript/conformal-potts.pdf#nameddest=theorem.OPE.2.1), write \(G(n)\) for a spin pair at distance \(n\) and \(a(n)^2\) for a centred energy pair. A short spin pair with separation \(m\), after subtracting its mean, can be used in place of an energy mark with coefficient \(\lambda_m\). The question is what can be inferred about \(a\) and \(\lambda\) when there are limits of normalized spin correlations at fixed ratios of distances.

Lean uses \(s=\log n\), \(d=\log(n/m)\). Lattice distances can be rounded after exponentiating. In `Quench.Scales.Measurements` the input includes a positive spin pair regularly varying with exponent \(-2x\), and the covariance \(V(n,m)\) of the two short pairs at distance \(n\). It requires convergence of \(V/G(n)^2\) to a positive shape at each sufficiently large fixed \(d\), also for ratios tending to that ratio. The remaining input is a relative bound tending to zero with \(d\) on

\[
              \left|\frac{V(n,m)}{\lambda_m^2 a(n)^2}-1\right|.
\]

The two disjoint conditional estimates imply this bound by `Boxes.covariance`. The estimates themselves require the planar argument on paper. In `Measurements.energy_law` the same short pair is used twice to cancel its unknown coefficient. The limiting increments exist, are continuous and additive, and yield regular variation with exponents \(-y\) for \(a\) and \(y-2x\) for \(\lambda\). The normalized coefficient \(\lambda_m a(m)/G(m)\) converges to a strictly positive constant. The rate for the short-distance expansion of the limiting shape is in `Pairs.shape_bound`, and a fixed-factor contraction gives \(y>0\) in `Pairs.dimension_pos`.

For four colours, `Measurements.four_colours` takes the balanced collinear four-spin function and \(x=1/8\), and proves \(y=1/2\), the replacement exponent \(1/4\) and the normalized coefficient \(1/\sqrt2\). The planar height inputs and the derivation of the spin function are on paper. For arbitrary orders, `Boxes.hierarchy` uses a multilinear correlation of conditional means with operator norm at most one. It proves convergence of the energy readings and a quantitative error bound from convergence of spin words and the one-box estimate. The spaces and the multilinear form may vary freely with the lattice.

## Absolute normalization and colour twists

To compare normalizations the [paper on absolute powers](../../manuscript/conformal-potts.pdf#nameddest=study.potts-amplitudes) inserts a colour permutation around a period of the torus. The finite identities used for this comparison have both a random-cluster and a transfer-matrix formulation.

[FK.Transport](../Quench/FK/Transport.lean) works with any group acting on the
colours. A walk follows open edges and inverts the transport when it
traverses an edge backwards. The bijection `FK.Walk.colouring` allows
precisely those colours at a component representative that are fixed by
the transport around every loop.
[FK.Twist](../Quench/FK/Twist.lean) proves the partition upper bound
`FK.Model.twist_le` and allows a mark transported from the representative.
For a nontrivial involution, [FK.Involution](../Quench/FK/Involution.lean)
and [FK.Winding](../Quench/FK/Winding.lean) give the relative multiplicity
`r^K`, where `r` is the fixed fraction of colours and `K` counts
components admitting an odd loop. The marked contribution vanishes
outside the odd event at the mark.
[FK.SpinThree](../Quench/FK/SpinThree.lean) specializes this to the
transposition of colours 1 and 2. In particular `Three.spin_sandwich`
bounds the spin sum divided by the ordinary partition function above by
2/9 times the untwisted probability of odd winding at the mark. A lower bound
has the extra factor given by the probability that no further edge
opening can leave two disjoint odd clusters. The estimate uses finite
positive association. Uniform planar crossing and arm estimates remain
separate.

### A permutation across a seam

[Potts.Twist.Row](../Quench/Potts/Twist/Row.lean) equips each spatial bond with its
own colour permutation. The inhomogeneous exchange still follows from
the same local switch. [Potts.Twist.Shift](../Quench/Potts/Twist/Shift.lean) and
[Potts.Twist.Ring](../Quench/Potts/Twist/Ring.lean) specify the left shift on kets.
Its transpose occurs at the reflected parameter, and on a ring with
one seam `Twist.ring_power` gives `S^N = g`.
[Potts.Twist.Heat](../Quench/Potts/Twist/Heat.lean) takes the derivative of this
concrete transfer, including a colour permutation in the bond term of
the Hamiltonian. [Potts.Twist.Trace](../Quench/Potts/Twist/Trace.lean) and
[Potts.Twist.Torus](../Quench/Potts/Twist/Torus.lean) close a finite-time path through
a second colour permutation. On a slanted edge the time permutation
acts first. The partition comparison in
[Potts.Twist.Partition](../Quench/Potts/Twist/Partition.lean) survives the heat
limit, giving `Twist.trace_unshifted`. For every real vector y,
`Twist.ground` bounds its quadratic form by the periodic vacuum energy
times its squared norm from below.
[Potts.Twist.Mark](../Quench/Potts/Twist/Mark.lean) gives the spin traces with
a temporal or spatial transposition in the ordinary FK law. The marked
identity passes to the quantum trace by `Three.marked_heat_limit`
with the precise normalization and with any common energy origin.

For the homogeneous
polynomial transfer of [Potts.Twist.Polynomial](../Quench/Potts/Twist/Polynomial.lean),
[Potts.Twist.Cell](../Quench/Potts/Twist/Cell.lean) expands the double step
`Sᵀ T²` as a product of four-corner weights. Its two middle corners
enter symmetrically. [Potts.Twist.Exchange](../Quench/Potts/Twist/Exchange.lean)
uses that symmetry to exchange periods in a trace with a one-site
mark. The two seam permutations may be any commuting pair,
and `Twist.exchange_scaled` allows a common scalar per tile.
`Twist.exchange_physical` specializes the identity to the positive
weight row with a single colour permutation. These exact array
identities do not estimate the error of the low-energy replacement.
