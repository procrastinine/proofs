# Four colours and the critical Bethe equations

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

For a four-colour ring with unit couplings, [the ground energy](../ComparatorChallenges/FourGroundEnergy.lean) has bulk density \(2-8\log 2\) and vacuum correction \(\pi^2/(6N)+o(1/N)\), subtracted from the bulk term. [The first gap](../ComparatorChallenges/FourGap.lean) is \(\pi^2/(4N)+o(1/N)\). Its multiplicity is three by [the finite-ring theorem](../ComparatorChallenges/PeriodicLevels.lean), which applies to any integer number of colours \(q\ge2\).

The proof of the two constants in [Pairings.Endpoint](../Quench/Pairings/Endpoint.lean) starts from the Hamiltonian. A change of basis reduces the two energies to the lowest levels of an arrow chain at two twists, zero and a half-turn. There are two questions about this reduction. Do the Bethe equations select those levels, even at the endpoint where a loop weight vanishes? How accurately does the infinite-volume root density account for a finite sum?

## Finding the roots

A root configuration gives a counting function which jumps at each rapidity. In [System](../Quench/Rapidities/System.lean), `Good` requires strict order, the equations and a bound on the discrepancy between this staircase and its smooth approximation. [Angle](../Quench/Rapidities/Angle.lean) measures twists in turns, while [Removable](../Quench/Rapidities/Removable.lean) and [Analytic](../Quench/Rapidities/Analytic.lean) continue the functions of the anisotropy through the rational endpoint. This step matters at four colours, where the endpoint itself is needed.

For each fixed size the roots stay in a compact set on compact subintervals of the open twist interval. A positivity argument gives a nonsingular Jacobian, and the crossing estimate ensures that the staircase bound persists locally. In [Continuation](../Quench/Rapidities/Continuation.lean), compactness and local uniqueness then show that the region with a unique solution is open and closed. The calculation starts at [the free point](../Quench/Rapidities/Free.lean). In [Roots](../Quench/Rapidities/Roots.lean), `roots_unique` refers to uniqueness within the staircase bound. The resulting [candidate eigenvalue](../Quench/Rapidities/Candidate.lean) is locally analytic.

## Selecting the energy

[Waves.Action](../Quench/Waves/Action.lean) checks the coordinate equation, including contacts and the bond across the cut. [Waves.Cayley](../Quench/Waves/Cayley.lean) applies it to the solutions of the Bethe equations. A coordinate wave could vanish, in which case the equation by itself would say nothing about the spectrum. At the free point, [the sine product](../Quench/Waves/Free.lean) gives a nonzero wave. This suffices to continue the zero of the characteristic determinant in [Eigenvalue](../Quench/Waves/Eigenvalue.lean). For the untwisted chain, positivity selects the level throughout the critical interval in [Selection](../Quench/Pairings/Selection.lean).

To follow the level as the twist varies at the isotropic point, we project onto states indexed by pairings with a marked cut. Only pairings reachable from a short-bond reference state are needed. [Reset](../Quench/Pairings/Reset.lean) constructs a return path, and [Action](../Quench/Pairings/Action.lean) proves the matrix identity between oriented pairings and arrows. In [Projection](../Quench/Pairings/Projection.lean) it gives a positive eigenvector for open twists. At a half-turn, a winding loop has weight zero. [Overlap](../Quench/Pairings/Overlap.lean) finds a nonzero component on the reference state, so comparison from the interior in [Endpoint](../Quench/Pairings/Endpoint.lean) proves the required extremal property even if the endpoint matrix is reducible.

## Evaluating the finite sum

For the counting argument, [Counting](../Quench/Rapidities/Counting.lean) specifies which properties of a scattering kernel and a staircase are needed. Testing the phase against the derivative of the density gives a primitive whose endpoint values cancel the jumps at roots. The resulting estimate on compact intervals gives weak limits for the first and second moments of the error. Symmetrization reduces the quadratic correction to an absolutely integrable kernel.

The conclusion `Fills.bare_limit` allows a moving twist. Uniformity follows by taking subsequences and needs no continuity of the roots at the half-turn. Applied to the eigenvalues identified above, this is the estimate used in `Quench.Bethe.Pairings.four_energies`.

## Above four colours

An exponentially small splitting needs a different estimate. [The massive calculation](../Quench/Massive.lean) controls the Fourier error for a displaced grid. In [Displacement](../Quench/Massive/Displacement.lean), `dressed_error` assumes the grid relation and an analytic strip bound on the displacement. Those hypotheses and the identification of the spectral branch for \(q>4\) are additional parts of Chapter Y. See the [statement table](../formalization.yaml) for their status.
