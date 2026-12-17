# Periodic transfer matrices

[Guide to the statements](../STATEMENT.md) · [Verification](../README.md#checking-the-proofs)

A row of local interactions can be used to propagate in space as well as in imaginary time. Here are the conventions for this comparison and the bounds that survive a change in the number of colours.

## A periodic Potts row

The quantities in this section are in `Quench.Potts`. A site set \(J\) and a colour set \(C\) are finite, \(q=|C|\), and a permutation \(s\) gives the successor of each site. A single cycle is the usual periodic chain. The number of sites can be arbitrary. In the colour basis the transfer at constant weight \(r\) is

\[
 T(r)_{b,a}=\prod_{i\in J}
 (\delta_{a_i b_i}+r)(1+q r\delta_{a_{s(i)} b_i}).
\]

* [Potts.Exchange](../Quench/Potts/Exchange.lean) treats two arbitrary lists of weights in place of the two occurrences of \(r\). A common increment \(d\ge0\) obeys \(v=u+d(1+qu+quv)\) for each pair of old and new weights. The identity `exchange` interchanges the increment on two staggered rows. [Potts.Angles](../Quench/Potts/Angles.lean) verifies this relation for
  \[
    r(x)=\frac{\sin(\lambda x)}{2\cos\lambda\sin(\lambda(1-x))},
    \qquad q=(2\cos\lambda)^2,\quad 0\le\lambda<\pi/2 .
  \]
  For \(\lambda=0\), the definition is \(x/(2(1-x))\). The theorem `exchange_angles` uses the interval \(0\le x\le x+t<1\).
* In [Potts.Transfer](../Quench/Potts/Transfer.lean) all homogeneous nonnegative weights commute. For \(q r r'=1\), the transpose is \((qr^2)^{|J|} S^{-1} T(r')\), with \(S|a\rangle=|a\circ s\rangle\). The matrix `shift` denotes \(S^{-1}\). These identities also prove commutation with transposes for positive weights.
* [Potts.Generator](../Quench/Potts/Generator.lean) defines \(H\) explicitly in the colour basis. Each summand is twice the identity minus \(q\) times the indicator that the two adjacent colours agree and minus the all-ones matrix on one site. It proves \(T(0)=I\), \(T'(0)=2|J|I-H\) in the weight variable, and `H_commute`. The derivative \(h=r'(0)\) fixes \(v=\pi/(2h)\), giving \(2,3\sqrt{3}/2,\pi\) for \(q=2,3,4\) respectively. The identification of this normalization with a speed in the infinite chain uses the later arguments in the paper.
* [Matrices.Perron](../Quench/Matrices/Perron.lean) proves existence of a positive eigenvector and simplicity at its eigenvalue by maximizing a componentwise lower bound on the simplex. [Matrices.Balanced](../Quench/Matrices/Balanced.lean) proves a quadratic form estimate and a contraction estimate from a common positive left and right eigenvector. [Potts.Vacuum](../Quench/Potts/Vacuum.lean) constructs a common vector for all rows, proves translation invariance and proves both stationarity and the ground-state inequality \(y^T H y\ge E_0 y^T y\) for all real \(y\). No choice of the scale of this vector affects the normalization.
* Divide by the common positive eigenvalue to get \(U(r)\), and set \(A(r)=S^{-1}U(r)^2\). In [Potts.Pair](../Quench/Potts/Pair.lean), `Vacuum.reflection` gives \(U(r(x))^T=S^{-1}U(r(1-x))\) and \(A(r(x))^T=A(r(1-x))\) for interior \(x\). The contraction inequalities use the ordinary real Euclidean norm. [Potts.Pressure.Endpoint](../Quench/Potts/Pressure/Endpoint.lean) proves the entrywise derivative
  \[
    S\,\frac{d}{dx} A(r(x))\bigg|_{x=0}=-2h(H-E_0I).
  \]

In these files \(T,U,A\) take a weight as their argument, whereas the [paper](../../manuscript/potts.pdf#nameddest=study.potts-spacetime) uses the angle parameter \(x\). The formulas for complementary angles are interior identities. The unnormalized weight is singular at \(x=1\).

## From a finite Potts ring to its propagation energies

For a finite alphabet with at most four colours, [Potts.FiniteRing](../Quench/Potts/FiniteRing.lean) sets \(\lambda=\arccos(\sqrt q/2)\). For \(N>0\), `ring_speed` and `ring_energy` give
\[
 E-E_{0,N}\ge v\left(|1-e^{ip}|-\frac{q-1}{2N}\right),\qquad
 0\le Ne_\infty-E_{0,N}\le\frac{(q-1)v}{2N}.
\]
Here \(e_\infty\) is defined from the finite ground energies, \(p\) is the momentum of a common eigenvector and \(v=\pi/(2r'(0))\). The existence of a simultaneous orthonormal basis with the speed inequality is `speed_basis` in [Potts.FiniteSpeed](../Quench/Potts/FiniteSpeed.lean). For \(N\ge2\), `Vacuum.insertion` in [Potts.VacuumDefect](../Quench/Potts/VacuumDefect.lean) bounds the excess of the energy increment above \(e_\infty\) by \(9(q-1)v/(2N^2)\).

To compare propagation on the square lattice to imaginary time in the quantum chain, let \(A\) be the square of the transfer at angle \(1/2\), divided by the squared vacuum eigenvalue, with the translation undone. For every positive integer \(k\), `ring_operator` gives a Euclidean operator norm bound
\[
 \left\|A^k-\exp\{-k(H-E_{0,N})/v\}\right\|
 \le C\left(27/k^2+k/N^3\right).
\]
The constant is explicit in [Potts.CubicPowers](../Quench/Potts/CubicPowers.lean) and the proof uses the whole configuration space. No pressure identity, spectral gap or critical exponent is a premise of these results. These statements concern finite rings. The dependence of a response on the temperature in an infinite chain requires further arguments.

### How the normalization is fixed

The first step controls the analytic continuation of every transfer eigenvalue. [Potts.Analytic.StripInversion](../Quench/Potts/Analytic/StripInversion.lean) proves the Euclidean operator norm estimate `Inversion.strip_inversion` of Lemma `lem:invert` in [the finite-ring paper](../../manuscript/potts.pdf#nameddest=study.potts-thermal). Two factors per site vanish in the auxiliary remainder at zero. After division by the corresponding power of the tangent, a boundary estimate applies throughout the strip. [Potts.EntireRow](../Quench/Potts/EntireRow.lean) uses homogeneous weights to remove the apparent poles of a row.

To separate the extensive part of a logarithm, [Potts.Pressure.SineField](../Quench/Potts/Pressure/SineField.lean) constructs an analytic function from Euler's product, including a separate formula for \(\lambda=0\). [Potts.StripCorrection](../Quench/Potts/StripCorrection.lean) bounds the finite error using a rational function of \(\sin(\pi s)\). The normalized eigenvalues contract on \(0\le\Re s\le1\) by [Potts.BandContraction](../Quench/Potts/BandContraction.lean).

One still needs to prove that the extensive part is attained by the ground vector. At constant output colour the two sets of local factors can be reordered independently. This gives a polynomial with nonnegative coefficients in [Potts.Pressure.VacuumPolynomial](../Quench/Potts/Pressure/VacuumPolynomial.lean). Each factor is positive on the vertical line through \(1/2\). On compact sets strictly inside the inversion strip, [Potts.Pressure.PressureFloor](../Quench/Potts/Pressure/PressureFloor.lean) and [Potts.Pressure.PressureInterior](../Quench/Potts/Pressure/PressureInterior.lean) give a lower bound and exclude zeros. [Potts.Pressure.PressureDisc](../Quench/Potts/Pressure/PressureDisc.lean) combines the polynomial with the Harnack and disc estimates of [Potts.Analytic.PickDisc](../Quench/Potts/Analytic/PickDisc.lean) and [Potts.Pressure.DiscRecovery](../Quench/Potts/Pressure/DiscRecovery.lean) to compare the two regions. A minimum modulus argument in [Potts.Pressure.PressureMinimum](../Quench/Potts/Pressure/PressureMinimum.lean) then gives the lower bound on the middle line. Thus `Pressure.matches` in [Potts.Pressure.PressureLimit](../Quench/Potts/Pressure/PressureLimit.lean) proves the pressure limit of Lemma `lem:bulk` for any analytic normalization with the stated boundary and growth properties.

[Potts.Pressure.PressureSlope](../Quench/Potts/Pressure/PressureSlope.lean) applies the limit along multiples of any fixed length to bound the derivative at zero. This identifies the speed and gives a bound on the ground energy at every length. The theorem `critical_calibration` constructs the analytic data used by the estimates below directly from the alphabet.

### The cubic error

The two-row eigenvalue on a line is `RowLine.pairRow` in [Potts.RowPair](../Quench/Potts/RowPair.lean). Write \(e=(E-E_{0,N})/v\), \(a=A_\chi(1/2)\) and \(m=\max(1/N,\min(e,1-a))\). For fixed \(B\) and sufficiently small \(m\), the logarithm of the eigenvalue equals
\[
             -e\sin(\pi s)-ip\cos(\pi s)+O_B(m^3)
\]
on \(0\le\Re s\le1,\ |\Im s|\le B\). The theorem `Calibrated.phase` in [Potts.RowPhase](../Quench/Potts/RowPhase.lean) constructs the analytic logarithm. In [Potts.CubicDispersion](../Quench/Potts/CubicDispersion.lean), `Phase.derivative` bounds the error after any specified number of derivatives, `Calibrated.dispersion` compares \(-\log a\) with \(e\), and `Calibrated.cubic` combines the bounds under a cutoff on either propagation energy. These implications include positivity of \(a\) in the indicated range.

To see why the error is cubic, [Potts.StripWindow](../Quench/Potts/StripWindow.lean) first excludes zeros in a rectangle whose height grows as \(\log(1/m)/\pi\). Removing the finite correction makes the logarithm nearly change sign after one horizontal step, by [Potts.LogSeam](../Quench/Potts/LogSeam.lean). [Potts.Analytic.EndWeight](../Quench/Potts/Analytic/EndWeight.lean) controls the two horizontal ends. A contour argument in [Potts.Analytic.SineInterpolation](../Quench/Potts/Analytic/SineInterpolation.lean) and [Potts.Analytic.SineProjection](../Quench/Potts/Analytic/SineProjection.lean) then leaves only the first harmonic up to a cubic error. [Potts.LogPhase](../Quench/Potts/LogPhase.lean) fixes its coefficients from momentum and energy. Subtracting the corresponding vacuum expression gives the relative phase above.

### Traces and the first excitation

In [Matrices.TraceComparison](../Quench/Matrices/TraceComparison.lean), `Quench.TraceBound.power` applies to any finite family of analytic contractions \(f_j\) on \(0\le\Re z\le a,\ |\Im z|\le Y\) with \(f_j(0)=1\) and \(f_j'(0)=-D_j\) real. If a weighted sum \(\sum_j w_j |f_j(a+iy)|^k\) is at most \(C\) on the far edge and \(w_j\ge0\), then
\[
 \sum_j w_j\exp(-tD_j)\le C,\qquad t=k\frac{\sinh(\pi a/(2Y))}{\pi/(2Y)}.
\]
A single analytic sum and the sign of its inward derivative suffice. There is no condition on the zeros of the functions. [Potts.RowMiddle](../Quench/Potts/RowMiddle.lean) shows that the paired eigenvalues on \(\Re s=1/2\) are nonnegative, and [Potts.RowRotation](../Quench/Potts/RowRotation.lean) exchanges the two lengths exactly in the trace.

For the first gap, [FK.Gap](../Quench/FK/Gap.lean) proves that a nonzero centred uniform spin has a component in the first excited space of a finite ferromagnetic Potts network with strictly positive transverse fields. The theorem `Vacuum.first_charge` in [Potts.RowCharges](../Quench/Potts/RowCharges.lean) finds a common eigenline at the gap with zero momentum and a nonzero overlap for each nontrivial cyclic colour charge. For the three-state ring, `Three.Spectral.charged_gap` in [Three.First](../Quench/Three/First.lean) therefore allows an estimate for charged levels to control every positive excitation energy.

## A microscopic pressure comparison on periodic rings

[Matrices.HeatProduct](../Quench/Matrices/HeatProduct.lean) proves a product formula for a complete unital real normed algebra with unit of norm one. If \(n(A_n-1)\to G\) in norm then \(A_n^n\to\exp G\). In [Potts.Mesh](../Quench/Potts/Mesh.lean) the rectangular row with edge odds \(qd\) and \(1/d\), after absorbing a factor \(d\) for each vertical edge, has the same first derivative as the diagonal transfer \(T(d)\). With \(d=t/n\), each sequence of products converges to `Potts.rawHeat`, which is \(\exp(tG)\) for \(G=2N I-H\).

[Potts.Column](../Quench/Potts/Column.lean) exchanges the two directions of a finite periodic spin array. It uses `ringProduct_trace` and constructs an explicit Gram factorization of the spatial transfer, also for unequal time steps. [Matrices.GramTrace](../Quench/Matrices/GramTrace.lean) bounds traces of powers using that factorization. In [Matrices.HeatEigen](../Quench/Matrices/HeatEigen.lean) the eigenvector constructed in [Potts.Vacuum](../Quench/Potts/Vacuum.lean) bounds the heat trace from above and below. [Potts.RingEnergy](../Quench/Potts/RingEnergy.lean) passes to the mesh limit and then compares the lowest energies. `Vacuum.energy_multiples` proves \(mE_{0,N}\le E_{0,mN}\) for arbitrary positive \(N,m\). Thus \(E_{0,N}\le Ne_\infty\) given convergence of the energy per site, the upper bound used in Section 3 of the [finite-ring paper](../../manuscript/potts.pdf#nameddest=study.potts-thermal).

The thermodynamic limit follows directly from these finite meshes. In [Potts.RingConcavity](../Quench/Potts/RingConcavity.lean) the same Gram factor gives log convexity of the partition functions for consecutive ring lengths. Thus the ground energy is concave as a function of length. [Potts.BulkCost](../Quench/Potts/BulkCost.lean) combines discrete concavity, the comparison with the doubled ring and a linear upper bound. For the Potts ring, [Potts.RingBulk](../Quench/Potts/RingBulk.lean) proves
\[
  E_N/N \ \le\ e_\infty\ \le\ E_{N+1}-E_N .
\]
Both sides converge to \(e_\infty\), the first from below and the second from above. The finite-size correction \(Ne_\infty-E_N\) decreases. If \(N(Ne_\infty-E_N)\le B\) for all \(N\), then the excess insertion energy satisfies \(N^2(E_{N+1}-E_N-e_\infty)\le 9B\) for \(N\ge 2\).

[Matrices.PottsHeat](../Quench/Matrices/PottsHeat.lean) identifies `Potts.heat` with the matrix exponential of \(t(EI-H)\) and with the scaled rectangular mesh limit. Choosing \(E=E_N\) gives a contraction fixing the strictly positive ground vector. [Potts.RingFreeEnergy](../Quench/Potts/RingFreeEnergy.lean) proves that \(-\log Z_N(\beta)\) has the same discrete concavity, doubling inequality and thermodynamic limit per site. As \(N,\beta\to\infty\) jointly, \(-\log Z_N(\beta)/(N\beta)\to e_\infty\) without a restriction on their relative rates.

## Marked rows and spatial decay

For a periodic row, [Potts.RowMagnet](../Quench/Potts/RowMagnet.lean) and
[Potts.RowFirst](../Quench/Potts/RowFirst.lean) resolve a first magnetic component in
a joint basis of the transfer matrices, the colour permutation and
translation. For a colour cycle on q states with q at least two,
[Potts.RowCharges](../Quench/Potts/RowCharges.lean) gives a first excitation at zero
momentum in each prescribed nontrivial character. Its overlap with
the corresponding uniform spin is nonzero. In the three-state
notation, `Three.Spectral.charged_gap` in
[Three.First](../Quench/Three/First.lean) supplies a positive charged gap
bounded above by every positive gap of the row. There is no estimate
of its dependence on the circumference in this argument.


A scalar power on each row is restored explicitly in
[Potts.RowRotation](../Quench/Potts/RowRotation.lean) when the two periods are
exchanged for a vacuum-normalized complex pair transfer. The same
rotation in [Potts.Twist.Marks](../Quench/Potts/Twist/Marks.lean) permits commuting
colour seams and two arbitrary spin functions at even vertices,
including coincident points.
[Potts.RowTwoRotation](../Quench/Potts/RowTwoRotation.lean) proves that for the
ordinary normalized transfer, the scalar factor cancels between
the two-mark numerator and the unmarked partition sum. This is the
finite torus identity before a large-volume or low-temperature limit.


For the quantum chain, [Potts.Columns.Marks](../Quench/Potts/Columns/Marks.lean)
transposes the rectangular array with two specified marks. In
[Potts.Columns.Heat](../Quench/Potts/Columns/Heat.lean), `Spatial.transfer` is one
positive semidefinite matrix for all circumferences at each fixed
mesh. Refining the two time arcs independently in their spacings
preserves the exact thermal angle, including a zero arc. The resulting
traces converge to the finite-ring partition sum and marked trace
with any choice of the energy per site.


The cost of a finite exterior can be estimated from unmarked rings.
[Matrices.GramSpectrum](../Quench/Matrices/GramSpectrum.lean) and
[Matrices.GramDecay](../Quench/Matrices/GramDecay.lean) bound the spectral tail of a
positive semidefinite transfer by the squared trace at length n divided
by the trace at 2n, minus one. [Matrices.GramForms](../Quench/Matrices/GramForms.lean)
and [Matrices.GramBoundary](../Quench/Matrices/GramBoundary.lean) apply this bound to
two diagonal insertions.
[Matrices.GramMinorization](../Quench/Matrices/GramMinorization.lean) proves a gap from
entrywise comparison to a rank-one kernel, including possible zero
rows. For the physical transfer the comparison factor is the exponential
of q times the inverse temperature, uniformly in the discretization
and angle, by [Potts.Columns.Minorization](../Quench/Potts/Columns/Minorization.lean).
[Potts.ColumnRatio](../Quench/Potts/ColumnRatio.lean) passes the ratio to the quantum
chain, while [Potts.Columns.Symmetry](../Quench/Potts/Columns/Symmetry.lean) shows the
vanishing of centred one-point traces.
[Potts.Columns.Comparison](../Quench/Potts/Columns/Comparison.lean) compares arbitrary
large rings and [Potts.Columns.Line](../Quench/Potts/Columns/Line.lean) proves existence
of the thermal pair in infinite volume at every finite inverse
temperature, for all integer colour counts. When the quantum ratio
`Spatial.ratio` is less than one at n, `Spatial.line_error` and
`Spatial.line_decay` give explicit exponential estimates on the scale
n. This test by itself need not give a scale linear in inverse temperature.


[Potts.Columns.Monotone](../Quench/Potts/Columns/Monotone.lean) makes the same test
monotone in the positive circumference and independent of the
chosen energy origin. Its geometric improvement between lengths
n and m is bounded by the square of one plus the ratio at n raised
to the integer part of m/n, minus one.


[Matrices.GramShorten](../Quench/Matrices/GramShorten.lean) and
[Matrices.GramWindow](../Quench/Matrices/GramWindow.lean) estimate a repeated diagonal
insertion on a shorter ring, also after restricting either arc to
any set of spectral indices. For a centred observable this separates
the two terms involving the vacuum and the excited remainder.
[Matrices.GramPaths](../Quench/Matrices/GramPaths.lean) identifies the window trace with
a squared average over a periodic path.
[Potts.Torus.SquareTransfer](../Quench/Potts/Torus/SquareTransfer.lean) uses the self-dual
Potts transfer at arbitrary positive scalar normalization. The
vacuum growth fixes the cost of shortening either period in
[Potts.Torus.SquareWindow](../Quench/Potts/Torus/SquareWindow.lean). Translation invariance in
[Potts.Torus.SquareAverage](../Quench/Potts/Torus/SquareAverage.lean) identifies the full block
with the unnormalized susceptibility and proves the Jensen lower
bound for every smaller block, including contacts.

## From the row to a response

[Response.Sparse](../Quench/Response/Sparse.lean) and [Response.RowLimit](../Quench/Response/RowLimit.lean) prove the propagation of a power test and the regular variation conclusion from the specified ratio comparisons. [Response.Boundary](../Quench/Response/Boundary.lean) treats a separate way of comparing observables. A common positive contribution and an estimate on the mass still requiring comparison give a contraction. Iterating it across geometric scales proves convergence to one calibration coefficient. The planar probability estimates producing these hypotheses are in [the boundary paper](../../manuscript/conformal.pdf#nameddest=study.potts-boundaries).

For the energy response, [Response.Neutral](../Quench/Response/Neutral.lean), [Response.NeutralFourier](../Quench/Response/NeutralFourier.lean) and [Response.NeutralTest](../Quench/Response/NeutralTest.lean) give a direct real-variable test. The theorem `Neutral.spacelike_exclusion` uses the integral in [Section 12 of the response paper](../../manuscript/quenches.pdf#nameddest=theorem.R.12.1). The integer coefficients must be nonnegative, symmetric and missing chiral level one. The other family can have arbitrary coefficients with offset \(2/5\). Lean checks the two integrations, the sign at every pair of levels and the conclusion that vanishing of the limiting integral forces all nonconstant integer coefficients to vanish. Passing from distributional reality on an open square to the limiting integral uses the cutoff argument on paper.
