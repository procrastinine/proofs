# Scalable spin squeezing in quantum magnets

[Read the manuscript](spin-squeezing.pdf) · [LaTeX source](spin-squeezing.tex) · [Lean proofs](../lean/README.md)

Can the interactions that make a magnet order also turn a polarized product of independent spins into a better sensor? The central experiment is a free quench. All spins start along one axis. A fixed Hamiltonian acts until readout, and the only data are the final collective spin measurements. Scalable squeezing means that the squared Wineland parameter tends to zero with increasing system size.

For a [square with dipolar exchange](chapters/dipolar.tex) $J_{ij}=1/r_{ij}^3$, take the axial coupling $(1-g)J_{ij}$ and $g=N^{-a}$ with $a>1/2$. Put $\gamma=N^{-1}\sum_{i<j}J_{ij}$ and $z=\gamma gt$. The minimum is asymptotic to $3^{2/3}/(2N^{2/3})$ at $z\sim3^{1/6}N^{1/3}$. Up to $z=N^{3/4}$ the cost vanishes exactly when $1\ll z\ll\sqrt N$. The proof allows open or periodic boundaries. The [Lean proof](../lean/STATEMENT.md) applies on periodic squares for $a>23/12$.

## A short route through the paper

1. Start with [the experiment and the regime table](spin-squeezing.pdf#nameddest=question) on pages 1–5. The distinction between tuning the axial coupling with size and holding it fixed determines which claims apply.
2. Read [the first minimum and the choice of detector axis](spin-squeezing.pdf#nameddest=first-minimum) on pages 18–21. The proof separates the noise present at preparation from the curvature of a collective rotation.
3. For the dipolar result, [Theorem 5.1](spin-squeezing.pdf#nameddest=dipolar) on page 36 uses the [spatial estimates](spin-squeezing.pdf#nameddest=spatial-exchange) of Chapter 4. The key additional steps are the two-site equation in Section 5.1 and the cancellation and positivity estimates in Section 5.4. These steps allow slower tuning and random axial bonds.
4. For the relation to broken symmetry, compare [the quench without thermal order](spin-squeezing.pdf#nameddest=weak-axis) in Chapter 2 with [the equilibrium equivalence](spin-squeezing.pdf#nameddest=thermal-field) in Chapter 13. The two preparations answer different questions.

## Limits of the free-quench results

In [finite-range chainsIn [finite-range chains and squares](chapters/weak-axis.tex), the anisotropy can go to zero arbitrarily slowly. The gain can then grow before a signal could cross the sample, even if thermal planar order at the same energy vanishes. The couplings are held constant during each experiment.

For a [growing spin on each site](chapters/large-spin.tex), a test on the interaction matrices decides whether the free quench squeezes throughout a growing interval. With uniform response to an axial field, the squared Wineland parameter falls as $t^{-2}$ up to times growing as a small power of the spin length. The number of sites can grow independently. In this joint limit the magnet can squeeze even when thermal order at the product energy vanishes.

**For fixed spin ½ and fixed XY exchange, scalable gain is open on the dipolar square and nearest-neighbor cube.** An initial gain of $\xi_R^2<0.82$ at a fixed time follows from the couplings on sufficiently large open squares and periodic cubes. On even periodic samples we prove thermal order at the product energy. A thermal preparation or a field ramp can exploit that order.

## How to read the results

* For the [free quench](chapters/question.tex) the initial charge distribution puts a [limit on the gain at every time](chapters/charge-limit.tex). Locality can further restrict the time to reach a given gain. An [estimate for open dipolar arrays](chapters/experiments.tex) resolves the initial decrease in noise.
* For a thermal sample, the number of [broken rotations visible to the detector](chapters/symmetry-and-squeezing.tex) determines how many directions can be squeezed when a collective preparation can [record the motion](chapters/ordered-magnets.tex). The latter chapter proves the equilibrium estimates for the two periodic magnets.
* With [only the orientation measured](chapters/orientation-release.tex), the angular velocity can have a component that the charge fails to predict. A [spectral characterization](chapters/rotation-spectrum.tex) explains how to detect it for states preserving invariant averages.
* A [weak equilibrium field](chapters/thermal-field.tex) can also select a direction. We show which zero-field fluctuations give a growing gain and how long it survives after the field is switched off. For fixed nearest-neighbor XXZ exchange in dimension at least three with positive axial repulsion, the cost is of order $\sqrt h+T$ once the field $h$ selects the direction at low temperature $T$.
* A [controlled field ramp](chapters/field-ramp.tex) starts from the fully aligned product and gives an upper bound of order $(\log N)/N$ on the cost in both periodic magnets. The field breaks the rotation symmetry during preparation.

## Reading and rebuilding

[The PDF](spin-squeezing.pdf) contains the full manuscript. To rebuild it you need [the main LaTeX file](spin-squeezing.tex) and the [chapter sources](chapters/), including the shared [notation](chapters/notation.tex), [collective estimates](chapters/collective-estimates.tex) and [references](chapters/references.tex). From this directory, run the following commands to keep temporary files out of the source tree.

```sh
build_dir=$(mktemp -d)
latexmk -pdf -outdir="$build_dir" -interaction=nonstopmode -halt-on-error spin-squeezing.tex &&
  cp "$build_dir/spin-squeezing.pdf" spin-squeezing.pdf
```

## Special cases

A [short final note](chapters/special-cases.tex) gives a counterexample to an inference from equilibrium order alone. All proofs needed for the paper are in the PDF.
