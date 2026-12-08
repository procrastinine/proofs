import Gacs.ProductBound

/-!
# Statements: Gács's theorem, the positive rates conjecture, Toom's NEC bound

Everything in this file except the two short lemmas `RemembersWith.mono` and
`GacsTheorem.toV1` is a *statement* (`def … : Prop`), not a theorem. Nothing here is assumed
anywhere in the project: there are no axioms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Gacs

section Remember

variable {S V : Type*} [MeasurableSpace S]

/-- **Remembering a field** (arXiv:math/0003117v1, intr.tex §2.4 "Remembering a few bits"):

"We will say that `Tr` remembers field `F` if there is an `ε > 0` such that for each string
`s ∈ {0,1}^{|F|}` there is a configuration `ξ_s` such that for an infinite `C`, for all
trajectories `(μ,η)` of the `ε`-perturbation `CA_ε(Tr, C)` with `η(·,0) = ξ_s`, for all `x,t`
we have `μ{η(x,t).F = s} > 2/3`."

Here the field is any function `F : S → V` (for a bit-string alphabet and a set of bit positions
`F`, take the projection onto those bits, `V = {0,1}^{|F|}`), `C = ℤ`, and the notion of
perturbation is a parameter `Pert` so that the v1 and v2 definitions can both be plugged in.
The initial condition `η(·,0) = ξ` is imposed `μ`-almost surely.

The v2 definition (Definition 3.1, long-ca-ms-24.tex lines 1382–1403) replaces the conclusion by
`μ{η(x,t).F ≠ s} < f(t) + O(ε)` with `f(t) → 0`; as printed, `ε` is fixed by the existential
quantifier, so `O(ε)` has no literal meaning there. The v2 form is not formalized. -/
def RemembersWith (Pert : Rule S → ℝ≥0∞ → Measure (History ℤ S) → Prop) (f : Rule S)
    (F : S → V) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ v : V, ∃ ξ : ℤ → S, ∀ μ : Measure (History ℤ S),
    IsProbabilityMeasure μ → Pert f (ENNReal.ofReal ε) μ → (∀ᵐ η ∂μ, η 0 = ξ) →
      ∀ (x : ℤ) (t : ℕ), 2 / 3 < μ {η | F (η t x) = v}

/-- Remembering a field against Gács's perturbation in the v2 elementary form. -/
def Remembers (f : Rule S) (F : S → V) : Prop := RemembersWith GacsPerturbation f F

/-- Remembering a field against Gács's perturbation in the v1 form. -/
def RemembersV1 (f : Rule S) (F : S → V) : Prop := RemembersWith GacsPerturbationV1 f F

/-- Remembering against a larger class of trajectories is a stronger property. -/
theorem RemembersWith.mono {Pert Pert' : Rule S → ℝ≥0∞ → Measure (History ℤ S) → Prop}
    (h : ∀ f ε μ, Pert' f ε μ → Pert f ε μ) {f : Rule S} {F : S → V}
    (hr : RemembersWith Pert f F) : RemembersWith Pert' f F := by
  obtain ⟨ε, hε, hr⟩ := hr
  refine ⟨ε, hε, fun v => ?_⟩
  obtain ⟨ξ, hξ⟩ := hr v
  exact ⟨ξ, fun μ hμ hP h0 => hξ μ hμ (h _ _ _ hP) h0⟩

theorem Remembers.toV1 {f : Rule S} {F : S → V} (h : Remembers f F) : RemembersV1 f F :=
  RemembersWith.mono (fun _ _ _ hP => hP.toV2) h

end Remember

/-- **Gács's one-dimensional non-ergodicity theorem**, discrete time, in the wording of
arXiv:math/0003117v1, Theorem 2.5 (`t.1dim.nonerg`, attributed there to Gács 1986):
"There is a one-dimensional transition function that remembers a field."

Unfolded: there are a finite alphabet `Fin n`, a radius-1 rule `f` on `ℤ`, a one-bit field
`F : Fin n → Bool`, an `ε > 0` and two initial configurations `ξ_false`, `ξ_true` such that for
every probability law `μ` on histories that is a trajectory of the `ε`-perturbation of `f`
started from `ξ_b`, and all `x, t`, `μ{F(η(x,t)) = b} > 2/3`.

A one-bit field is no loss: a rule remembering a field of `k ≥ 1` bits remembers each of its
bits. The perturbation is the v2 elementary form `GacsPerturbation`, which admits at least as
many trajectories as the v1 form, so this statement implies the literal v1 statement
`GacsTheoremV1` (`GacsTheorem.toV1`).

Not proved here. The corresponding v2 statement (v2 Theorem 3.1, `thm:1dim.nonerg`,
"Remembering a field in discrete time", long-ca-ms-24.tex line 1410) is stronger (homogeneous initial
configurations, error `t^{-c₁} + O(ε)`) and is not formalized. -/
def GacsTheorem : Prop :=
  ∃ (n : ℕ) (f : Rule (Fin n)) (F : Fin n → Bool), Remembers f F

/-- The same statement with the v1 form of the perturbation, i.e. v1 Theorem 2.5 read with v1's
own definition. -/
def GacsTheoremV1 : Prop :=
  ∃ (n : ℕ) (f : Rule (Fin n)) (F : Fin n → Bool), RemembersV1 f F

theorem GacsTheorem.toV1 (h : GacsTheorem) : GacsTheoremV1 := by
  obtain ⟨n, f, F, hr⟩ := h
  exact ⟨n, f, F, hr.toV1⟩

/-! ## Probabilistic cellular automata and the positive rates conjecture -/

section PCA

variable {S : Type*} [MeasurableSpace S]

/-- Transition matrix of a nearest-neighbour probabilistic cellular automaton on `ℤ`:
`P l c r` is the law of the new state of a cell whose left neighbour, own state and right
neighbour are `l, c, r`. Gács's `P(s, (r₋₁, r₀, r₁))` is `P r₋₁ r₀ r₁ s`
(v2 Definition 2.14 "Probabilistic cellular automaton", long-ca-ms-24.tex line 1150). -/
abbrev TransitionMatrix (S : Type*) := S → S → S → PMF S

/-- `μ` is (the law of) a trajectory of `PCA(P)`: Gács's elementary form
(long-ca-ms-24.tex lines 1183–1193). For every time, every window `x₀,…,x₀+n+1`, prescribed
input values `s` on the window, prescribed output values `o` on the interior sites
`x₀+1,…,x₀+n`, and every event `H` of `A_{t-1}` (ours: `past (t+1)`),
`μ(outputs = o, H, inputs = s) = μ(H, inputs = s) · ∏_x P(o x | s(x-1), s x, s(x+1))`.

(As printed, the product contains `\ol P(η, …)` with the random `η`; on the conditioning event
`η = ζ` on the window, which is what is used here. The printed side condition `H ∋ ζ` plays no
role.) -/
def IsPCATrajectory (P : TransitionMatrix S) (μ : Measure (History ℤ S)) : Prop :=
  ∀ (t : ℕ) (x₀ : ℤ) (n : ℕ) (o s : ℤ → S) (H : Set (History ℤ S)),
    MeasurableSet[past (t + 1)] H →
      μ (cyl (t + 1) (Finset.Icc (x₀ + 1) (x₀ + n)) o ∩ (H ∩ cyl t (window x₀ n) s)) =
        μ (H ∩ cyl t (window x₀ n) s) *
          ∏ x ∈ Finset.Icc (x₀ + 1) (x₀ + n), P (s (x - 1)) (s x) (s (x + 1)) (o x)

/-- A PCA is *noisy* (has positive rates) if all transition probabilities are positive
(long-ca-ms-24.tex line 1194). -/
def Noisy (P : TransitionMatrix S) : Prop := ∀ l c r s, P l c r s ≠ 0

/-- **Ergodicity**, in trajectory form: any two trajectories of the PCA, whatever their initial
laws, have asymptotically the same finite-dimensional time marginals.

Gács's definition (v2 Definition 6.4 "Ergodicity", long-ca-ms-24.tex line 3525) is: (a) there is only one
invariant measure `ν`, and (b) for every initial measure `μ⁰`, `Pᵗ μ⁰ → ν` weakly. Given that
trajectories exist from every initial law and that an invariant measure exists (both standard,
neither formalized here), the two definitions are equivalent: weak convergence on `S^ℤ` is
convergence of the probabilities of cylinder events, and `cyl t W v` is the cylinder event
"`η(x,t) = v x` for `x ∈ W`". -/
def Ergodic (P : TransitionMatrix S) : Prop :=
  ∀ μ μ' : Measure (History ℤ S), IsProbabilityMeasure μ → IsProbabilityMeasure μ' →
    IsPCATrajectory P μ → IsPCATrajectory P μ' →
      ∀ (W : Finset ℤ) (v : ℤ → S),
        Tendsto (fun t : ℕ => (μ (cyl t W v)).toReal - (μ' (cyl t W v)).toReal) atTop (𝓝 0)

end PCA

/-- **Positive rates conjecture**, discrete-time form: every nearest-neighbour probabilistic
cellular automaton on `ℤ` with a finite alphabet and strictly positive transition probabilities
is ergodic. (Gács refers to "the so-called Positive Rates Conjecture in [Liggett 85]",
long-ca-ms-24.tex line 615; Liggett's formulation is for continuous-time systems. The
discrete-time form here is the one refuted by `GacsTheorem`.) -/
def PositiveRatesConjecture : Prop :=
  ∀ (n : ℕ) (P : TransitionMatrix (Fin n)), Noisy P → Ergodic P

/-- The implication "Gács's theorem refutes the positive rates conjecture", as a statement only.

It is true, but its proof needs two ingredients that are not a few lines: (1) for the noisy PCA
`P = (1-ε)·δ_{f(l,c,r)} + ε·uniform` and each initial configuration `ξ`, the *existence* of a
trajectory law started from `ξ` (Ionescu-Tulcea; `ProbabilityTheory.Kernel.traj` exists in this
Mathlib revision but the product kernel over `ℤ` has to be built), and (2) that every trajectory
of such a PCA satisfies `GacsPerturbation f ε`. Given (1) and (2), the two trajectories from
`ξ_false` and `ξ_true` have one-site marginals that differ by more than `1/3` at all times,
contradicting `Ergodic`. -/
def GacsRefutesPositiveRates : Prop := GacsTheorem → ¬PositiveRatesConjecture

/-! ## Toom's theorem for NEC majority, quantitative form -/

/-- **Toom's stability bound for NEC majority under product-bounded noise.**

For `0 ≤ ε < 3⁻²¹` and every probability law `μ` on histories `ℕ → ℤ × ℤ → Bool` that starts
from all-`true` almost surely and whose NEC-violation set satisfies `ProductBounded ε` (the
values written at violated updates are arbitrary), for all `t` and `i`,

`μ{η(i,t) = false} ≤ ε · (1 + ∑_{n ≥ 1} n · 3^{7n} · ε^{n/3})`.

The summand `1` is the contour with a single vertex (the root is itself a violated update); it
is missing from the NEC display of SST (line 1547), whose factor `n` kills the `n = 0` term,
and without it the bound is false: for independent faults of density `ε` that write `false`
the probability of a `false` is at least of order `ε`.

Source of the constants: SST_revision2.tex, proof of Proposition `P:coopbd` (around line 1543):
`1 - ρ̄(p) ≤ ∑_T p^{n_*(T)} ≤ p ∑_{n≥0} n 3^{4n} 3^{3n} p^{n/3}`, finite iff `3⁷ p^{1/3} < 1`,
whence `p_c ≥ 3⁻²¹`.

This is **not** literally a theorem of that paper. SST prove the bound for i.i.d. noise that
writes `0` with probability `p`, and for the density `ρ̄(p)` of the upper invariant law. The
statement here is what the same proof gives: (i) by `nec_lowHistory_le`, a history with arbitrary
faults dominates the one whose faults write `false`; (ii) the Peierls bound (Theorem
`T:ToomPei`) sums `P[T present]` over Toom contours `T`, and presence of `T` forces its
`n_*(T)` distinct sinks to be violated updates, which has probability `≤ ε^{n_*(T)}` under
`ProductBounded` exactly as under i.i.d. noise; (iii) the contour count does not depend on the
noise. Steps (ii)–(iii), and the passage from the stationary bound to every finite time, have
not been checked in Lean. Toom's theorem itself is proved in `Gacs/Toom.lean`
(`toom_nec_productBounded`), by Gács's explanation-tree proof and with other constants: `4 ε`
for `ε < 1/(2·26⁸)`. Neither statement implies the other.

The sum is taken in `ℝ≥0∞`, so no summability side condition is hidden: for `ε ≥ 3⁻²¹` the
right-hand side is `∞` and the hypothesis `ε < 3⁻²¹` only records where the bound has content. -/
def ToomNECProductBounded : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 3 ^ 21 →
    ∀ μ : Measure (History (ℤ × ℤ) Bool), IsProbabilityMeasure μ →
      (∀ᵐ η ∂μ, η 0 = fun _ => true) →
      ProductBounded (fun _ => necStep) (ENNReal.ofReal ε) μ →
        ∀ (t : ℕ) (i : ℤ × ℤ),
          μ {η | η t i = false} ≤
            ENNReal.ofReal ε *
              (1 + ∑' n : ℕ, (n : ℝ≥0∞) * 3 ^ (7 * n) * ENNReal.ofReal (ε ^ ((n : ℝ) / 3)))

/-! ## Gács's 1986 theorem (product-bounded noise) -/

section Gacs1986

variable {S : Type*} [MeasurableSpace S]

/-- The product bound is monotone in the noise parameter. -/
theorem ProductBounded.mono {X : Type*} {F : ℕ → Step X S} {ε ε' : ℝ≥0∞}
    {μ : Measure (History X S)} (h : ProductBounded F ε μ) (hε : ε ≤ ε') :
    ProductBounded F ε' μ :=
  fun A => (h A).trans (pow_le_pow_left' hε _)

/-- **Stable trajectory** (Gács 1986, Section 2). There, `ξ` is a `ρ`-perturbation of the
trajectory `y` of the medium `D` if (a) `ξ[t, n] = y[t, n]` with probability 1 for all `t ≤ 0`
and (b) the product bound holds; `maxdev(ρ) = sup Prob[ξ[t, n] ≠ y[t, n]]` over all
`ρ`-perturbations of `y` and all `t, n`; and `y` is *stable* if `lim_{ρ→0} maxdev(ρ) = 0`.

Here: `y` is a fault-free trajectory of the rule `f`, and for every `δ > 0` there is `ρ > 0`
such that every probability law `μ` on histories that starts from `y 0` almost surely and
satisfies `ProductBounded f.step ρ` has `μ{η(x,t) ≠ y(x,t)} ≤ δ` for all `t, x`. (Since the
class of `ρ`-perturbations grows with `ρ`, `ProductBounded.mono`, "there is `ρ > 0`" is the same
as "for all small `ρ`".)

Time: Gács indexes time by `ℤ` and pins `ξ = y` at all times `t ≤ 0`. We index time by `ℕ` and
pin the configuration at time `0`. A two-sided trajectory restricted to `t ≥ 0` is a
trajectory in our sense and a `ρ`-perturbation in his sense restricts to one in ours, so his
Theorem 1 implies `Gacs1986Theorem`. -/
def StableTrajectory (f : Rule S) (y : History ℤ S) : Prop :=
  IsTrajectory f.step y ∧
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ μ : Measure (History ℤ S), IsProbabilityMeasure μ →
      (∀ᵐ η ∂μ, η 0 = y 0) → ProductBounded (fun _ => f.step) (ENNReal.ofReal ρ) μ →
        ∀ (t : ℕ) (x : ℤ), μ {η | η t x ≠ y t x} ≤ ENNReal.ofReal δ

/-- A trajectory that is stable against product-bounded noise is stable against Gács's
perturbations (v2 form, hence v1 as well): the deviation bound holds for every trajectory of
`CA_ρ(f)` started from `y 0`. Uses `GacsPerturbation.productBounded`. -/
theorem StableTrajectory.gacsPerturbation [MeasurableSingletonClass S] [Fintype S]
    {f : Rule S} {y : History ℤ S} (h : StableTrajectory f y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ μ : Measure (History ℤ S), IsProbabilityMeasure μ →
      (∀ᵐ η ∂μ, η 0 = y 0) → GacsPerturbation f (ENNReal.ofReal ρ) μ →
        ∀ (t : ℕ) (x : ℤ), μ {η | η t x ≠ y t x} ≤ ENNReal.ofReal δ := by
  obtain ⟨ρ, hρ, hμ⟩ := h.2 δ hδ
  exact ⟨ρ, hρ, fun μ hprob h0 hG => hμ μ hprob h0 hG.productBounded⟩

end Gacs1986

/-- **Gács's 1986 theorem** (P. Gács, *Reliable computation with cellular automata*, J. Comput.
System Sci. 32 (1986), Theorem 1): "There is a medium `M` with two stable trajectories `y₀, y₁`
over `ℤ²` such that `y₀[t, n] ≠ y₁[t, n]` for all `t, n`."

Unfolded: there are a finite alphabet `Fin n`, a radius-1 rule `f` on `ℤ` and two fault-free
histories `y₀, y₁ : ℕ → ℤ → Fin n` of `f` that differ at every space-time point and are both
stable against product-bounded noise (`StableTrajectory`). The noise hypothesis is
`ProductBounded`, not the conditional `GacsPerturbation` of the 2000 paper. Not proved here. -/
def Gacs1986Theorem : Prop :=
  ∃ (n : ℕ) (f : Rule (Fin n)) (y₀ y₁ : History ℤ (Fin n)),
    StableTrajectory f y₀ ∧ StableTrajectory f y₁ ∧ ∀ (t : ℕ) (x : ℤ), y₀ t x ≠ y₁ t x

end Gacs
