module

public import Mbl.Counting.Twist
public import Mbl.Counting.Escape.Quenched
public import Mbl.Counting.Tight

/-!
# From positive transfer at one bond to all-time tightness

The Hilbert space data give the characteristic function of the transfer
at each time and the trace identities for moving the cut. The law is
allowed to take arbitrary real values. No convergence of probabilities
for individual intervals at infinite time is assumed.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Twist

open Mbl.Limits Mbl.Counting.Escape MeasureTheory Filter
open scoped InnerProductSpace Topology

universe u

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    [MeasurableSpace K] [SecondCountableTopology K] [BorelSpace K]

/-- A realization of a transfer law by twisted unitary groups and an
ergodic spatial shift. The last two fields are the two expressions
for the real part of the characteristic function. -/
structure Rotation (ν : ℝ → Measure ℝ) (U : ℝ → Dynamics E) (x : E)
    (S : K →L[ℝ] K) (v : K) (left : ℝ → K) (B : ℕ → ℝ → E)
    (test : ℝ → ℝ → K) : Prop extends Translates U x S v left B test where
  measurable : Measurable ν
  products : Measurable left
  vectors : ∀ k, Measurable (B k)
  unit : ‖x‖ = 1
  char : ∀ t a, (charFun (ν t) a).re = (⟪x,(U a).U t x⟫_ℂ).re
  deficit : ∀ h t, ⟪v,test h t⟫_ℝ = 2 * (1 - (charFun (ν t) h).re)

namespace Rotation

variable {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]
    {U : ℝ → Dynamics E} {x : E} {S : K →L[ℝ] K} {v : K}
    {left : ℝ → K} {B : ℕ → ℝ → E} {test : ℝ → ℝ → K}
    (d : Rotation ν U x S v left B test)
include d

omit [∀ t, IsProbabilityMeasure (ν t)] in
/-- Moving the cut propagates a positive set of fixed angles to a
neighborhood of zero, uniformly over all times. -/
theorem equicontinuous (hp : 0 < volume {a | 0 < (U a).memory x}) :
    AngleContinuous ν := by
  intro ε hε
  filter_upwards [d.uniform d.products d.vectors hp (2*ε) (by positivity)] with h hh
  intro t
  have he := hh t
  rw [d.deficit] at he
  linarith

theorem angle (hp : 0 < retained ν) : AngleContinuous ν :=
  d.equicontinuous (positive_angles d.measurable d.unit d.char hp)

/-- The mass that remains in bounded ranges is either zero or one.
In the first case the law escapes on all long translated time windows.
In the second, tightness holds without a time average. -/
theorem dichotomy :
    (retained ν = 0 ∧ SlidesOut ν) ∨
    (retained ν = 1 ∧ IsTightMeasureSet (Set.range ν)) := by
  by_cases h : 0 < volume {a | 0 < (U a).memory x}
  · have ha := d.equicontinuous h
    exact Or.inr ⟨retained_of_angle d.measurable ha, tight_of_angle ha⟩
  · refine Or.inl ⟨le_antisymm ?_ (retained_nonneg d.measurable),
      slides_of_no_angles d.unit d.char (le_antisymm (not_lt.mp h) bot_le)⟩
    exact le_of_not_gt (fun hp => h (positive_angles d.measurable d.unit d.char hp))

/-- A single fixed-range upper limit suffices, however small. The block
hypothesis supplies the joint two-time measurement marginals, charge
balance and the triangular correlation bounds for local spins. -/
theorem permanent {D m R : ℝ} {M : ℝ → ℝ} (hD : 0 ≤ D) (hD₂ : 2 ≤ D^2)
    (hw : ∀ᶠ T in atTop, Retention.Window.{u} D (sampledReal ν T) (M T))
    (hM : Tendsto M atTop (𝓝 m))
    (hs : 0 < limsup (fun T => sampledReal ν T R) atTop) :
    IsTightMeasureSet (Set.range ν) ∧ 0 < m :=
  real_seed d.measurable d.angle hD hD₂ hw hM hs

/-- A positive fraction of samples admitting an exact correction at a
bounded cost suffices. Fixed-time thermodynamic limits precede all
long-time limits. No zero-one hypothesis is imposed. -/
theorem of_correction {V : Type*} {l : Filter V}
    {D m σ b cost : ℝ} {M : ℝ → ℝ} {q : V → ℝ} {f : V → ℝ → ℝ → ℝ}
    (hD : 0 ≤ D) (hD₂ : 2 ≤ D^2) (hb : 0 < b) (hσ : 0 < σ)
    (hq : ∃ᶠ j in l, b ≤ q j)
    (hex : ∀ j T, Nonempty (CostLaw cost σ (q j) (f j T)))
    (hvol : ∀ᶠ T in atTop, ∀ R, 0 < R →
      Tendsto (fun j => f j T R) l (𝓝 (sampledReal ν T R)))
    (hw : ∀ᶠ T in atTop, Retention.Window.{u} D (sampledReal ν T) (M T))
    (hM : Tendsto M atTop (𝓝 m)) :
    IsTightMeasureSet (Set.range ν) ∧ 0 < m := by
  have he : Tendsto (fun R : ℝ => 4*cost^2/(σ^2*R^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop (by positivity))
  obtain ⟨R,hR,hbR⟩ := ((eventually_gt_atTop (0:ℝ)).and (he.eventually_lt_const hb)).exists
  have hevent : ∀ᶠ T in atTop, b - 4*cost^2/(σ^2*R^2) ≤ sampledReal ν T R := by
    exact hvol.mono fun T ht => ge_of_tendsto_of_frequently (ht R hR) (hq.mono fun j hj =>
      (sub_le_sub hj le_rfl).trans ((hex j T).some.lower hσ hR))
  have hi : IsBoundedUnder (· ≤ ·) atTop (fun T => sampledReal ν T R) := by
    refine ⟨1,(eventually_gt_atTop (0:ℝ)).mono fun T hT => ?_⟩
    exact (sampledReal_bound d.measurable hT (fun _ => measureReal_nonneg)).2
  exact d.permanent hD hD₂ hw hM
    ((sub_pos.mpr hbR).trans_le (le_limsup_of_frequently_le hevent.frequently hi))

omit [∀ t, IsProbabilityMeasure (ν t)] in
/-- For the genuine disorder mixture the same alternative holds for
the mean law and almost surely over the disorder. -/
theorem quenched {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {ρ : Ω → ℝ → Measure ℝ} [∀ ω t, IsProbabilityMeasure (ρ ω t)]
    {D : Ω → ℝ → Dynamics F} {y : F}
    (hm : Measurable (Function.uncurry ρ))
    (he : ∀ t, ν t = μ.bind (fun ω => ρ ω t))
    (hy : ‖y‖ = 1)
    (hc : ∀ ω t a, (charFun (ρ ω t) a).re = (⟪y,(D ω a).U t y⟫_ℂ).re) :
    (retained ν = 0 ∧ SlidesOut ν ∧ ∀ᵐ ω ∂μ, SlidesOut (ρ ω)) ∨
    (retained ν = 1 ∧ IsTightMeasureSet (Set.range ν) ∧
      ∀ᵐ ω ∂μ, IsTightMeasureSet (Set.range (ρ ω))) :=
  mixture_dichotomy hm he hy hc d.char d.unit d.equicontinuous

end Rotation
end Mbl.Counting.Twist

