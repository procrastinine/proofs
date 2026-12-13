import Kpz.Profile.WaveSquareRectangleCost

/-!
# Uniform Taylor estimates on bounded rectangles

The same moment of the edge cost bounds all three errors. For a time
increment of size $r^2$, the projection has a cubic remainder, and
both the projection and the candidate derivative move by at most
a constant times $r$.
-/

noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Schur Square.Disk Square.Disk.Table Square.Circle

variable (n : ℕ) [NeZero n] {T : Bool → ℝ} {K₀ : Op Space} {r C : ℝ}

def Taylor (K₀ : Op Space) (T : Bool → ℝ) (e : Bool) (r C : ℝ) : Prop :=
  let U := advance T e r
  let Δ := meanProjection n K₀ U - meanProjection n K₀ T
  ‖Δ-r^2 • meanDrift n K₀ T e‖ ≤ C*r^3 ∧ ‖Δ‖ ≤ C*r ∧
    ∀ b : Bool, ‖meanDrift n K₀ U b-meanDrift n K₀ T b‖ ≤ C*r

private lemma integral_price {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Ω → ℝ}
    {f : Ω → E} (hi : Integrable g μ) (hc : (∫ x, g x ∂μ) ≤ C)
    (he : ∀ᵐ x ∂μ, ‖f x‖ ≤ r * g x) (hr : 0 ≤ r) :
    ‖∫ x, f x ∂μ‖ ≤ r*C := by
  refine (norm_integral_le_of_norm_le (hi.const_mul r) he).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc hr

variable (hk : ∀ j : ℤ, K₀ (basis j) = if 0 ≤ j then basis j else -(basis j))

include hk

lemma taylor_bound (ht : ∀ e, 0 ≤ T e) (e : Bool) (hr : r ∈ Ioc 0 1) (hc : 0 ≤ C)
    (hi : Integrable (fun p => ‖price K₀ e r p‖^6) (intervalLaw n T e (r^2)))
    (hb : (∫ p, ‖price K₀ e r p‖^6 ∂intervalLaw n T e (r^2)) ≤ C) :
    Taylor n K₀ T e r (120*C) := by
  have h₀ := hr.1
  have hx := changes_ae n hk ht e hr
  have hu := advance_nonneg ht e r
  have hy := (interval_old n ht e true (sq_nonneg r)).1
  have hz := interval_new n ht e (sq_nonneg r)
  have hp := projection_moments n hu K₀
  have hq := projection_moments n ht K₀
  have he := (change_moments n ht e K₀ r).pull (fresh_independent n ht e hr.1)
  unfold Taylor
  dsimp only
  unfold meanProjection
  rw [← hp.transport hz,← hq.transport hy,← integral_sub (hp.pull hz).integrable
    (hq.pull hy).integrable,← integrated_step n hk ht e hr.1,
    ← integral_sub ((hp.pull hz).sub (hq.pull hy)).integrable he.integrable]
  refine ⟨?_,?_,?_⟩
  · refine (integral_price hi hb (hx.mono fun p hp => hp.1) (by positivity)).trans ?_
    linarith only [show 0 ≤ r^3*C by positivity]
  · refine (integral_price hi hb (hx.mono fun p hp => hp.2.1) (by positivity)).trans ?_
    linarith only [show 0 ≤ r*C by positivity]
  intro b
  have hf := drift_moments n hu K₀ b
  have hg := drift_moments n ht K₀ b
  unfold meanDrift
  rw [← hf.transport hz,← hg.transport hy,← integral_sub (hf.pull hz).integrable
    (hg.pull hy).integrable]
  exact (integral_price hi hb (hx.mono fun p hp => hp.2.2 b) (by positivity)).trans_eq (by ring)

theorem rectangle_window (R : ℝ) (e : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Bool → ℝ, (∀ b, 0 ≤ T b) → (∀ b, T b ≤ R) →
      ∀ r ∈ Ioc (0:ℝ) 1, Taylor n K₀ T e r C := by
  let I := {p : (Bool → ℝ) × ℝ // (∀ b, 0 ≤ p.1 b) ∧ (∀ b, p.1 b ≤ R) ∧ p.2 ∈ Ioc 0 1}
  have hp := price_window n (T:=fun p : I => p.val.1) (r:=fun p : I => p.val.2)
    (R:=R) (fun i => i.property.1) (fun i => i.property.2.1) (fun i => i.property.2.2) e K₀
  obtain ⟨A,hA⟩ := hp.bound 6
  refine ⟨120*|A|,by positivity,fun T ht hb r hr => ?_⟩
  let i : I := ⟨(T,r),ht,hb,hr⟩
  exact taylor_bound n hk ht e hr (abs_nonneg A) ((hp.moments i).powers 6)
    ((hA i).trans (le_abs_self A))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
