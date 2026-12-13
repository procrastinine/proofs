import Kpz.Profile.ScatterHaar

/-!
# A normalized density for smoothing

The cone has slope one and is positive inside its support. To bound
the cost of translating its normalization, choose the radius so the
outer shell accounts for at most half the mass of the ball. This
gives a bound quadratic in the dimension of the defining representation.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Metric
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {h : ℝ}

def cone (h : ℝ) (u : unitaryGroup d ℂ) := max (h - dist u 1) 0

def coneMass (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (h : ℝ) :=
  ∫ u, cone h u ∂rotationMeasure d

lemma continuous_cone (h : ℝ) : Continuous (cone (d := d) h) :=
  (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const

lemma cone_nonneg (h : ℝ) (u : unitaryGroup d ℂ) : 0 ≤ cone h u := le_max_right _ _

lemma cone_zero {u : unitaryGroup d ℂ} (hu : h ≤ dist u 1) : cone h u = 0 :=
  max_eq_right (sub_nonpos.mpr hu)

lemma cone_lipschitz (h : ℝ) (u v : unitaryGroup d ℂ) :
    |cone h u - cone h v| ≤ dist u v := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_dist_sub_le _ _ _

lemma coneMass_shell (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (h r : ℝ) :
    ballMass d (h-r) * r ≤ coneMass d h := by
  rw [ballMass, ← smul_eq_mul, ← integral_indicator_const _ isOpen_ball.measurableSet]
  refine integral_mono ((integrable_const _).indicator isOpen_ball.measurableSet)
    (Coherent.integrable_cont (continuous_cone _)) ?_
  intro u
  by_cases hu : u ∈ ball 1 (h-r)
  · rw [Set.indicator_of_mem hu]
    exact le_trans (by linarith [mem_ball.mp hu] : r ≤ h - dist u 1) (le_max_left _ _)
  rw [Set.indicator_of_notMem hu]
  exact cone_nonneg _ _

lemma coneMass_lower (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (h : ℝ) :
    ballMass d (h / 2) * (h / 2) ≤ coneMass d h := by
  simpa only [sub_half] using coneMass_shell d h (h/2)

lemma coneMass_pos (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    (hh : 0 < h) : 0 < coneMass d h :=
  lt_of_lt_of_le (mul_pos (ballMass_pos d (by positivity)) (by positivity)) (coneMass_lower d h)

private lemma cone_integral (h : ℝ) (w : unitaryGroup d ℂ) :
    (∫ u, |cone h (w * u) - cone h u| ∂rotationMeasure d) ≤
      2 * ballMass d h * dist w 1 := by
  let A := ball (1 : unitaryGroup d ℂ) h
  let B := (fun u => w * u) ⁻¹' A
  have ha : MeasurableSet A := isOpen_ball.measurableSet
  have hb : MeasurableSet B := ha.preimage (continuous_const.mul continuous_id).measurable
  have he : (rotationMeasure d).real B = ballMass d h := by
    unfold B
    rw [Measure.real, measure_preimage_mul]
    rfl
  have hc : Continuous fun u => |cone h (w * u) - cone h u| :=
    (((continuous_cone h).comp (continuous_const.mul continuous_id)).sub
      (continuous_cone _)).abs
  calc
    _ ≤ ∫ u, (A ∪ B).indicator (fun _ => dist w 1) u ∂rotationMeasure d := by
      refine integral_mono (Coherent.integrable_cont hc)
        ((integrable_const _).indicator (ha.union hb)) ?_
      intro u
      by_cases hu : u ∈ A ∪ B
      · rw [Set.indicator_of_mem hu]
        exact (cone_lipschitz h (w * u) u).trans_eq (by simpa using right_dist u w 1)
      rw [Set.indicator_of_notMem hu]
      have h₁ : h ≤ dist u 1 := le_of_not_gt fun h' => hu (.inl h')
      have h₂ : h ≤ dist (w * u) 1 := le_of_not_gt fun h' => hu (.inr h')
      simp only [cone_zero h₁, cone_zero h₂, sub_self, abs_zero, le_refl]
    _ ≤ _ := by
      rw [integral_indicator_const _ (ha.union hb), smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      rw [two_mul, ← he]
      exact (measureReal_union_le A B).trans_eq (by rw [he]; rfl)

/-- Probability density for small independent rotations. -/
def density (h : ℝ) (u : unitaryGroup d ℂ) := cone (coneRadius d h) u / coneMass d (coneRadius d h)

lemma continuous_density (h : ℝ) : Continuous (density (d := d) h) :=
  (continuous_cone _).div_const _

lemma density_nonneg (hh : 0 < h) (u : unitaryGroup d ℂ) : 0 ≤ density h u :=
  div_nonneg (cone_nonneg _ u) (coneMass_pos d (coneRadius_pos d hh)).le

lemma density_zero {u : unitaryGroup d ℂ} (hu : h ≤ dist u 1) : density h u = 0 := by
  rw [density, cone_zero ((coneRadius_le d h).trans hu), zero_div]

lemma integral_density (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (hh : 0 < h) :
    (∫ u, density h u ∂rotationMeasure d) = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (coneMass_pos d (coneRadius_pos d hh)).ne'

theorem density_translation (hh : 0 < h) (w : unitaryGroup d ℂ) :
    (∫ u, |density h (w * u) - density h u| ∂rotationMeasure d) ≤
      4 * coneFactor d / h * dist w 1 := by
  have hm := coneMass_pos d (coneRadius_pos d hh)
  have h₀ := zero_lt_one.trans_le (one_le_coneFactor d)
  let r := coneRadius d h
  simp only [density, ← sub_div, abs_div, abs_of_pos hm]
  rw [integral_div, div_le_iff₀ hm]
  calc
    _ ≤ 2 * ballMass d r * dist w 1 := cone_integral r w
    _ ≤ 2 * (2 * ballMass d (r-h/coneFactor d)) * dist w 1 := by
      gcongr
      exact coneRadius_mass d hh
    _ = 4 * coneFactor d / h * dist w 1 * (ballMass d (r-h/coneFactor d)*(h/coneFactor d)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coneMass_shell d _ _) (by positivity)

end Kpz.Profile.Scatter
