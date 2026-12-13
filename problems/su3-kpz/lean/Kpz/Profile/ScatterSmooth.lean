import Kpz.Profile.ScatterAverage
import Kpz.Profile.ScatterUnitary

/-!
# Smoothing one coordinate

Convolving one plane with a normalized density replaces an integrated
translation bound by a uniform one. At every other coordinate either
kind of estimate is preserved, because rotations of distinct planes
commute and the law is invariant.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {f : (α → Plane d) → ℝ} {k j : α} {h M R L : ℝ}

def smooth (h : ℝ) (k : α) (f : (α → Plane d) → ℝ) (p : α → Plane d) :=
  average h fun u => f (act k u⁻¹ p)

lemma orbit_continuous (k : α) (hf : Continuous f) :
    Continuous (Function.uncurry fun p u => f (act k u⁻¹ p)) :=
  hf.comp ((act_continuous k).comp (continuous_snd.inv.prodMk continuous_fst))

lemma orbit_at (k : α) (hf : Continuous f) (p : α → Plane d) :
    Continuous fun u => f (act k u⁻¹ p) :=
  hf.comp ((act_continuous k).comp (continuous_inv.prodMk (continuous_const (y := p))))

lemma smooth_continuous (h : ℝ) (k : α) (hf : Continuous f) : Continuous (smooth h k f) :=
  average_continuous h (orbit_continuous k hf)

lemma smooth_bound (hh : 0 < h) (k : α) (hf : Continuous f) (hm : ∀ p, |f p| ≤ M)
    (p : α → Plane d) : |smooth h k f p| ≤ M := by
  have hc : Continuous fun u => f (act k u⁻¹ p) :=
    orbit_at k hf p
  exact (abs_average hh).trans (average_le hh hc.abs (fun _ _ => hm _))

lemma smooth_rotate (hh : 0 < h) (k : α) (hf : Continuous f) (hm : ∀ p, |f p| ≤ M)
    (p : α → Plane d) (w : unitaryGroup d ℂ) :
    |smooth h k f (act k w p) - smooth h k f p| ≤
      4 * coneFactor d * M / h * dist w 1 := by
  have hc : Continuous fun u => f (act k u⁻¹ p) :=
    orbit_at k hf p
  have he := average_translate hh hc (fun _ => hm _) w
  simp only [_root_.mul_inv_rev, inv_inv, act_mul] at he
  exact he.trans_eq (by ring)

lemma smooth_rotate_other (hh : 0 < h) (hj : j ≠ k) (hf : Continuous f)
    (hl : ∀ p w, |f (act j w p) - f p| ≤ L * dist w 1)
    (p : α → Plane d) (w : unitaryGroup d ℂ) :
    |smooth h k f (act j w p) - smooth h k f p| ≤ L * dist w 1 := by
  have hc (x : α → Plane d) : Continuous fun u => f (act k u⁻¹ x) :=
    orbit_at k hf x
  unfold smooth
  rw [average_sub _ (hc (act j w p)) (hc p)]
  refine (abs_average hh).trans (average_le hh ((hc (act j w p)).sub (hc p)).abs ?_)
  intro u _
  rw [act_commute hj]
  exact hl _ _

lemma dist_inv_one (u : unitaryGroup d ℂ) : dist u⁻¹ 1 = dist u 1 := by
  rw [← left_dist u, mul_inv_cancel, mul_one, dist_comm]

lemma smooth_error (hh : 0 < h) (hf : Continuous f) (hR : 0 ≤ R)
    (hr : ∀ u, translation ν f k u ≤ R * dist u 1) :
    (∫ p, |smooth h k f p - f p| ∂Measure.pi ν) ≤ R * h := by
  let F (p : α → Plane d) (u : unitaryGroup d ℂ) := f (act k u⁻¹ p) - f p
  have hc : Continuous (Function.uncurry F) :=
    (orbit_continuous k hf).sub (hf.comp continuous_fst)
  have he (p : α → Plane d) : smooth h k f p - f p = average h (F p) := by
    have hg : Continuous fun u => f (act k u⁻¹ p) :=
      orbit_at k hf p
    rw [show average h (F p) = _ from (average_sub _ hg (continuous_const (y := f p))).symm,
      average_const d hh]
    rfl
  simp_rw [he]
  refine average_integrated hh hc ?_
  intro u hu
  exact (hr u⁻¹).trans (mul_le_mul_of_nonneg_left ((dist_inv_one u).trans_le hu.le) hR)

lemma smooth_translation_other (hh : 0 < h) (hν : Invariant ν)
    (hj : j ≠ k) (hf : Continuous f) (w : unitaryGroup d ℂ) :
    translation ν (smooth h k f) j w ≤ translation ν f j w := by
  let F (p : α → Plane d) (u : unitaryGroup d ℂ) :=
    f (act k u⁻¹ (act j w p)) - f (act k u⁻¹ p)
  have hc : Continuous (Function.uncurry F) :=
    ((orbit_continuous k hf).comp
      (((continuous_act j w).comp continuous_fst).prodMk continuous_snd)).sub (orbit_continuous k hf)
  have he (p : α → Plane d) :
      smooth h k f (act j w p) - smooth h k f p = average h (F p) := by
    have hg (x : α → Plane d) : Continuous fun u => f (act k u⁻¹ x) :=
      orbit_at k hf x
    exact average_sub _ (hg (act j w p)) (hg p)
  unfold translation
  simp_rw [he]
  refine average_integrated hh hc ?_
  intro u _
  have hg : Continuous fun p => |f (act j w p) - f p| :=
    ((hf.comp (continuous_act _ _)).sub hf).abs
  simp only [F, act_commute hj]
  exact (integral_act hν k u⁻¹ hg).le

end Kpz.Profile.Scatter
