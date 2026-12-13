module

public import Quench.Potts.Analytic.HalfDisc
public import Quench.Potts.AnalyticBranch

/-!
# An interior estimate for the real part of an analytic function
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pick

open Real Metric Set
open scoped ComplexConjugate

variable {c z : ℂ} {f : ℂ → ℂ} {r : ℝ}

theorem disk_at_most (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball c r))
    (hb : ∀ w ∈ ball c r, f w ∈ right) (hz : z ∈ ball c r) :
    ‖f z-f c‖ ≤ 1/r * dist z c * ‖f z+conj (f c)‖ := by
  have ha := hb c (mem_ball_self hr)
  have h := hb z hz
  let F := fun w => disk (f c) (f w)
  have he : F c = 0 := by simp [F,disk]
  have hf : DifferentiableOn ℂ F (ball c r) :=
    (hd.sub_const _).div (hd.add_const _) (fun w hw => add_ne_zero ha (hb w hw))
  have hm : MapsTo F (ball c r) (closedBall (F c) 1) := by
    rw [he]
    exact fun w hw => mem_closedBall_zero_iff.mpr (disk_lt ha (hb w hw)).le
  have hu := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hm hz
  rw [he,dist_zero_right] at hu
  change ‖disk (f c) (f z)‖ ≤ _ at hu
  rwa [disk,norm_div,div_le_iff₀ (norm_pos_iff.mpr (add_ne_zero ha h))] at hu

theorem disc_variation (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball c r))
    (hb : ∀ w ∈ ball c r, f w ∈ right) (hz : z ∈ ball c (r/4)) :
    ‖f z-f c‖ ≤ 2/3 * (f c).re := by
  have hu : 1/r * dist z c ≤ 1/4 := by
    rw [one_div,inv_mul_le_iff₀ hr]
    linarith [mem_ball.mp hz]
  have hh := (disk_at_most hr hd hb
    (ball_subset_ball (by linarith : r/4 ≤ r) hz)).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hc : 0 < (f c).re := hb _ (mem_ball_self hr)
  have he : ‖f c+conj (f c)‖ = 2*(f c).re := by
    rw [show f c+conj (f c) = (↑(2*(f c).re:ℝ):ℂ) by apply Complex.ext <;> simp;ring,
      Complex.norm_of_nonneg (by positivity)]
  have hv := norm_add_le (f z-f c) (f c+conj (f c))
  rw [← add_assoc,sub_add_cancel,he] at hv
  linarith

theorem harnack (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball c r))
    (hb : ∀ w ∈ ball c r, f w ∈ right) (hz : z ∈ ball c (r/4)) :
    (f c).re / 3 ≤ (f z).re := by
  have he := disc_variation hr hd hb hz
  have hh := Complex.re_le_norm (f c-f z)
  rw [Complex.sub_re,norm_sub_rev] at hh
  linarith

theorem analytic_decay {A : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball c r))
    (hn : ∀ w ∈ ball c r, f w ≠ 0) (hb : ∀ w ∈ ball c r, ‖f w‖ < 1)
    (hc : ‖f c‖ ≤ exp (-(3*A))) (hz : z ∈ ball c (r/4)) : ‖f z‖ ≤ exp (-A) := by
  obtain ⟨g,hg,he,_⟩ := Branch.exists_log isOpen_ball (convex_ball c r) hf hn (mem_ball_self hr)
  have hp (w : ℂ) (hw : w ∈ ball c r) : -g w ∈ right := by
    have hh := hb w hw
    rw [← he _ hw,Complex.norm_exp,exp_lt_one_iff] at hh
    change 0 < (-g w).re
    rw [Complex.neg_re]
    exact neg_pos.mpr hh
  have hh := harnack (f := fun w => -g w) hr hg.differentiableOn.neg hp hz
  rw [Complex.neg_re,Complex.neg_re] at hh
  rw [← he _ (mem_ball_self hr),Complex.norm_exp,exp_le_exp] at hc
  rw [← he _ (ball_subset_ball (by linarith : r/4 ≤ r) hz),Complex.norm_exp,exp_le_exp]
  linarith

end Quench.Potts.Pick
end
