module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Geometric estimates from a real interval to a complex disk

For entire functions whose growth on a disk is at most exponential
in an integer parameter, geometric decay on the real diameter forces
geometric decay near the centre. We multiply by an explicit Gaussian
on each half-disk, so the only complex-analytic input is the maximum
modulus principle.
-/

@[expose] public section
noncomputable section

open Complex Metric Set Filter Topology

namespace Kpz.Yangian.Thermodynamic

private def penalty (R : ℝ) (z : ℂ) := z^2 - 3*R*I*z

private lemma penalty_re (R : ℝ) (z : ℂ) :
    (penalty R z).re = ‖z‖^2 + z.im*(3*R-2*z.im) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [penalty, sq, sub_re, mul_re, mul_im, I_re, I_im, ofReal_im, ofReal_re,
    re_ofNat, im_ofNat]
  ring

variable {R C q σ : ℝ}

private lemma weighted_upper (hR : 0 < R) (hq : 0 < q) (hC : q ≤ C) :
    ∃ g : ℂ → ℂ, Continuous g ∧ g 0 = 1 ∧
    ∀ (n : ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
      (∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ C^n) → (∀ x : ℝ, |x| ≤ R → ‖f x‖ ≤ q^n) →
      ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.im → ‖f z‖ * ‖g z‖^n ≤ q^n := by
  let B := (Real.log C - Real.log q) / R^2
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr (Real.log_le_log hq hC)) (sq_nonneg _)
  let g (z : ℂ) := exp (-B * penalty R z)
  have hg : Differentiable ℂ g := by
    unfold g penalty
    fun_prop
  refine ⟨g,hg.continuous,by simp [g,penalty],?_⟩
  intro n f hf hb he z hz hi
  let U := {w : ℂ | ‖w‖ ≤ R ∧ 0 ≤ w.im}
  have hu : Bornology.IsBounded U := isBounded_closedBall.subset fun w hw => by
    exact mem_closedBall_zero_iff.mpr hw.1
  have hc : IsClosed U := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const continuous_im)
  let F (w : ℂ) := f w * g w ^ n
  have hd : Differentiable ℂ F := hf.mul (hg.pow n)
  suffices h : ‖F z‖ ≤ q^n by simpa only [F, norm_mul, norm_pow] using h
  refine norm_le_of_forall_mem_frontier_norm_le hu hd.diffContOnCl ?_ (subset_closure ⟨hz,hi⟩)
  intro w hw
  obtain ⟨hw₁,hw₂⟩ := hc.frontier_subset hw
  have hlow : ‖w‖^2 ≤ (penalty R w).re := by
    rw [penalty_re, le_add_iff_nonneg_right]
    exact mul_nonneg hw₂ (by linarith [(im_le_norm w).trans hw₁])
  have hg' : ‖g w‖ = Real.exp (-B * (penalty R w).re) := by
    simp [g, norm_exp, mul_re]
  simp only [F,norm_mul,norm_pow]
  rcases hw₁.eq_or_lt with hw₁|hw₁
  · have ha : C * ‖g w‖ ≤ q := by
      rw [hg', ← Real.exp_log (hq.trans_le hC), ← Real.exp_add, ← Real.exp_log hq,
        Real.exp_le_exp]
      have h₁ := mul_le_mul_of_nonneg_left hlow hB
      rw [hw₁, show B * R^2 = Real.log C - Real.log q from
        div_mul_cancel₀ _ (by positivity)] at h₁
      linarith
    exact (mul_le_mul_of_nonneg_right (hb w hw₁.le) (by positivity)).trans
      ((mul_pow C ‖g w‖ n).symm.le.trans (pow_le_pow_left₀
        (mul_nonneg (hq.trans_le hC).le (norm_nonneg _)) ha n))
  · have hi' : w.im = 0 := by
      by_contra h
      let W := {v : ℂ | ‖v‖ < R} ∩ {v : ℂ | 0 < v.im}
      have ho : IsOpen W :=
        (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_im)
      exact hw.2 (mem_interior.mpr ⟨W,fun _ hv => ⟨hv.1.le,hv.2.le⟩,ho,hw₁,hw₂.lt_of_ne (Ne.symm h)⟩)
    have hr : ‖f w‖ ≤ q^n := by
      have hr := he w.re ((abs_re_le_norm w).trans hw₁.le)
      rwa [show (w.re:ℂ) = w by apply Complex.ext <;> simp [hi']] at hr
    have hg₁ : ‖g w‖ ≤ 1 := by
      rw [hg', Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) ((sq_nonneg _).trans hlow)
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hg₁)).trans hr

/-- The radius is uniform in both the functions and their index. -/
theorem half_disk (hR : 0 < R) (hq : 0 < q) (hσ : q < σ) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
      (∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ C^n) → (∀ x : ℝ, |x| ≤ R → ‖f x‖ ≤ q^n) →
      ∀ z, ‖z‖ < r → ‖f z‖ ≤ σ^n := by
  obtain ⟨g,hg,hg₀,he⟩ := weighted_upper hR hq (le_max_right C q)
  have ht : ∀ᶠ w : ℂ in 𝓝 0, q < σ * ‖g w‖ := by
    exact (continuous_const.mul hg.norm).continuousAt.eventually
      (lt_mem_nhds (by simpa [hg₀] using hσ : q < σ*‖g 0‖))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min r R,lt_min hr hR,?_⟩
  intro n f hf hb hs z hz
  have hσ' := hq.trans hσ
  have main (w : ℂ) (hw : ‖w‖ = ‖z‖) (hi : 0 ≤ w.im) (F : ℂ → ℂ)
      (hF : Differentiable ℂ F) (hB : ∀ u, ‖u‖ ≤ R → ‖F u‖ ≤ C^n)
      (hS : ∀ x : ℝ, |x| ≤ R → ‖F x‖ ≤ q^n) : ‖F w‖ ≤ σ^n := by
    have h₁ := hr' (y := w) (by rw [dist_zero_right,hw]; exact (lt_min_iff.mp hz).1)
    have hp : 0 < ‖g w‖ := pos_of_mul_pos_right (hq.trans h₁) hσ'.le
    apply le_of_mul_le_mul_right _ (pow_pos hp n)
    rw [← mul_pow]
    have hb' (u : ℂ) (hu : ‖u‖ ≤ R) : ‖F u‖ ≤ max C q ^ n := by
      exact (hB u hu).trans (pow_le_pow_left₀ hC (le_max_left ..) _)
    exact (he n F hF hb' hS w (hw.le.trans (lt_min_iff.mp hz).2.le) hi).trans
      (pow_le_pow_left₀ hq.le h₁.le _)
  rcases le_total 0 z.im with hi | hi
  · exact main z rfl hi f hf hb hs
  simpa using main (-z) (norm_neg _) (by simpa using hi) (fun w => f (-w))
    (hf.comp (differentiable_id.neg)) (fun w hw => hb _ (by simpa using hw))
    (fun x hx => by simpa using hs (-x) (by simpa using hx))

end Kpz.Yangian.Thermodynamic
