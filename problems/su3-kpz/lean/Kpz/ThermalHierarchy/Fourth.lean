import Kpz.ThermalHierarchy.Tilt
import Kpz.ThermalState.Order

/-!
# A fourth moment on the scale of the central limit theorem

Two bounds on the partition function at opposite tilts are enough.
A variance bound on the intervening interval supplies both. Only the
tilts of size at most the inverse square root of the volume are used.
-/

noncomputable section
open Matrix Set Kpz.ThermalState
open scoped Matrix.Norms.Frobenius

namespace Kpz.ThermalHierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H X : Matrix ι ι ℂ} {β r L B : ℝ}

private def expectation (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (gibbs H β A).re
    map_add' := fun A W => by rw [gibbs_add,Complex.add_re]
    map_smul' := fun c A => by simp [gibbs_real_smul,Complex.mul_re] }

private theorem series (X : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ * (gibbs H β (X^n)).re)
      (gibbs H β (NormedSpace.exp X)).re := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).mapL (expectation H β)
  simp only [map_smul,smul_eq_mul] at h
  exact h

variable [Nonempty ι]

/-- In the sum of the two exponential series the odd terms cancel
and all the remaining terms are nonnegative. -/
theorem fourth_series (hH : Hᴴ = H) (hx : Xᴴ = X) (β : ℝ) :
    (gibbs H β (X^4)).re ≤ 12*((gibbs H β (NormedSpace.exp X)).re +
      (gibbs H β (NormedSpace.exp (-X))).re) := by
  have h := (series (H := H) (β := β) X).add (series (H := H) (β := β) (-X))
  have hb := h.summable.le_tsum 4
  rw [h.tsum_eq] at hb
  have p (n : ℕ) : 0 ≤ (n.factorial:ℝ)⁻¹ * (gibbs H β (X^n)).re +
      (n.factorial:ℝ)⁻¹ * (gibbs H β ((-X)^n)).re := by
    rcases Nat.even_or_odd n with he|ho
    · rw [he.neg_pow]
      obtain ⟨k,rfl⟩ := he
      have hpos := gibbs_nonneg H (X^k) β hH
      rw [Matrix.conjTranspose_pow,hx,← pow_add] at hpos
      positivity
    · rw [ho.neg_pow,gibbs_neg,Complex.neg_re]
      linarith
  have he := hb (fun n _ => p n)
  norm_num [Nat.factorial,neg_pow] at he
  linarith

variable (hH : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X)
include hH hx hc

theorem exponential_ratio (β s : ℝ) :
    (gibbs H β (NormedSpace.exp (s • (-X)))).re =
      Real.exp (Real.log (partition (tilt H β X s) 1).re - Real.log (partition H β).re) := by
  rw [Real.exp_sub,Real.exp_log (partition_pos _ _ (tilt_herm hH hx β s)),
    Real.exp_log (partition_pos _ _ hH)]
  have he : ((partition H β).re : ℂ) = partition H β := by
    apply Complex.ext <;> simp [partition_im _ _ hH]
  rw [← Complex.div_ofReal_re,he,gibbs]
  change (trace (weight H β * weight X s) / partition H β).re = _
  rw [← tilt_weight hc]
  rfl

/-- Tilt only the chosen conserved quantity. The measure at zero tilt is
the original Gibbs state. -/
theorem exponential_bound (hz : (gibbs H β X).re = 0) (hr : 0 ≤ r)
    (hv : ∀ s ∈ Icc (-r) r, |(connected (tilt H β X s) 1 X X).re| ≤ B)
    {s : ℝ} (hs : |s| ≤ r) :
    (gibbs H β (NormedSpace.exp (s • (-X)))).re ≤ Real.exp (B * r^2) := by
  let I := Icc (-r) r
  have h0 : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr hr,hr⟩
  have hb := (abs_nonneg _).trans (hv 0 h0)
  have hm (b : ℝ) (h : b ∈ I) : ‖-(gibbs (tilt H β X b) 1 X).re‖ ≤ B*r := by
    have h' := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (tilt_real_deriv β hH hx hc X t).hasDerivWithinAt)
      (fun t ht => by rw [norm_neg,Real.norm_eq_abs]; exact hv t ht) h0 h
    rw [tilt_gibbs,hz,sub_zero,sub_zero,Real.norm_eq_abs b] at h'
    rw [norm_neg]
    exact h'.trans (mul_le_mul_of_nonneg_left (abs_le.mpr h) hb)
  have hp := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (tilt_log_deriv β hH hx hc t).hasDerivWithinAt)
    hm h0 (abs_le.mp hs)
  rw [partition,partition,tilt_zero,sub_zero,Real.norm_eq_abs s,Real.norm_eq_abs] at hp
  rw [exponential_ratio hH hx hc,Real.exp_le_exp,sq,← mul_assoc]
  exact (le_abs_self _).trans (hp.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hb hr)))

/-- A variance bound of order L is only used in a shrinking field window. -/
theorem fourth_moment (hz : (gibbs H β X).re = 0) (hL : 0 < L)
    (hv : ∀ s ∈ Icc (-(Real.sqrt L)⁻¹) (Real.sqrt L)⁻¹,
      |(connected (tilt H β X s) 1 X X).re| ≤ B * L) :
    (gibbs H β (X^4)).re ≤ 24 * Real.exp B * L^2 := by
  let r := (Real.sqrt L)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r^2 = L⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt hL.le]
  have h₁ := exponential_bound hH hx hc hz hr hv (s := r) (abs_le.mpr ⟨by linarith,le_rfl⟩)
  have h₂ := exponential_bound hH hx hc hz hr hv (s := -r) (by rw [abs_neg,abs_of_nonneg hr])
  rw [hs,mul_inv_cancel_right₀ hL.ne'] at h₁ h₂
  have ht : (r • (-X))ᴴ = r • (-X) := by simp [hx]
  have h := (fourth_series hH ht β).trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (show (gibbs H β (NormedSpace.exp (-(r • (-X))))).re ≤ Real.exp B by
      rw [← neg_smul]; exact h₂)) (by norm_num : (0:ℝ) ≤ 12))
  rw [smul_pow,gibbs_real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,show (4:ℕ) = 2*2 from rfl,pow_mul r,hs,inv_pow] at h
  norm_num [neg_pow] at h
  rw [inv_mul_le_iff₀ (by positivity : 0 < L^2)] at h
  linarith

end Kpz.ThermalHierarchy
