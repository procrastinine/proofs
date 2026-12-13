module

public import Mathlib.Analysis.Fourier.LpSpace

/-!
# A first-derivative estimate for the step kernel

On intervals avoiding a stationary point of the phase, both the
amplitude and the reciprocal of the phase derivative decrease.
An integration by parts then bounds the oscillatory integral in terms
of the suprema of these two factors.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {a b C D : ℝ}

private theorem derivative_estimate {f g h v f' g' h' v' : ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hh : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x)
    (hfg : ∀ x ∈ Icc a b, f x = g x * h x)
    (hfg' : ∀ x ∈ Icc a b, f' x = g' x * h x + g x * h' x)
    (hc : ContinuousOn f' (Icc a b))
    (hc₁ : ContinuousOn g' (Icc a b)) (hc₂ : ContinuousOn h' (Icc a b))
    (hc₃ : ContinuousOn v' (Icc a b))
    (hb : ∀ x ∈ Icc a b, |v x| ≤ 1)
    (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x ∧ g x ≤ C ∧ g' x ≤ 0)
    (hh₀ : ∀ x ∈ Icc a b, |h x| ≤ D ∧ h' x ≤ 0) :
    |∫ x in a..b, f x * v' x| ≤ 5*C*D := by
  have hm : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hn : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hC := (hg₀ a hm).1.trans (hg₀ a hm).2.1
  have hD := (abs_nonneg _).trans (hh₀ a hm).1
  have he (x : ℝ) (hx : x ∈ Icc a b) : |f x * v x| ≤ C*D := by
    rw [hfg x hx,abs_mul,abs_mul,abs_of_nonneg (hg₀ x hx).1]
    refine (mul_le_of_le_one_right (mul_nonneg (hg₀ x hx).1 (abs_nonneg _)) (hb x hx)).trans ?_
    exact mul_le_mul (hg₀ x hx).2.1 (hh₀ x hx).1 (abs_nonneg _) hC
  have hgt (x : ℝ) (hx : x ∈ Icc a b) :
      ‖f' x * v x‖ ≤ D * -g' x + C * -h' x := by
    obtain ⟨hg₁,hg₂,hg₃⟩ := hg₀ x hx
    obtain ⟨hh₁,hh₂⟩ := hh₀ x hx
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hb x hx)).trans ?_
    rw [hfg' x hx]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonpos hg₃,abs_of_nonneg hg₁,abs_of_nonpos hh₂,
      mul_comm (-g' x)]
    exact add_le_add (mul_le_mul_of_nonneg_right hh₁ (neg_nonneg.mpr hg₃))
      (mul_le_mul_of_nonneg_right hg₂ (neg_nonneg.mpr hh₂))
  have hi {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) : IntervalIntegrable w volume a b :=
    (show ContinuousOn w (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  have hgi : IntervalIntegrable (fun x => D * -g' x) volume a b := (hi hc₁).neg.const_mul D
  have hhi : IntervalIntegrable (fun x => C * -h' x) volume a b := (hi hc₂).neg.const_mul C
  have hle : |∫ x in a..b, f' x * v x| ≤ 3*C*D := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (.of_forall fun x hx => hgt x (Ioc_subset_Icc_self hx)) (hgi.add hhi)).trans ?_
    rw [intervalIntegral.integral_add hgi hhi,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab] : ∀ x ∈ uIcc a b,
        HasDerivAt g (g' x) x) (hi hc₁),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab] : ∀ x ∈ uIcc a b,
        HasDerivAt h (h' x) x) (hi hc₂)]
    have h₁ := mul_le_mul_of_nonneg_left
      (show -(g b - g a) ≤ C by linarith [(hg₀ a hm).2.1,(hg₀ b hn).1]) hD
    have h₂ := mul_le_mul_of_nonneg_left
      (show -(h b - h a) ≤ 2*D by
        linarith [(abs_le.mp (hh₀ a hm).1).2,(abs_le.mp (hh₀ b hn).1).1]) hC
    linarith
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (show ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x by rwa [uIcc_of_le hab])
    (show ∀ x ∈ uIcc a b, HasDerivAt v (v' x) x by rwa [uIcc_of_le hab])
    (hi hc) (hi hc₃)]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (he b hn) (he a hm))) hle).trans_eq ?_)
  ring

def phase (z p : ℝ) := p^(3/2:ℝ) + z*p

def slope (z p : ℝ) := 3/2 * √p + z

def oscillatory (s z p : ℝ) := p^(-s) * sin (phase z p)

lemma phase_deriv (z p : ℝ) (hp : 0 < p) : HasDerivAt (phase z) (slope z p) p := by
  unfold phase slope
  rw [Real.sqrt_eq_rpow]
  simpa only [mul_one,show (3/2:ℝ)-1 = 1/2 by norm_num] using!
    (Real.hasDerivAt_rpow_const (p := 3/2) (Or.inl hp.ne')).add
      ((hasDerivAt_id' p).const_mul z)

lemma slope_deriv (z p : ℝ) (hp : 0 < p) :
    HasDerivAt (slope z) (3/2 * (1/2 * p^(-(1/2):ℝ))) p := by
  unfold slope
  simp_rw [Real.sqrt_eq_rpow]
  simpa only [show (1/2:ℝ)-1 = -(1/2) by norm_num] using!
    ((Real.hasDerivAt_rpow_const (p := 1/2) (Or.inl hp.ne')).const_mul (3/2)).add_const z

theorem oscillatory_bound {s δ : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b)
    (hδ : 0 < δ) (z : ℝ) (hv : ∀ p ∈ Icc a b, δ ≤ |slope z p|) :
    |∫ p in a..b, oscillatory s z p| ≤ 5 * a^(-s) * δ⁻¹ := by
  let g (p : ℝ) := p^(-s)
  let g' (p : ℝ) := -s * p^(-s-1)
  let h (p : ℝ) := (slope z p)⁻¹
  let h' (p : ℝ) := -(3/2 * (1/2 * p^(-(1/2):ℝ))) / (slope z p)^2
  let v (p : ℝ) := -cos (phase z p)
  let v' (p : ℝ) := sin (phase z p) * slope z p
  have hp (p : ℝ) (h : p ∈ Icc a b) : 0 < p := ha.trans_le h.1
  have hn (p : ℝ) (h : p ∈ Icc a b) : slope z p ≠ 0 := abs_pos.mp (hδ.trans_le (hv p h))
  have hg (p : ℝ) (hx : p ∈ Icc a b) : HasDerivAt g (g' p) p :=
    Real.hasDerivAt_rpow_const (Or.inl (hp p hx).ne')
  have hh (p : ℝ) (hx : p ∈ Icc a b) : HasDerivAt h (h' p) p :=
    (slope_deriv z p (hp p hx)).inv (hn p hx)
  have hv' (p : ℝ) (hx : p ∈ Icc a b) : HasDerivAt v (v' p) p := by
    simpa only [neg_mul,neg_neg] using! (phase_deriv z p (hp p hx)).cos.neg
  have he : (∫ p in a..b, oscillatory s z p) = ∫ p in a..b, (g p * h p) * v' p := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]
    intro p hx
    unfold oscillatory g h v'
    field_simp [hn p hx]
  rw [he]
  have hc₁ : ContinuousOn g' (Icc a b) := by
    unfold g'
    fun_prop (disch := exact fun x hx => (hp x hx).ne')
  have hc₂ : ContinuousOn h' (Icc a b) := by
    unfold h'
    exact ContinuousOn.div (by fun_prop (disch := exact fun x hx => (hp x hx).ne'))
      (by unfold slope; fun_prop) (fun x hx => pow_ne_zero _ (hn x hx))
  have hgc : ContinuousOn g (Icc a b) := fun x hx => (hg _ hx).continuousAt.continuousWithinAt
  have hhc : ContinuousOn h (Icc a b) := fun x hx => (hh _ hx).continuousAt.continuousWithinAt
  refine derivative_estimate (f := fun x => g x * h x)
    (f' := fun x => g' x * h x + g x * h' x)
    hab (fun x hx => (hg x hx).mul (hh x hx)) hg hh hv'
    (fun _ _ => rfl) (fun _ _ => rfl) ((hc₁.mul hhc).add (hgc.mul hc₂)) hc₁ hc₂
    (by unfold v' phase slope;fun_prop (disch := norm_num)) ?_ ?_ ?_
  · intro p _
    rw [show v p = -cos (phase z p) from rfl,abs_neg]
    exact abs_cos_le_one _
  · intro p hx
    have hxp := hp p hx
    exact ⟨Real.rpow_nonneg hxp.le _, Real.rpow_le_rpow_of_nonpos ha hx.1 (neg_nonpos.mpr hs),
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by positivity)⟩
  intro p hx
  have hxp := hp p hx
  refine ⟨?_,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)⟩
  rw [show h p = (slope z p)⁻¹ from rfl,abs_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ (hv p hx)

end Kpz.Profile.Step
