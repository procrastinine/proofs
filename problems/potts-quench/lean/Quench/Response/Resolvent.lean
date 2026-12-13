module

public import Quench.Response.Moments

/-!
# Inverting the spacelike filters

The positive arguments of the double resolvent determine the spectrum. Repeated
differentiation gives all mixed moments in bounded coordinates, with the original
integrability assumption supplying exactly the required tilt.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal

namespace Quench

/-- A real resolvent with an extra power for each differentiation. -/
def powerRes (m : ℕ) (s : ℝ) (a : ℝ≥0) := ((s + (a : ℝ))⁻¹) ^ (m + 2)

theorem powerRes_measurable (m : ℕ) (s : ℝ) : Measurable (powerRes m s) := by
  unfold powerRes
  fun_prop

theorem powerRes_pos (m : ℕ) {s : ℝ} (hs : 0 < s) (a : ℝ≥0) : 0 < powerRes m s a := by
  unfold powerRes
  positivity

theorem powerRes_deriv (m : ℕ) {s : ℝ} (hs : 0 < s) (a : ℝ≥0) :
    HasDerivAt (fun x => powerRes m x a)
      (-(m + 2 : ℝ) * powerRes (m + 1) s a) s := by
  have hp : s + (a : ℝ) ≠ 0 := by positivity
  have h := (((hasDerivAt_id' s).add_const (a : ℝ)).inv hp).pow (m + 2)
  apply h.congr_deriv
  simp only [Pi.inv_apply, powerRes, Nat.cast_add, Nat.cast_ofNat, show m + 2 - 1 = m + 1 by omega,
    div_eq_mul_inv, ← inv_pow]
  ring

/-- Bounds are uniform as the shift varies over each positive half-line. -/
theorem powerRes_bound (m : ℕ) {s r : ℝ} (hr : 0 < r) (hs : r ≤ s) (a : ℝ≥0) :
    powerRes m s a ≤ (1 + r⁻¹) ^ (m + 2) * powerRes 0 1 a := by
  have h : (s + (a : ℝ))⁻¹ ≤ (1 + r⁻¹) * (1 + (a : ℝ))⁻¹ := by
    apply (inv_anti₀ (by positivity : 0 < r + (a : ℝ)) (add_le_add_left hs _)).trans
    have hb := res_bound (z := (r : ℂ)) (by simpa using hr.le)
      (Complex.ofReal_ne_zero.mpr hr.ne') a
    simpa only [res, norm_inv, ← Complex.ofReal_add, Complex.norm_of_nonneg hr.le,
      Complex.norm_of_nonneg (by positivity : 0 ≤ r + (a : ℝ))] using hb
  have hs' := hr.trans_le hs
  have ha : (1 + (a : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  unfold powerRes
  refine (pow_le_pow_left₀ (by positivity) h (m + 2)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ha
    (show (0 : ℕ) + 2 ≤ m + 2 by omega)) (by positivity)

def resolventMoment (μ : Measure Cone) (m n : ℕ) (s t : ℝ) : ℝ :=
  ∫ p, powerRes m s p.1 * powerRes n t p.2 ∂μ

theorem reading_real (μ : Measure Cone) (s t : ℝ) :
    reading μ s t = (resolventMoment μ 0 0 s t : ℂ) := by
  rw [reading, resolventMoment, ← integral_complex_ofReal]
  simp only [probe, res, powerRes, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_add]

theorem product_bound (m n : ℕ) {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : s ≤ x) (hy : t ≤ y) (p : Cone) :
    ‖powerRes m x p.1 * powerRes n y p.2‖ ≤
      ((1 + s⁻¹) ^ (m + 2) * (1 + t⁻¹) ^ (n + 2)) * weight p := by
  have h1 := (powerRes_pos m (hs.trans_le hx) p.1).le
  have h2 := (powerRes_pos n (ht.trans_le hy) p.2).le
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
  refine (mul_le_mul (powerRes_bound m hs hx p.1) (powerRes_bound n ht hy p.2)
    h2 (h1.trans (powerRes_bound m hs hx p.1))).trans_eq ?_
  rw [mul_mul_mul_comm]
  simp only [weight, powerRes, mul_pow, zero_add]

theorem product_measurable (m n : ℕ) (s t : ℝ) :
    Measurable (fun p : Cone => powerRes m s p.1 * powerRes n t p.2) :=
  ((powerRes_measurable _ _).comp measurable_fst).mul
    ((powerRes_measurable _ _).comp measurable_snd)

variable {μ ν : Measure Cone}

theorem product_integrable (hμ : Integrable weight μ)
    (m n : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun p : Cone => powerRes m s p.1 * powerRes n t p.2) μ :=
  (hμ.const_mul _).mono' (product_measurable m n s t).aestronglyMeasurable
    (ae_of_all μ (product_bound m n hs ht le_rfl le_rfl))

theorem resolventMoment_deriv_left (hμ : Integrable weight μ)
    (m n : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun x => resolventMoment μ m n x t)
      (-(m + 2 : ℝ) * resolventMoment μ (m + 1) n s t) s := by
  let F (x : ℝ) (p : Cone) := powerRes m x p.1 * powerRes n t p.2
  let G (x : ℝ) (p : Cone) := -(m + 2 : ℝ) * (powerRes (m + 1) x p.1 * powerRes n t p.2)
  let C := (1 + (s/2)⁻¹) ^ (m + 1 + 2) * (1 + t⁻¹) ^ (n + 2)
  have bound : ∀ᵐ p ∂μ, ∀ x ∈ Ioi (s/2), ‖G x p‖ ≤ ‖-(m + 2 : ℝ)‖ * (C * weight p) := by
    refine ae_of_all μ fun p x hx => ?_
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (product_bound _ _ (half_pos hs) ht
      (le_of_lt (show s/2 < x from hx)) le_rfl p) (norm_nonneg _)
  have der : ∀ᵐ p ∂μ, ∀ x ∈ Ioi (s/2), HasDerivAt (fun x => F x p) (G x p) x := by
    refine ae_of_all μ fun p x hx => ?_
    apply ((powerRes_deriv m ((half_pos hs).trans hx) p.1).mul_const
      (powerRes n t p.2)).congr_deriv
    exact mul_assoc _ _ _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioi_mem_nhds (half_lt_self hs)) (Eventually.of_forall fun x =>
      (product_measurable m n x t).aestronglyMeasurable)
    (product_integrable hμ m n hs ht)
    ((product_measurable (m+1) n s t).aestronglyMeasurable.const_mul _)
    bound ((hμ.const_mul C).const_mul _) der
  simpa only [F, G, integral_const_mul, resolventMoment] using h.2

theorem resolventMoment_deriv_right (hμ : Integrable weight μ)
    (m n : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun y => resolventMoment μ m n s y)
      (-(n + 2 : ℝ) * resolventMoment μ m (n + 1) s t) t := by
  let F (y : ℝ) (p : Cone) := powerRes m s p.1 * powerRes n y p.2
  let G (y : ℝ) (p : Cone) := -(n + 2 : ℝ) * (powerRes m s p.1 * powerRes (n + 1) y p.2)
  let C := (1 + s⁻¹) ^ (m + 2) * (1 + (t/2)⁻¹) ^ (n + 1 + 2)
  have bound : ∀ᵐ p ∂μ, ∀ y ∈ Ioi (t/2), ‖G y p‖ ≤ ‖-(n + 2 : ℝ)‖ * (C * weight p) := by
    refine ae_of_all μ fun p y hy => ?_
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (product_bound _ _ hs (half_pos ht)
      le_rfl (le_of_lt (show t/2 < y from hy)) p) (norm_nonneg _)
  have der : ∀ᵐ p ∂μ, ∀ y ∈ Ioi (t/2), HasDerivAt (fun y => F y p) (G y p) y := by
    refine ae_of_all μ fun p y hy => ?_
    apply ((powerRes_deriv n ((half_pos ht).trans hy) p.2).const_mul
      (powerRes m s p.1)).congr_deriv
    exact mul_left_comm _ _ _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioi_mem_nhds (half_lt_self ht)) (Eventually.of_forall fun y =>
      (product_measurable m n s y).aestronglyMeasurable)
    (product_integrable hμ m n hs ht)
    ((product_measurable m (n+1) s t).aestronglyMeasurable.const_mul _)
    bound ((hμ.const_mul C).const_mul _) der
  simpa only [F, G, integral_const_mul, resolventMoment] using h.2

/-- Every higher resolvent coefficient agrees once the double reading agrees. -/
theorem resolventMoment_eq (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (hr : ∀ s t : ℝ, 0 < s → 0 < t → reading μ s t = reading ν s t) :
    ∀ (m n : ℕ) (s t : ℝ), 0 < s → 0 < t →
      resolventMoment μ m n s t = resolventMoment ν m n s t := by
  have hleft : ∀ (m : ℕ) (s t : ℝ), 0 < s → 0 < t →
      resolventMoment μ m 0 s t = resolventMoment ν m 0 s t := by
    intro m
    induction m with
    | zero =>
      intro s t hs ht
      apply Complex.ofReal_injective
      rw [← reading_real, ← reading_real]
      exact hr s t hs ht
    | succ m ih =>
      intro s t hs ht
      have hev : (fun x => resolventMoment μ m 0 x t) =ᶠ[𝓝 s]
          (fun x => resolventMoment ν m 0 x t) :=
        (lt_mem_nhds hs).mono (fun x hx => ih x t hx ht)
      have hp : 0 < (m : ℝ) + 2 := by positivity
      apply mul_left_cancel₀ (neg_ne_zero.mpr hp.ne')
      exact (resolventMoment_deriv_left hμ m 0 hs ht).unique
        ((resolventMoment_deriv_left hν m 0 hs ht).congr_of_eventuallyEq hev)
  intro m n
  induction n with
  | zero => exact hleft m
  | succ n ih =>
    intro s t hs ht
    have hev : (fun y => resolventMoment μ m n s y) =ᶠ[𝓝 t]
        (fun y => resolventMoment ν m n s y) :=
      (lt_mem_nhds ht).mono (fun y hy => ih s y hs hy)
    have hp : 0 < (n : ℝ) + 2 := by positivity
    apply mul_left_cancel₀ (neg_ne_zero.mpr hp.ne')
    exact (resolventMoment_deriv_right hμ m n hs ht).unique
      ((resolventMoment_deriv_right hν m n hs ht).congr_of_eventuallyEq hev)

theorem weight_measurable : Measurable weight := by
  unfold weight
  fun_prop

/-- The filtered real readings distinguish measures on the full cone, including its edges. -/
theorem reading_ext (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (hr : ∀ s t : ℝ, 0 < s → 0 < t → reading μ s t = reading ν s t) : μ = ν := by
  let f := fun p : Cone => (1 + (p.1 : ℝ))⁻¹
  let g := fun p : Cone => (1 + (p.2 : ℝ))⁻¹
  have hf : Continuous f := by
    unfold f
    fun_prop (disch := intro x; positivity)
  have hg : Continuous g := by
    unfold g
    fun_prop (disch := intro x; positivity)
  have hb (a : ℝ≥0) : (1 + (a : ℝ))⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  apply weighted_moments_ext weight_measurable weight_pos hμ hν
    (unitTest f hf (fun p => hb p.1)) (unitTest g hg (fun p => hb p.2))
  · intro x y h1 h2
    simp only [unitTest_apply, f, g, inv_inj, add_right_inj] at h1 h2
    exact Prod.ext (NNReal.coe_injective h1) (NNReal.coe_injective h2)
  · intro m n
    have h (p : Cone) : weight p * (f p ^ m * g p ^ n) =
        powerRes m 1 p.1 * powerRes n 1 p.2 := by
      unfold f g powerRes weight
      ring
    simp only [unitTest_apply, h]
    exact resolventMoment_eq hμ hν hr m n 1 1 one_pos one_pos

end Quench
end
