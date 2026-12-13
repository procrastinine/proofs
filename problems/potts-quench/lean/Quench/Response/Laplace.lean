module

public import Quench.Response.Boost

/-!
# Recovering the spectral measure

A single imaginary-time autocorrelation suffices when the spacelike front and the
excitation threshold agree. The two-dimensional Laplace transform becomes a function
of the product of its arguments. Conversely, that collapse characterises the front.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal

namespace Quench

/-- A Euclidean probe in the two null energies. -/
def heat (s t : ℝ) (p : Cone) : ℝ :=
  Real.exp (-s * (p.1 : ℝ)) * Real.exp (-t * (p.2 : ℝ))

def laplace (μ : Measure Cone) (s t : ℝ) := ∫ p, heat s t p ∂μ

theorem heat_measurable (s t : ℝ) : Measurable (heat s t) := by
  unfold heat
  fun_prop

theorem heat_pos (s t : ℝ) (p : Cone) : 0 < heat s t p :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem exp_powerRes {s : ℝ} (hs : 0 < s) (a : ℝ≥0) :
    Real.exp (-s * (a : ℝ)) ≤ (2 / s) ^ 2 * powerRes 0 (2 / s) a := by
  have hp : 0 < s * (a : ℝ) / 2 + 1 := by positivity
  calc
    _ = ((Real.exp (s * (a : ℝ) / 2))⁻¹) ^ 2 := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]
      congr 1
      ring
    _ ≤ ((s * (a : ℝ) / 2 + 1)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hp (Real.add_one_le_exp _)) 2
    _ = _ := by
      simp only [powerRes, zero_add, ← mul_pow]
      congr 1
      field_simp
      ring

variable {μ ν : Measure Cone}

theorem heat_integrable (hμ : Integrable weight μ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (heat s t) μ := by
  have hi := product_integrable hμ 0 0 (by positivity : 0 < 2 / s) (by positivity : 0 < 2 / t)
  apply (hi.const_mul ((2 / s) ^ 2 * (2 / t) ^ 2)).mono' (heat_measurable _ _).aestronglyMeasurable
  refine ae_of_all μ fun p => ?_
  rw [Real.norm_of_nonneg (heat_pos _ _ _).le]
  exact (mul_le_mul (exp_powerRes hs p.1) (exp_powerRes ht p.2)
    (Real.exp_pos _).le ((Real.exp_pos _).le.trans (exp_powerRes hs p.1))).trans_eq
    (mul_mul_mul_comm _ _ _ _)

theorem exp_test (a : ℝ≥0) : Real.exp (-(a : ℝ)) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩

/-- Positive integer heat times on a rectangular grid already distinguish spectra. -/
theorem laplace_ext_grid (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (he : ∀ m n : ℕ, laplace μ (m + 1) (n + 1) = laplace ν (m + 1) (n + 1)) : μ = ν := by
  let f := fun p : Cone => Real.exp (-(p.1 : ℝ))
  let g := fun p : Cone => Real.exp (-(p.2 : ℝ))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  apply weighted_moments_ext (heat_measurable 1 1) (heat_pos 1 1)
    (heat_integrable hμ one_pos one_pos) (heat_integrable hν one_pos one_pos)
    (unitTest f hf (fun p => exp_test p.1)) (unitTest g hg (fun p => exp_test p.2))
  · intro x y h₁ h₂
    simp only [unitTest_apply, f, g, Real.exp_eq_exp, neg_inj] at h₁ h₂
    exact Prod.ext (NNReal.coe_injective h₁) (NNReal.coe_injective h₂)
  · intro m n
    have h (p : Cone) : heat 1 1 p * (f p ^ m * g p ^ n) = heat (m + 1) (n + 1) p := by
      unfold f g heat
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [unitTest_apply, h]
    exact he m n

theorem laplace_ext (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (he : ∀ s t : ℝ, 0 < s → 0 < t → laplace μ s t = laplace ν s t) : μ = ν :=
  laplace_ext_grid hμ hν (fun _ _ => he _ _ (by positivity) (by positivity))

theorem laplace_boost (μ : Measure Cone) {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    laplace (μ.map (boost c)) s t = laplace μ (s * c) (t / c) := by
  rw [laplace, integral_map (boost_measurable c).aemeasurable
    (heat_measurable _ _).aestronglyMeasurable, laplace]
  apply integral_congr_ae
  refine ae_of_all μ fun p => ?_
  simp only [heat, boost_fst hc, boost_snd hc]
  congr 2 <;> ring

/-- An entire family of two-variable heat readings is determined by one positive ray. -/
theorem Front.laplace_eq (hf : Front μ) (hμ : Integrable weight μ)
    {s t u v : ℝ} (hs : 0 < s) (hu : 0 < u) (h : s * t = u * v) :
    laplace μ s t = laplace μ u v := by
  have hc := div_pos hu hs
  have h₁ : s * (u / s) = u := by field_simp
  have h₂ : t / (u / s) = v := by
    field_simp
    nlinarith
  have b := laplace_boost μ hc s t
  rwa [hf.boostInvariant hμ _ hc, h₁, h₂] at b

/-- Coincident speeds imply Euclidean boost invariance. -/
theorem Front.radial (hf : Front μ) (hμ : Integrable weight μ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    laplace μ s t = laplace μ (Real.sqrt (s * t)) (Real.sqrt (s * t)) :=
  hf.laplace_eq hμ hs (Real.sqrt_pos.mpr (mul_pos hs ht))
    (Real.mul_self_sqrt (mul_pos hs ht).le).symm

/-- The spacelike tests are equivalent to collapse of the two-variable heat reading. -/
theorem front_iff_radial (hμ : Integrable weight μ) :
    Front μ ↔ ∀ s t : ℝ, 0 < s → 0 < t →
      laplace μ s t = laplace μ (Real.sqrt (s * t)) (Real.sqrt (s * t)) := by
  refine ⟨fun hf _ _ hs ht => hf.radial hμ hs ht, fun he => ?_⟩
  apply (front_iff_boostInvariant hμ).mpr
  intro c hc
  apply laplace_ext (integrable_weight_boost hμ hc) hμ
  intro s t hs ht
  rw [laplace_boost μ hc, he _ _ (mul_pos hs hc) (div_pos ht hc),
    show s * c * (t / c) = s * t by field_simp]
  exact (he s t hs ht).symm

/-- Two spectra with the same autocorrelation and the same front coincide. -/
theorem spectral_universality (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (hf : Front μ) (hg : Front ν)
    (hc : ∀ r : ℝ, 0 < r → laplace μ r r = laplace ν r r) : μ = ν := by
  apply laplace_ext hμ hν
  intro s t hs ht
  rw [hf.radial hμ hs ht, hg.radial hν hs ht]
  exact hc _ (Real.sqrt_pos.mpr (mul_pos hs ht))

end Quench
end
