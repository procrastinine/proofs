module

public import Squeezing.MixedNoiseUncertainty

@[expose] public section

/-!
# First and second moments of the averaged density matrix

A common Gaussian rotation attenuates the mean and the cross moment
by the same factor. Its effect on the transverse diagonal depends
on the longitudinal second moment before averaging. The calculation
uses no assumption on how the initial spin state was prepared.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Conjecture FieldRotation Mixed MeasureTheory ProbabilityTheory
open scoped NNReal

variable {N : ℕ} {ρ : Op N} {d : ℝ≥0} {q : ℝ}

theorem average_x (hy : mean ρ (jy N) = 0) (d : ℝ≥0) :
    mean (common d ρ) (jx N) = attenuation d * mean ρ (jx N) := by
  have he (θ : ℝ) :
      mean (evolve (rot θ) ρ) (jx N) = Real.cos θ * mean ρ (jx N) := by
    rw [rotated_readout _ _ (rotates_x _ _),mean_spin,transverse_mean,hy]
    ring
  have hc := integral_cos 1 d
  simp only [one_mul,one_pow,mul_one] at hc
  rw [integrate_mean]
  simp_rw [he]
  rw [integral_mul_const,hc,attenuation]

theorem average_magnetization (hy : mean ρ (jy N) = 0) (d : ℝ≥0) :
    magnetization (common d ρ) = attenuation d * magnetization ρ := by
  rw [magnetization,average_x hy,magnetization,mul_left_comm]

theorem average_plane (hy : mean ρ (jy N) = 0) (hz : mean ρ (jz N) = 0)
    (d : ℝ≥0) (u v : ℝ) : mean (common d ρ) (transverse N u v) = 0 := by
  have he (θ : ℝ) : mean (evolve (rot θ) ρ) (transverse N u v) +
      mean (evolve (rot (-θ)) ρ) (transverse N u v) = 0 := by
    rw [rotated_readout _ _ (rotates_plane _ _ _ _),rotated_readout _ _ (rotates_plane _ _ _ _),
      mean_spin,mean_spin,transverse_mean,transverse_mean,hy,hz,Real.sin_neg]
    ring
  have h := paired ρ (transverse N u v) d
  simp_rw [he,integral_zero] at h
  linarith only [h]

theorem raw_rotation (ρ : Op N) (θ u v : ℝ) :
    mean (evolve (rot θ) ρ) ((transverse N u v)^2) +
    mean (evolve (rot (-θ)) ρ) ((transverse N u v)^2) =
      (u^2*(mean ρ ((jx N)^2)+mean ρ ((jy N)^2))+2*v^2*mean ρ ((jz N)^2)) +
      (2*u*v*mean ρ (jy N*jz N+jz N*jy N))*Real.cos θ +
      (u^2*(mean ρ ((jy N)^2)-mean ρ ((jx N)^2)))*Real.cos (2*θ) := by
  rw [rotated_readout _ _ (rotates_square _ _ _ _),
    rotated_readout _ _ (rotates_square _ _ _ _),Real.cos_neg,Real.sin_neg,neg_mul,
    mean_squares,transverse_square,Real.cos_two_mul' θ]
  linear_combination u^2*(mean ρ ((jx N)^2)+mean ρ ((jy N)^2))*Real.sin_sq_add_cos_sq θ

theorem average_square (ρ : Op N) (d : ℝ≥0) (u v : ℝ) :
    4/(N:ℝ)*mean (common d ρ) ((transverse N u v)^2) =
      ((1+Real.exp (-(2*(d:ℝ))))/2 * secondY ρ +
       (1-Real.exp (-(2*(d:ℝ))))/2 * secondX ρ)*u^2 +
      2*(attenuation d*cross ρ)*u*v + secondZ ρ*v^2 := by
  have h := paired ρ ((transverse N u v)^2) d
  simp_rw [raw_rotation] at h
  rw [integrate_trig] at h
  unfold secondX secondY secondZ cross
  linear_combination (2/(N:ℝ))*h

theorem average_secondY (ρ : Op N) (d : ℝ≥0) :
    secondY (common d ρ) = Real.exp (-(d:ℝ))*secondY ρ +
      (1-Real.exp (-(d:ℝ)))^2/2*secondY ρ +
      (1-Real.exp (-(2*(d:ℝ))))/2*secondX ρ := by
  have h := average_square ρ d 1 0
  rw [secondY,jy,←attenuation_four]
  rw [←attenuation_four] at h
  linear_combination h

theorem average_secondZ (ρ : Op N) (d : ℝ≥0) :
    secondZ (common d ρ) = secondZ ρ := by
  have h := average_square ρ d 0 1
  rw [PathQuench.transverse_z] at h
  rw [secondZ]
  linear_combination h

theorem average_cross (ρ : Op N) (d : ℝ≥0) :
    cross (common d ρ) = attenuation d * cross ρ := by
  have h := average_square ρ d 1 1
  rw [transverse_normalized,average_secondY,average_secondZ,←attenuation_four] at h
  linear_combination h/2

theorem witness_plane_general (hN : 0 < N) (hy : mean ρ (jy N) = 0) (hz : mean ρ (jz N) = 0) :
    Witness ρ q ↔ magnetization ρ ≠ 0 ∧
      ∃ u v : ℝ, u^2 + v^2 = 1 ∧ secondY ρ*u^2 + 2*cross ρ*u*v + secondZ ρ*v^2 ≤
        q * magnetization ρ^2 := by
  have hM : 0 < mean ρ (jx N)^2 ↔ magnetization ρ ≠ 0 := by
    rw [magnetization,sq_pos_iff,mul_ne_zero_iff]
    exact (and_iff_right (by positivity)).symm
  have he (u v : ℝ) :
      (N:ℝ) * noise ρ (transverse N u v) ≤ q * mean ρ (jx N)^2 ↔
      secondY ρ*u^2 + 2*cross ρ*u*v + secondZ ρ*v^2 ≤ q * magnetization ρ^2 := by
    rw [noise,transverse_mean,hy,hz,mul_zero,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),
      sub_zero]
    have ht := transverse_normalized ρ u v
    rw [←ht,magnetization]
    have hp : 0 < 4/(N:ℝ)^2 := by positivity
    conv_lhs => rw [←mul_le_mul_iff_right₀ hp]
    field_simp
    constructor <;> intro h <;> linarith only [h]
  simp only [Witness,hy,hz,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,hM]
  constructor
  · rintro ⟨hp,a,u,v,hunit,ho,hcost⟩
    have hx := (sq_pos_iff.mp (hM.mpr hp))
    have ha := (mul_eq_zero.mp ho).resolve_right hx
    subst a
    rw [SpinLimit.zero_axis] at hcost
    exact ⟨hp,u,v,by simpa using hunit,(he u v).mp hcost⟩
  · rintro ⟨hp,u,v,hunit,hcost⟩
    refine ⟨hp,0,u,v,by simpa using hunit,zero_mul _,?_⟩
    rw [SpinLimit.zero_axis]
    exact (he u v).mpr hcost

theorem witness_plane (hN : 0 < N) (hy : mean ρ (jy N) = 0) (hz : mean ρ (jz N) = 0)
    (hq : secondZ ρ = 1) :
    Witness ρ q ↔ magnetization ρ ≠ 0 ∧
      ∃ u v : ℝ, u^2 + v^2 = 1 ∧ secondY ρ*u^2 + 2*cross ρ*u*v + v^2 ≤
        q * magnetization ρ^2 := by
  simpa only [hq,one_mul] using (witness_plane_general (q:=q) hN hy hz)

end Squeezing.MixedNoise
