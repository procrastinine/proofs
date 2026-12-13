import Kpz.Profile.WaveFrequencyPower

/-!
# A cosine kernel of arbitrarily high order

Taking a sufficiently high integer power of the cosine departure
gives a positive kernel for any positive moment. The power may
exceed the desired order by an arbitrary amount, which will allow
us to compare moments by a momentum estimate of fixed order in time.
-/

noncomputable section
open Real Filter Set MeasureTheory
namespace Kpz.Profile.Frequency

open Kpz.Transport

def cosinePower (n : ℕ) (u : ℝ) := (1-cos u)^(n+1)

def cosineIntegral (n : ℕ) (p : ℝ) :=
  ∫ u in Ioi 0, cosinePower n u * weight p u

lemma cosinePower_nonneg (n : ℕ) (u : ℝ) : 0 ≤ cosinePower n u :=
  pow_nonneg (sub_nonneg.mpr (cos_le_one _)) _

lemma cosinePower_small (n : ℕ) (u : ℝ) : cosinePower n u ≤ u^(2*(n+1)) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one u))
    (by linarith [one_sub_sq_div_two_le_cos (x := u),sq_nonneg u]) _

lemma cosinePower_large (n : ℕ) (u : ℝ) : cosinePower n u ≤ 2^(n+1) :=
  pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one _)) (by linarith [neg_one_le_cos u]) _

variable {n : ℕ} {p x : ℝ}

lemma cosinePower_integrable (hp : 0 < p) (hn : p < 2*((n:ℝ)+1)) :
    IntegrableOn (fun u => cosinePower n u * weight p u) (Ioi 0) := by
  refine (weighted_power (f := cosinePower n)
    (by unfold cosinePower; fun_prop) zero_lt_one hp hn (A := 1) (B := 2^(n+1)) ?_ ?_).1
  · intro t _
    rw [abs_of_nonneg (cosinePower_nonneg _ _),one_mul,
      show 2*((n:ℝ)+1) = ↑(2*(n+1):ℕ) by push_cast; ring,Real.rpow_natCast]
    exact cosinePower_small _ _
  intro t _
  rw [abs_of_nonneg (cosinePower_nonneg _ _)]
  exact cosinePower_large _ _

theorem cosineIntegral_pos (hp : 0 < p) (hn : p < 2*((n:ℝ)+1)) :
    0 < cosineIntegral n p := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun u => mul_nonneg (cosinePower_nonneg _ u) (weight_nonneg _ _))
    (cosinePower_integrable hp hn)).mpr
  have hv : 0 < volume (Ioo (0:ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
  refine hv.trans_le (measure_mono fun u hu => ⟨?_,hu.1⟩)
  have he := Kpz.one_sub_cos_ge (show |u| ≤ 1 by rw [abs_of_pos hu.1]; exact hu.2.le)
  have h₀ : 0 < 1-cos u := lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hu.1)) he
  exact (mul_pos (pow_pos h₀ _) (Real.rpow_pos_of_pos (abs_pos.mpr hu.1.ne') _)).ne'

lemma cosinePower_dilate {x : ℝ} (hx : x ≠ 0) (n : ℕ) (p t : ℝ) :
    cosinePower n (x*t) * weight p t =
      |x|^(1+p) * (cosinePower n (|x| * t) * weight p (|x| * t)) := by
  have he : cosinePower n (x*t) = cosinePower n (|x| * t) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    simp [abs_of_nonpos h,cosinePower,neg_mul]
  have hh : |x|^(1+p) * |x|^(-1-p) = 1 := by
    rw [←Real.rpow_add (abs_pos.mpr hx),show 1+p+(-1-p) = 0 by ring,Real.rpow_zero]
  rw [he,weight,weight,abs_mul,abs_abs,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  linear_combination -(cosinePower n (|x| * t)*|t|^(-1-p)) * hh

theorem cosinePower_scaled (hp : 0 < p) (hn : p < 2*((n:ℝ)+1)) (hx : x ≠ 0) :
    IntegrableOn (fun t => cosinePower n (x*t)*weight p t) (Ioi 0) ∧
    (∫ t in Ioi 0, cosinePower n (x*t)*weight p t) = |x|^p * cosineIntegral n p := by
  have hx' := abs_pos.mpr hx
  let g := fun u => cosinePower n u * weight p u
  simp_rw [cosinePower_dilate hx]
  refine ⟨((integrableOn_Ioi_comp_mul_left_iff g 0 hx').mpr
    (by simpa only [mul_zero] using cosinePower_integrable hp hn)).const_mul _,?_⟩
  rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hx',mul_zero,smul_eq_mul,
    add_comm 1 p,Real.rpow_add_one hx'.ne']
  change |x|^p * |x| * (|x|⁻¹ * cosineIntegral n p) = _
  field_simp

end Kpz.Profile.Frequency
