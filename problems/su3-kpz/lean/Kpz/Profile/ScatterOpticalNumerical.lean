import Kpz.Profile.ScatterOpticalNormalizer
import Kpz.Profile.WaveFrequencyPower

/-!
# Elementary upper estimates for the two normalization constants

Logarithmic convexity of the Gamma function on [2,5/2] controls
the first normalizing constant. For the second it suffices to split
the defining integral at two and compare it with two powers.
-/

noncomputable section
open Real MeasureTheory Set

namespace Kpz.Profile.Optical
open Kpz.Transport

private lemma gamma_bound :
    Real.Gamma (7/6)^6 ≤ (6/7)^6*(3/4)^2*π := by
  have he := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<5/2)
    (by norm_num : (0:ℝ)<2/3) (by norm_num : (0:ℝ)<1/3) (by norm_num)
  rw [show (2/3:ℝ)*2+(1/3)*(5/2) = 7/6+1 by norm_num,Real.Gamma_add_one (by norm_num),
    Real.Gamma_two,Real.one_rpow,one_mul] at he
  have hp := pow_le_pow_left₀ (by positivity) he 6
  rw [←Real.rpow_mul_natCast (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<5/2)).le,
    show (1/3:ℝ)*(6:ℕ) = 2 by norm_num,Real.rpow_two,
    show (5/2:ℝ) = 3/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
    show (3/2:ℝ) = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq,mul_pow _ _ 2,mul_pow _ _ 2,Real.sq_sqrt Real.pi_pos.le,
    mul_pow _ _ 6] at hp
  linarith

lemma normalizer_le : normalizer ≤ 13/6 := by
  apply (show Odd (3:ℕ) by decide).strictMono_pow.le_iff_le.mp
  have he : Real.Gamma (1/6) = 6*Real.Gamma (7/6) := by
    rw [show (7/6:ℝ) = 1/6+1 by norm_num,Real.Gamma_add_one (by norm_num)]
    ring
  have hp : (2^(4/3:ℝ))^3 = (16:ℝ) := by
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hπ : 3.14^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le _
  calc
    _ = 432*Real.Gamma (7/6)^6/π^3 := by
      rw [normalizer,he,div_pow,mul_pow,mul_pow,hp]
      ring
    _ ≤ 432*((6/7)^6*(3/4)^2*π)/π^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gamma_bound (by norm_num)) (by positivity)
    _ = 243*(6/7)^6/π^2 := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

private def scaledWeight (t : ℝ) := t/(1+√(1+t^2))

private lemma scaledWeight_bound {t : ℝ} (ht : 0 < t) :
    |scaledWeight t| ≤ (1/2)*t^(1:ℝ) ∧ |scaledWeight t| ≤ 1 := by
  have he : 1 ≤ √(1+t^2) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t) : 1 ≤ 1+t^2)
  have hg : t ≤ √(1+t^2) := by
    simpa only [Real.sqrt_sq ht.le] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) : t^2 ≤ 1+t^2)
  rw [scaledWeight,abs_of_pos (by positivity),Real.rpow_one,
    div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · nlinarith
  · linarith

lemma smoothNormalizer_le : smoothNormalizer ≤ 36/5 := by
  have hm : Measurable scaledWeight := by unfold scaledWeight; fun_prop
  have hb := (Frequency.weighted_power hm (A := 1/2) (B := 1)
    (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1/3) (by norm_num : (1:ℝ)/3 < 1)
      (fun _ ht => (scaledWeight_bound ht).1) (fun _ ht => (scaledWeight_bound ht).2)).2
  let f := fun y : ℝ => scaledWeight y * weight (1/3) y
  have he : smoothNormalizer = ∫ x, f |x| := by
    unfold smoothNormalizer
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x = 0
    · simp [hx,f,scaledWeight,Real.zero_rpow (by norm_num : (-1/3:ℝ) ≠ 0)]
    have hp := abs_pos.mpr hx
    dsimp only [f,scaledWeight,weight]
    rw [abs_abs,sq_abs,show (-1/3:ℝ)=1+(-1-1/3) by norm_num,Real.rpow_add hp,Real.rpow_one]
    ring
  rw [he,integral_comp_abs]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have h2 : (2:ℝ)^(-(1/3:ℝ)) ≤ 4/5 := by
    apply (show Odd (3:ℕ) by decide).strictMono_pow.le_iff_le.mp
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  norm_num at h2 ⊢
  linarith

end Kpz.Profile.Optical
