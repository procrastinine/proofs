module

public import Kpz.Profile.WaveQuarticLaplace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Normalizing the subtracted cosine transform

The two subtractions make the singularity of order `11/3`
integrable. The computation below uses the full frequency line.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Kpz.Profile.Quartic

def correction (x : ℝ) := cos x - 1 + x^2/2

lemma correction_nonneg (x : ℝ) : 0 ≤ correction x := by
  unfold correction
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x)]

@[simp] lemma correction_zero : correction 0 = 0 := by simp [correction]

private lemma half_mass :
    (∫ x : ℝ in Ioi 0, correction x * x^(-11/3:ℝ)) = π / (√3 * Gamma (11/3)) := by
  let f (y x : ℝ) := y^(8/3:ℝ) * (exp (-y*x) * correction x)
  have hγ := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 11/3)
  have he : (∫ x : ℝ in Ioi 0, Gamma (11/3) * (correction x * x^(-11/3:ℝ))) = π / √3 := by
    refine laplace_swap (f := f) (u := fun y => y^(-1/3:ℝ) / (1+y^2))
      (by dsimp [Function.uncurry,f,correction]; fun_prop) ?_ (fun y hy => by positivity)
      ?_ ?_ (by positivity) rational_integral
    · exact fun y x hy _ => mul_nonneg (Real.rpow_nonneg hy.le _)
        (mul_nonneg (exp_pos _).le (correction_nonneg x))
    · intro y hy
      unfold f correction
      rw [integral_const_mul,damped_remainder hy,
        show (-1/3:ℝ) = (8/3:ℝ)-(3:ℕ) by norm_num,Real.rpow_sub hy,Real.rpow_natCast,
        ← mul_div_assoc,mul_one,div_div]
    · intro x hx
      have hh (y : ℝ) : f y x = correction x * (y^(8/3:ℝ) * exp (-x*y)) := by
        unfold f
        rw [show -y*x = -x*y by ring]
        ring
      simp only [hh]
      rw [integral_const_mul]
      have hv := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one
        (by norm_num : (-1:ℝ) < 8/3) hx
      rw [show -((8/3:ℝ)+1)/1 = -11/3 by norm_num,
        show ((8/3:ℝ)+1)/1 = 11/3 by norm_num] at hv
      simp only [Real.rpow_one,one_div,inv_one,mul_one] at hv
      rw [hv]
      ring
  rw [integral_const_mul] at he
  rw [← div_div]
  exact (eq_div_iff hγ.ne').mpr ((mul_comm _ _).trans he)

private lemma full_mass :
    (∫ x : ℝ, correction x * |x|^(-11/3:ℝ)) = 2*π / (√3 * Gamma (11/3)) := by
  have he (x : ℝ) : correction |x| = correction x := by
    simp [correction]
  have hh := integral_comp_abs (f := fun x : ℝ => correction x * x^(-11/3:ℝ))
  simp only [he,half_mass] at hh
  rw [hh]
  ring

theorem correction_integral (t : ℝ) :
    Integrable (fun x : ℝ => correction (x*t) * |x|^(-11/3:ℝ)) ∧
    (∫ x : ℝ, correction (x*t) * |x|^(-11/3:ℝ)) =
      |t|^(8/3:ℝ) * (2*π / (√3 * Gamma (11/3))) := by
  by_cases ht : t = 0
  · simp [ht,Real.zero_rpow (show (8/3:ℝ) ≠ 0 by norm_num)]
  let g (x : ℝ) := correction x * |x|^(-11/3:ℝ)
  have hg : (∫ x, g x) = 2*π / (√3 * Gamma (11/3)) := full_mass
  have hi : Integrable g := by
    by_contra h
    rw [integral_undef h] at hg
    have := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 11/3)
    exact (show 0 < 2*π / (√3 * Gamma (11/3)) by positivity).ne hg
  have hh (x : ℝ) : correction (x*t) * |x|^(-11/3:ℝ) = |t|^(11/3:ℝ) * g (t*x) := by
    unfold g
    rw [mul_comm x t,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      show (-11/3:ℝ) = -(11/3:ℝ) by ring,Real.rpow_neg (abs_nonneg t)]
    have := Real.rpow_pos_of_pos (abs_pos.mpr ht) (11/3:ℝ)
    field_simp
  simp only [hh]
  refine ⟨((integrable_comp_mul_left_iff g ht).mpr hi).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,hg,abs_inv,
    ← mul_assoc,← Real.rpow_neg_one,← Real.rpow_add (abs_pos.mpr ht),
    show (11/3:ℝ)+(-1) = 8/3 by norm_num]

end Kpz.Profile.Quartic
