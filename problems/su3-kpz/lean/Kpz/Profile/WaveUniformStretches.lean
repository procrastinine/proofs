module

public import Kpz.Profile.WaveUniformAngular
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Logarithmic stretch at the ends of a product

For the logarithm of a uniformly sampled singular value, moments
of the singular value and its reciprocal control an exponential
moment. A quadratic bound at the logarithm of this majorant gives
the mean square stretch directly.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {m B u : ℝ}

lemma quadratic_exp (hb : 4 ≤ B) (hu : 0 ≤ u) :
    u^2 ≤ B^2 + 4*B*(exp ((u-B)/2)-1) := by
  let y := (u-B)/2
  have hy : u = B+2*y := by unfold y; ring
  have hp : 0 ≤ B := by linarith only [hb]
  have hm : y^2 ≤ B*(exp y-1-y) := by
    rcases le_total (-2) y with h|h
    · have hs := pow_le_pow_left₀ (by linarith only [h] : 0 ≤ y/2+1)
        (Real.add_one_le_exp (y/2)) 2
      rw [sq (Real.exp _),← Real.exp_add,add_halves] at hs
      linarith only [mul_le_mul_of_nonneg_left hs hp,mul_le_mul_of_nonneg_right hb (sq_nonneg y)]
    · have hl : 0 ≤ y+B/2 := by linarith only [hy,hu]
      linarith only [mul_nonneg (show 0 ≤ -y by linarith only [h]) hl,
        mul_le_mul_of_nonneg_left h hp,mul_nonneg hp (Real.exp_pos y).le]
  change _ ≤ B^2 + 4*B*(exp y - 1)
  rw [hy]
  linarith only [hm]

def allowance (m : ℝ) := 5 + log m/2

lemma allowance_pos (hm : 1 ≤ m) : 4 ≤ allowance m := by
  unfold allowance
  linarith only [Real.log_nonneg hm]

lemma allowance_exp (hm : 1 ≤ m) : 9.1*m^(1/4:ℝ) ≤ exp (allowance m/2) := by
  have he : 9.1 ≤ exp (5/2) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/32+1) (Real.add_one_le_exp (5/32)) 16
    rw [← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(5/32) = 5/2 by norm_num] at h
    exact (by norm_num : (9.1:ℝ) ≤ (5/32+1)^16).trans h
  have hp := zero_lt_one.trans_le hm
  rw [allowance,add_div,Real.exp_add,Real.rpow_def_of_pos hp, show log m / 2 / 2 = log m*(1/4) by ring]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

def logRMS (μ : ProbabilityMeasure ℝ) := √(∫ x, x^2 ∂(μ : Measure ℝ))

theorem endpoint_stretch (μ : ProbabilityMeasure ℝ) (hm : 1 ≤ m)
    (hi : Integrable (fun x => exp (|x|/2)) (μ : Measure ℝ))
    (he : (∫ x, exp (|x|/2) ∂(μ : Measure ℝ)) ≤ 9.1*m^(1/4:ℝ)) :
    logRMS μ ≤ allowance m := by
  let B := allowance m
  have hb : 4 ≤ B := allowance_pos hm
  have hp : 0 ≤ B := by linarith only [hb]
  have hh : Integrable (fun x => exp ((|x|-B)/2)) (μ : Measure ℝ) := by
    simpa only [sub_div,Real.exp_sub] using hi.div_const (exp (B/2))
  have hh' : (∫ x, exp ((|x|-B)/2) ∂(μ : Measure ℝ)) ≤ 1 := by
    simp_rw [sub_div,Real.exp_sub]
    rw [integral_div,div_le_one (Real.exp_pos _)]
    exact he.trans (allowance_exp hm)
  let F := fun x : ℝ => B^2 + 4*B*(exp ((|x|-B)/2)-1)
  have hf : Integrable F (μ : Measure ℝ) :=
    (integrable_const _).add ((hh.sub (integrable_const _)).const_mul _)
  have hs (x : ℝ) : x^2 ≤ F x := by simpa only [sq_abs] using quadratic_exp hb (abs_nonneg x)
  have ht : Integrable (fun x : ℝ => x^2) (μ : Measure ℝ) :=
    hf.mono' (by fun_prop) (.of_forall fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hs x)
  refine Real.sqrt_le_iff.mpr ⟨hp,(integral_mono ht hf hs).trans ?_⟩
  unfold F
  have ht' : Integrable (fun x => 4*B*(exp ((|x|-B)/2)-1)) (μ : Measure ℝ) :=
    (hh.sub (integrable_const _)).const_mul _
  change _ ≤ B^2
  rw [integral_add (integrable_const _) ht',
    integral_const_mul,integral_sub hh (integrable_const _),integral_const,integral_const]
  simp only [probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left hh' hp]

/-- Half moments of both orientations suffice. The bounds refer to
the original singular values, measured before taking logarithms. -/
structure Endpoint (μ : ProbabilityMeasure ℝ) (m : ℝ) : Prop where
  forward : Integrable (fun x => exp (x/2)) (μ : Measure ℝ)
  backward : Integrable (fun x => exp (-x/2)) (μ : Measure ℝ)
  up : (∫ x, exp (x/2) ∂(μ : Measure ℝ)) ≤ 2*√(5.1*√m)
  down : (∫ x, exp (-x/2) ∂(μ : Measure ℝ)) ≤ 2*√(5.1*√m)

lemma Endpoint.estimate {μ : ProbabilityMeasure ℝ} (h : Endpoint μ m)
    (hm : 1 ≤ m) : logRMS μ ≤ allowance m := by
  have hs (x : ℝ) : exp (|x|/2) ≤ exp (x/2)+exp (-x/2) := by
    rcases abs_cases x with ⟨he,_⟩ | ⟨he,_⟩
    · rw [he]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [he]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hi : Integrable (fun x => exp (|x|/2)) (μ : Measure ℝ) :=
    (h.forward.add h.backward).mono' (by fun_prop)
      (.of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hs x)
  refine endpoint_stretch μ hm hi ((integral_mono hi (h.forward.add h.backward) hs).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add h.forward h.backward]
  refine (add_le_add h.up h.down).trans ?_
  have hp := zero_lt_one.trans_le hm
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow (√m), Real.sqrt_eq_rpow m,
    ← Real.rpow_mul hp.le,show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  have hb := Real.sqrt_le_iff.mpr (by norm_num : 0 ≤ (2.275:ℝ) ∧ (5.1:ℝ) ≤ 2.275^2)
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ m^(1/4:ℝ))]

end Kpz.Profile.UniformColour.Certificate.Angular
