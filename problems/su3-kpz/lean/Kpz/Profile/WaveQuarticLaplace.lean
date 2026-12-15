module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Two Laplace integrals for the next spectral coefficient

After the quadratic subtraction the cosine kernel is nonnegative.
An exponential weight gives a rational transform, whose integral
can be evaluated by the gamma reflection formula.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set

namespace Kpz.Profile.Quartic

/-- A positive repeated integral can be reversed once its inner
integrals and its total have been evaluated as positive numbers. -/
lemma laplace_swap {f : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {M : ℝ}
    (hm : Measurable (Function.uncurry f))
    (hn : ∀ x y, 0 < x → 0 < y → 0 ≤ f x y)
    (hu : ∀ x : ℝ, 0 < x → 0 < u x)
    (hf : ∀ x : ℝ, 0 < x → (∫ y in Ioi 0, f x y) = u x)
    (hg : ∀ y : ℝ, 0 < y → (∫ x in Ioi 0, f x y) = v y)
    (hM : 0 < M) (ht : (∫ x in Ioi 0, u x) = M) :
    (∫ y in Ioi 0, v y) = M := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hi : Integrable u μ := by
    by_contra h
    exact hM.ne' (ht.symm.trans (integral_undef h))
  have he : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hp : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [he] with x hx
      by_contra h
      exact (hu x hx).ne' ((hf x hx).symm.trans (integral_undef h))
    · apply hi.congr
      filter_upwards [he] with x hx
      rw [← hf x hx]
      apply integral_congr_ae
      filter_upwards [he] with y hy
      exact (Real.norm_of_nonneg (hn x y hx hy)).symm
  calc
    _ = ∫ y, ∫ x, f x y ∂μ ∂μ := integral_congr_ae (he.mono fun y hy => (hg y hy).symm)
    _ = ∫ x, ∫ y, f x y ∂μ ∂μ := (integral_integral_swap hp).symm
    _ = ∫ x in Ioi 0, u x := integral_congr_ae (he.mono fun x hx => hf x hx)
    _ = M := ht

/-- The auxiliary rational integral at the fractional power `−1/3`. -/
lemma rational_integral : (∫ y : ℝ in Ioi 0, y^(-1/3:ℝ) / (1+y^2)) = π / √3 := by
  let f (x y : ℝ) := exp (-x) * (y^(-1/3:ℝ) * exp (-x*y^2))
  let u (x : ℝ) := exp (-x) * (x^(-1/3:ℝ) * (1/2) * Gamma (1/3))
  have hγ := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/3)
  refine laplace_swap (f := f) (u := u) (by dsimp [Function.uncurry,f]; fun_prop)
    (fun x y hx hy => by unfold f; positivity) (fun x hx => by unfold u; positivity)
    ?_ ?_ (by positivity) ?_
  · intro x hx
    unfold f u
    rw [integral_const_mul]
    have h := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
      (by norm_num : (-1:ℝ) < -1/3) hx
    rw [show -((-1/3:ℝ)+1)/2 = -1/3 by norm_num,
      show ((-1/3:ℝ)+1)/2 = 1/3 by norm_num] at h
    simp only [Real.rpow_two] at h
    rw [h]
  · intro y hy
    have he (x : ℝ) : f x y = y^(-1/3:ℝ) * exp ((-(1+y^2))*x) := by
      unfold f
      rw [show -(1+y^2)*x = -x + -x*y^2 by ring,Real.exp_add]
      ring
    simp only [he]
    rw [integral_const_mul,integral_exp_mul_Ioi (by linarith [sq_nonneg y]),mul_zero,
      Real.exp_zero,neg_div_neg_eq,← mul_div_assoc,mul_one]
  · have he (x : ℝ) : u x = (exp (-x) * x^((2/3:ℝ)-1)) * ((1/2) * Gamma (1/3)) := by
      unfold u
      rw [show (2/3:ℝ)-1 = -1/3 by norm_num]
      ring
    have h := Gamma_mul_Gamma_one_sub (1/3)
    rw [show (1:ℝ)-1/3=2/3 by norm_num,show π*(1/3) = π/3 by ring,sin_pi_div_three] at h
    simp only [he]
    rw [integral_mul_const,← Gamma_eq_integral (by norm_num : (0:ℝ)<2/3)]
    rw [show Gamma (2/3) * (1/2 * Gamma (1/3)) =
      Gamma (1/3) * Gamma (2/3) / 2 by ring, h]
    ring

private lemma damped_cosine {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ in Ioi 0, exp (-y*x) * cos x) = y/(1+y^2) := by
  let z : ℂ := -(y:ℂ) + Complex.I
  have hz : z.re < 0 := by simpa [z] using hy
  have h := Complex.reCLM.integral_comp_comm (integrableOn_exp_mul_complex_Ioi hz 0)
  rw [integral_exp_mul_complex_Ioi hz] at h
  have he (x : ℝ) : Complex.reCLM (Complex.exp (z*x)) = exp (-y*x) * cos x := by
    simp [z,Complex.exp_re]
  simp only [he,Complex.reCLM_apply] at h
  rw [h,Complex.div_re,Complex.normSq_apply]
  simp [z,sq,mul_comm,add_comm]

lemma damped_remainder {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ in Ioi 0, exp (-y*x) * (cos x - 1 + x^2/2)) =
      1/(y^3 * (1+y^2)) := by
  have hc := damped_cosine hy
  have hi : IntegrableOn (fun x : ℝ => exp (-y*x) * cos x) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hc
    exact (show 0 < y/(1+y^2) by positivity).ne hc
  have ht : (∫ x : ℝ in Ioi 0, x^2 * exp (-y*x)) = 2/y^3 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 1)
      (by norm_num : (-1:ℝ) < 2) hy
    rw [show -((2:ℝ)+1)/1 = -(3:ℝ) by norm_num,
      show ((2:ℝ)+1)/1 = (2:ℕ)+1 by norm_num,Real.rpow_neg hy.le,Real.rpow_ofNat,
      Real.Gamma_nat_eq_factorial] at h
    simp only [Real.rpow_two,Real.rpow_one] at h
    rw [h]
    norm_num [Nat.factorial]
    ring
  have hp : IntegrableOn (fun x : ℝ => x^2 * exp (-y*x)) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at ht
    exact (show 0 < 2/y^3 by positivity).ne ht
  have he (x : ℝ) : exp (-y*x) * (cos x - 1 + x^2/2) =
      exp (-y*x) * cos x - exp (-y*x) + (x^2 * exp (-y*x))/2 := by ring
  simp only [he]
  have hj := integrableOn_exp_mul_Ioi (neg_neg_of_pos hy) 0
  have hk : IntegrableOn (fun x : ℝ => exp (-y*x) * cos x - exp (-y*x)) (Ioi 0) := hi.sub hj
  rw [integral_add hk (hp.div_const _),integral_sub hi hj,hc,integral_div,ht,
    integral_exp_mul_Ioi (neg_neg_of_pos hy),mul_zero,exp_zero]
  field_simp
  ring

end Kpz.Profile.Quartic
