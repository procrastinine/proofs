import Kpz.ThermalPressure.ProfileFactors
import Kpz.ThermalTransport.GaussCorrelation
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# The Gaussian as a test function

The Gaussian is a Schwartz function, because its derivatives are products of
Hermite polynomials with the Gaussian. The response of a dilated Gaussian to
the limiting profile is a Gaussian average over the momentum.
-/

noncomputable section

open Real Filter MeasureTheory SchwartzMap Set Kpz.Profile Kpz.ThermalTransport
open scoped Topology Matrix

namespace Kpz.ThermalPressure.Pulse

/-- A polynomial times a Gaussian is bounded. -/
lemma polynomial_gauss (p : Polynomial ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, |p.eval x| * exp (-(x^2/2)) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,hC⟩ := hp
    obtain ⟨D,hD⟩ := hq
    refine ⟨C+D,fun x => ?_⟩
    rw [Polynomial.eval_add]
    calc _ ≤ (|p.eval x| + |q.eval x|)*exp (-(x^2/2)) :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (exp_pos _).le
      _ = |p.eval x| * exp (-(x^2/2)) + |q.eval x| * exp (-(x^2/2)) := add_mul _ _ _
      _ ≤ _ := add_le_add (hC x) (hD x)
  | monomial n a =>
    refine ⟨|a| * (n.factorial*exp (1/2)),fun x => ?_⟩
    have h₁ := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
    rw [div_le_iff₀ (by positivity)] at h₁
    rw [Polynomial.eval_monomial,abs_mul,abs_pow,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc _ ≤ exp |x| * n.factorial*exp (-(x^2/2)) :=
          mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
      _ = n.factorial*exp (|x| - x^2/2) := by
          rw [sub_eq_add_neg,exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          nlinarith [sq_abs x,sq_nonneg (|x|-1)]

/-- The Gaussian `exp (-x²/2)` as a Schwartz function. -/
def realGauss : 𝓢(ℝ,ℝ) where
  toFun x := exp (-(x^2/2))
  smooth' := by fun_prop
  decay' k n := by
    obtain ⟨C,hC⟩ := polynomial_gauss
      (Polynomial.X^k*(Polynomial.hermite n).map (algebraMap ℤ ℝ))
    refine ⟨C,fun x => (le_of_eq ?_).trans (hC x)⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_map_algebraMap]
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_eq_abs,abs_mul,
      abs_pow,abs_exp,mul_assoc]

/-- The Gaussian `exp (-x²/4)` as a complex Schwartz function. -/
def gauss : 𝓢(ℝ,ℂ) :=
  dilate (√2)⁻¹ (by positivity) (realGauss.postcompCLM Complex.ofRealCLM)

lemma gauss_apply (x : ℝ) : gauss x = ((exp (-(x/2)^2):ℝ):ℂ) := by
  change ((exp (-((x*(√2)⁻¹)^2/2)):ℝ):ℂ) = _
  congr 3
  rw [mul_pow,inv_pow,Real.sq_sqrt zero_le_two]
  ring

lemma angularTransform_gauss {r : ℝ} (hr : 0 < r) (p : ℝ) :
    angularTransform (dilate r hr.ne' gauss) p = ((2*√π/r*exp (-(p/r)^2):ℝ):ℂ) := by
  have h := gauss_fourier (-p) (μ := r/2) (by positivity)
  unfold angularTransform
  have h₁ : 2*√π/r*exp (-(p/r)^2) = √π/(r/2)*exp (-(-p/(2*(r/2)))^2) := by
    rw [show -p/(2*(r/2)) = -(p/r) by field_simp,neg_sq]
    congr 1
    field_simp
  rw [h₁,← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [dilate_apply,gauss_apply,Complex.ofReal_exp]
  congr 2
  · push_cast; ring
  · push_cast; ring

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}

/-- The response of a dilated Gaussian to the limiting profile. -/
theorem testLimit_gauss (hΓ : StrongLimit q Γ) (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0)
    (ht : Matrix.trace q = 0) {r : ℝ} (hr : 0 < r) :
    testLimit Γ (dilate r hr.ne' gauss) =
      ((1 - gaussMean (fun p => 1 - response Γ (r*p)) 1:ℝ):ℂ) := by
  have hb := hΓ.response_bounds hd hq h₀ ht
  have hm : Measurable (response Γ) := hΓ.response_continuous.measurable
  have hc : 0 < r⁻¹ := inv_pos.mpr hr
  have h₁ : gaussMean (fun p => 1 - response Γ (r*p)) 1 =
      gaussMean (fun p => 1 - response Γ p) r⁻¹ := by
    have := gaussMean_scale (fun p => 1 - response Γ p) hc 1
    rw [mul_one] at this
    rw [← this]
    congr 1
    funext p
    rw [div_inv_eq_mul,mul_comm]
  have h₂ : 1 - gaussMean (fun p => 1 - response Γ p) r⁻¹ = gaussMean (response Γ) r⁻¹ := by
    have h₃ := gaussMean_const 1 hc
    have hi := gauss_mul hm hb hc
    rw [sub_eq_iff_eq_add]
    refine h₃.symm.trans ?_
    unfold gaussMean
    rw [← mul_add]
    congr 1
    have hi' := gauss_mul (m := fun p => 1 - response Γ p) (measurable_const.sub hm) (A := 2)
      (fun p => (abs_sub _ _).trans (by rw [abs_one]; linarith [hb p])) hc
    rw [← integral_add hi hi']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    ring
  rw [h₁,h₂]
  unfold testLimit gaussMean
  have h₄ : (∫ p : ℝ, angularTransform (dilate r hr.ne' gauss) p*(response Γ p:ℂ)) =
      ((2*√π/r*∫ p : ℝ, response Γ p*exp (-(r⁻¹*p)^2):ℝ):ℂ) := by
    rw [← integral_const_mul,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [angularTransform_gauss hr,← Complex.ofReal_mul,inv_mul_eq_div]
    congr 1
    ring
  have h₅ : (∫ p : ℝ, response Γ p*exp (-(r⁻¹*p)^2)) =
      2*∫ p in Ioi 0, response Γ p*exp (-(r⁻¹*p)^2) := by
    rw [← integral_comp_abs (f := fun p => response Γ p*exp (-(r⁻¹*p)^2))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rcases abs_choice p with h₆ | h₆ <;> rw [h₆]
    have : response Γ (-p) = response Γ p := by
      unfold response
      rw [neg_sq,hΓ.even hd hq h₀ ht p]
    rw [this,mul_neg,neg_sq]
  rw [h₄,h₅,← Complex.ofReal_div]
  congr 1
  have h₆ : √π*√π = π := Real.mul_self_sqrt pi_pos.le
  have h₇ : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  generalize (∫ p in Ioi 0, response Γ p*exp (-(r⁻¹*p)^2)) = I
  generalize √π = w at h₆ h₇ ⊢
  rw [← h₆]
  field_simp

end Kpz.ThermalPressure.Pulse
