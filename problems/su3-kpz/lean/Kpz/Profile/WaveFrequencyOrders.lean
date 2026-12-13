import Kpz.Profile.WaveFrequencyTransform

/-!
# The two time regimes of a higher difference

At short times the finite even moments of the current control each
difference. At long times the bound of order four thirds on the
original signal works at every order, since a cosine departure is
at most two.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

lemma differenceKernel_small (n : ℕ) (t w : ℝ) :
    differenceKernel n 1 t w ≤ |w|^(2*n)*t^(2*(n+1)) := by
  rw [differenceKernel,one_mul]
  have hh : 1-cos (w*t) ≤ (w*t)^2 := by
    linarith [one_sub_sq_div_two_le_cos (x := w*t),sq_nonneg (w*t)]
  refine (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one _)) hh n)
    (show kernT t w / 2 ≤ t^2 from by linarith [kernT_le t w,sq_nonneg t])
    (div_nonneg (kernT_nonneg _ _) (by norm_num)) (by positivity)).trans_eq ?_
  rw [pow_mul |w|,sq_abs,pow_mul t,pow_succ (t^2) n,mul_pow,mul_pow,mul_assoc]

lemma differenceSignal_nonneg (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (k t : ℝ) :
    0 ≤ differenceSignal q k n 1 t :=
  integral_nonneg (differenceKernel_nonneg _ _ _)

lemma differenceSignal_small (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k t : ℝ, 0 < t →
      differenceSignal q k n 1 t ≤ C*t^(2*((n:ℝ)+1)) := by
  obtain ⟨A,hA⟩ := current_power_bound hd (by
    have : (0:ℝ) ≤ ↑(2*n:ℕ) := by positivity
    linarith : -(2/3:ℝ) < ↑(2*n:ℕ))
  refine ⟨1+|A|,by positivity,?_⟩
  intro k t hT
  obtain ⟨hi,he⟩ := hA q hH h0 ht k
  simp only [Real.rpow_natCast] at hi he
  refine (integral_mono (differenceKernel_integrable (Ik q k) n 1 t)
    (hi.mul_const _) (differenceKernel_small n t)).trans ?_
  rw [integral_mul_const,show 2*((n:ℝ)+1) = ↑(2*(n+1):ℕ) by push_cast; ring,Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (he.trans ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one))) (by positivity)

lemma differenceSignal_large {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (n : ℕ) (k t : ℝ) (hT : 0 < t) :
    differenceSignal q k n 1 t ≤ (2^n*(2*(3*C+2)))*t^(4/3:ℝ) := by
  refine (integral_mono (differenceKernel_integrable (Ik q k) n 1 t)
    (((Optical.finite_kernel _).div_const 2).const_mul ((2:ℝ)^n))
    (differenceKernel_le n 1 t)).trans ?_
  rw [integral_const_mul,integral_div,one_mul,mul_assoc ((2:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (signal_current hu hc hH h0 ht k t hT) (by positivity)

lemma mixed_power {x A B h t a : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hh : 0 ≤ h)
    (ht : 0 < t) (hx : x ≤ A*t^a) (hx' : x ≤ B*h*t^3) :
    x ≤ Real.sqrt (A*B)*h^(1/2:ℝ)*t^((a+3)/2) := by
  by_cases hp : 0 ≤ x
  · refine le_of_sq_le_sq ?_ (by positivity)
    refine (show x^2 ≤ A*t^a * (B*h*t^3) by
      rw [sq]
      exact mul_le_mul hx hx' hp (by positivity)).trans_eq ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast ht.le,
      ← Real.rpow_mul_natCast hh]
    push_cast
    rw [show (a+3)/2*2 = a+3 by ring, show (1/2:ℝ)*2 = 1 by norm_num,
      Real.rpow_one,Real.rpow_add ht, Real.rpow_ofNat]
    ring
  exact (not_le.mp hp).le.trans (by positivity)

end Frequency
end Kpz.Profile
