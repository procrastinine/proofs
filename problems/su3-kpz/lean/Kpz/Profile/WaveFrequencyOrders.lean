import Kpz.Profile.WaveFrequencyTransform
import Kpz.Profile.WaveFrequencyWeighted

/-!
# The two time regimes of a higher difference

At short times the finite even moments of the current control each
difference. At long times the bound of order four thirds on the
original signal works at every order, since a cosine departure is
at most two. With these two bounds a time integral of the difference
converges, and it is a multiple of an absolute moment of the current
(`CriticalGrowth.difference_formula`). The measure has no atom at the
frequency zero, so that both integrals can be exchanged.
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

lemma differenceSignal_nonneg (μ : Measure ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ differenceSignal μ n 1 t :=
  integral_nonneg (differenceKernel_nonneg _ _ _)

variable {ρ σ : Measure ℝ} {M : ℕ → ℝ} {C : ℝ}

lemma CriticalGrowth.moment_nonneg (h : CriticalGrowth ρ M C) (n : ℕ) : 0 ≤ M n :=
  (integral_nonneg fun _ => by positivity).trans (h.moment n)

lemma CriticalGrowth.const_nonneg (h : CriticalGrowth ρ M C) : 0 ≤ C := by
  have h₁ := (signal_nonneg ρ 1).trans (h.growth 1 one_pos)
  rwa [Real.one_rpow,mul_one] at h₁

lemma CriticalGrowth.difference_small (h : CriticalGrowth ρ M C) (n : ℕ) {t : ℝ} :
    differenceSignal ρ n 1 t ≤ M n*t^(2*(n+1)) := by
  have := h.finite
  refine (integral_mono (differenceKernel_integrable ρ n 1 t)
    ((h.even n).mul_const _) (differenceKernel_small n t)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.moment n) (Even.pow_nonneg ⟨n+1,by ring⟩ t)

lemma CriticalGrowth.difference_large (h : CriticalGrowth ρ M C) (n : ℕ) {t : ℝ} (hT : 0 < t) :
    differenceSignal ρ n 1 t ≤ (2^n*C)*t^(4/3:ℝ) := by
  have := h.finite
  refine (integral_mono (differenceKernel_integrable ρ n 1 t)
    (((Optical.finite_kernel _).div_const 2).const_mul ((2:ℝ)^n))
    (differenceKernel_le n 1 t)).trans ?_
  rw [integral_const_mul,integral_div,one_mul,mul_assoc ((2:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (h.growth t hT) (by positivity)

/-- The absolute moment of the order `p-2` as a time integral of a higher difference. -/
theorem CriticalGrowth.difference_formula (h : CriticalGrowth ρ M C) {n : ℕ} {p : ℝ}
    (hp : 4/3 < p) (hn : p < 2*((n:ℝ)+1)) :
    IntegrableOn (fun t => differenceSignal ρ n 1 t * weight p t) (Ioi 0) ∧
    Integrable (fun w => |w|^(p-2)) ρ ∧
    (∫ t in Ioi 0, differenceSignal ρ n 1 t * weight p t) =
      (∫ w, |w|^(p-2) ∂ρ) * cosineIntegral n p := by
  have := h.finite
  let f := fun w t => differenceKernel n 1 t w * weight p t
  let σ := volume.restrict (Ioi (0:ℝ))
  have hn' (w t : ℝ) : 0 ≤ f w t :=
    mul_nonneg (differenceKernel_nonneg _ _ _ _) (weight_nonneg _ _)
  have hf : Measurable (Function.uncurry f) := by
    have hω : Measurable (fun z : ℝ × ℝ => weight p z.2) := by unfold weight; fun_prop
    exact ((differenceKernel_measurable n 1).comp measurable_swap).mul hω
  have h₀ (t : ℝ) : (∫ w, f w t ∂ρ) = differenceSignal ρ n 1 t * weight p t := by
    rw [differenceSignal,←integral_mul_const]
  have hint : IntegrableOn (fun t => differenceSignal ρ n 1 t * weight p t) (Ioi 0) := by
    refine (weighted_between (differenceSignal_measurable ρ n 1) one_pos hp hn (A := M n)
      (B := 2^n*C) (fun t hT => ?_) fun t hT => ?_).1
    · rw [abs_of_nonneg (differenceSignal_nonneg _ _ _),mul_one]
      refine h.difference_small n |>.trans_eq ?_
      rw [show 2*((n:ℝ)+1) = ((2*(n+1):ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    · rw [abs_of_nonneg (differenceSignal_nonneg _ _ _)]
      exact h.difference_large n hT
  have hi : Integrable (Function.uncurry f) (ρ.prod σ) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => ?_,?_⟩
    · have h₁ := (differenceKernel_integrable ρ n 1 t).mul_const (weight p t)
      exact h₁
    · refine hint.congr (ae_of_all _ fun t => ?_)
      simp only [Function.uncurry,Real.norm_of_nonneg (hn' _ _)]
      exact (h₀ t).symm
  have he := fun {x : ℝ} (hx : x ≠ 0) => differenceKernel_formula (by linarith : 0 < p) hn hx
  have hc := cosineIntegral_pos (by linarith : 0 < p) hn
  have hw := h.zero
  refine ⟨hint,?_,?_⟩
  · have h₁ := (hi.integral_prod_left).congr (hw.mono fun _ hx => (he hx).2)
    refine (h₁.div_const (cosineIntegral n p)).congr (ae_of_all _ fun w => ?_)
    exact mul_div_cancel_right₀ _ hc.ne'
  · change (∫ t, differenceSignal ρ n 1 t * weight p t ∂σ) = _
    simp_rw [←h₀]
    rw [←integral_integral_swap hi,←integral_mul_const]
    exact integral_congr_ae (hw.mono fun _ hx => (he hx).2)

/-- Interpolation between a bound that is small at short times, a bound of the order `4/3` at long
times, and a bound that is proportional to `h`. -/
lemma mixed_power {x A B D h t : ℝ} {m n : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (ht : 0 < t) (hx : 0 ≤ x) (h₁ : x ≤ A*t^(2*(n+1))) (h₂ : x ≤ D*t^(4/3:ℝ))
    (h₃ : x ≤ B*(h*(1+t)^m)) (hn : 4/3+(m:ℝ) ≤ 2*((n:ℝ)+1)) :
    x ≤ √((A+D)*(B*2^m))*h^(1/2:ℝ)*t^((n:ℝ)+1) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hr : (√((A+D)*(B*2^m))*h^(1/2:ℝ)*t^((n:ℝ)+1))^2 = (A+D)*(B*2^m)*h*t^(2*((n:ℝ)+1)) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast ht.le,
      ← Real.rpow_mul_natCast hh]
    norm_num
    left; congr 1; ring
  rw [hr,sq]
  rcases le_total t 1 with h₄ | h₄
  · have h₅ : (1+t)^m ≤ 2^m := pow_le_pow_left₀ (by positivity) (by linarith) m
    have h₆ : t^(2*((n:ℝ)+1)) = t^(2*(n+1)) := by
      rw [show 2*((n:ℝ)+1) = ((2*(n+1):ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    rw [h₆]
    calc x*x ≤ (A*t^(2*(n+1)))*(B*(h*2^m)) :=
          mul_le_mul h₁ (h₃.trans (by gcongr)) hx (by positivity)
      _ = A*(B*2^m)*h*t^(2*(n+1)) := by ring
      _ ≤ _ := by gcongr; linarith
  · have h₅ : (1+t)^m ≤ 2^m*t^(m:ℝ) := by
      rw [Real.rpow_natCast,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    calc x*x ≤ (D*t^(4/3:ℝ))*(B*(h*(2^m*t^(m:ℝ)))) :=
          mul_le_mul h₂ (h₃.trans (by gcongr)) hx (by positivity)
      _ = D*(B*2^m)*h*t^(4/3+(m:ℝ)) := by rw [Real.rpow_add ht]; ring
      _ ≤ D*(B*2^m)*h*t^(2*((n:ℝ)+1)) := by
          gcongr
      _ ≤ _ := by gcongr; linarith

end Frequency
end Kpz.Profile
