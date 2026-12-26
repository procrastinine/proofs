import Kpz.Profile.WaveFrequencySignal
import Kpz.Profile.WaveFrequencyWeighted
import Kpz.Profile.WaveFrequencyLog
import Kpz.Profile.CurrentProfile

/-!
# The integrable time remainder at the critical order

Remove the leading scaling term at times above one. Its removal
makes the critical moment integral converge at infinity, while
the original quadratic bound near the origin is unaffected. The
momentum modulus and interpolation between these two regimes
give a power error for evaluation at zero momentum.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

variable {I : ℝ → Measure ℝ}

/-- The signal of the current spectrum `I k` without its leading term. -/
def timeResidual (I : ℝ → Measure ℝ) (G : ℝ → ℝ) (k t : ℝ) :=
  signal (I k) t - leading G k t

def timePart (I : ℝ → Measure ℝ) (G : ℝ → ℝ) (k t : ℝ) :=
  timeResidual I G k t * weight (4/3) t

lemma measurable_residual (hg : Continuous G) (I : ℝ → Measure ℝ) (k : ℝ) [SFinite (I k)] :
    Measurable (timeResidual I G k) := by
  have h₀ : Measurable (fun u : ℝ => u^(4/3:ℝ)*G (k*u^(2/3:ℝ))) := by fun_prop
  exact (measurable_signal (I k)).sub (h₀.indicator measurableSet_Ioi)

/-- What is used about a family of current spectra at the critical order: the profile with a rate, a
bound on the masses, and a bound on the change with the momentum near zero that is linear in the
momentum and polynomial in the time. -/
structure CriticalFamily (I : ℝ → Measure ℝ) (G : ℝ → ℝ) (δ B M L : ℝ) (m : ℕ) : Prop where
  finite : ∀ k, IsFiniteMeasure (I k)
  profile : Optical.CurrentProfile I G δ B
  mass : ∀ k, (I k).real univ ≤ M
  change_nonneg : 0 ≤ L
  change : ∀ k t : ℝ, |k| ≤ 1 → |signal (I k) t - signal (I 0) t| ≤ L*|k| *(1+|t|)^m

variable {δ B M L H : ℝ} {m : ℕ}

lemma CriticalFamily.residual_bound (h : CriticalFamily I G δ B M L m) {k : ℝ} (hk : |k| ≤ 1)
    {t : ℝ} (hT : 0 < t) : |timeResidual I G k t| ≤ (M+B)*t^(4/3-δ) ∧
      |timeResidual I G k t| ≤ (M+B)*t^(2:ℝ) := by
  have := h.finite k
  have hB := h.profile.const_pos
  have hδ := h.profile.delta_pos
  have hM : 0 ≤ M := measureReal_nonneg.trans (h.mass k)
  by_cases h₁ : t ∈ Ioi (1:ℝ)
  · have h₂ := h.profile.transform k 1 zero_lt_one (hk.trans (by linarith [Real.pi_gt_three])) t
    rw [Optical.scaled_kernel zero_lt_one,Real.one_rpow,one_mul,Real.one_rpow,
      Real.one_rpow,div_one,abs_of_pos hT,div_one,mul_one] at h₂
    have h₃ : |timeResidual I G k t| ≤ (M+B)*t^(4/3-δ) := by
      rw [timeResidual,signal,leading,indicator_of_mem h₁,abs_le]
      rw [abs_le] at h₂
      have hp : 0 ≤ t^(4/3-δ) := by positivity
      have hh := mul_nonneg hB.le hp
      have hh' := mul_nonneg hM hp
      constructor <;> linarith
    exact ⟨h₃,h₃.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (mem_Ioi.mp h₁).le (by linarith)) (by positivity))⟩
  have h₂ : |timeResidual I G k t| ≤ (M+B)*t^(2:ℝ) := by
    rw [timeResidual,leading,indicator_of_notMem h₁,sub_zero,abs_of_nonneg (signal_nonneg _ _),
      Real.rpow_two]
    exact (signal_mass _ _).trans (mul_le_mul_of_nonneg_right (by linarith [h.mass k]) (sq_nonneg _))
  exact ⟨h₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hT (not_lt.mp h₁) (by linarith)) (by positivity)),h₂⟩

/-- The change of the residual with the momentum. -/
lemma CriticalFamily.residual_change (h : CriticalFamily I G δ B M L m) (hH : 0 ≤ H)
    (hl : ∀ p y : ℝ, |G p-G y| ≤ H*|p-y|^(1/2:ℝ)) {k t : ℝ} (hk : |k| ≤ 1) (hT : 0 < t) :
    |timeResidual I G k t - timeResidual I G 0 t| ≤
      (L*2^m+H)*|k|^(1/2:ℝ)*(max 1 t)^((m:ℝ)+2) := by
  have hL := h.change_nonneg
  have hm₁ : (1:ℝ) ≤ max 1 t := le_max_left _ _
  have hm₂ : t ≤ max 1 t := le_max_right _ _
  have hm₀ : (0:ℝ) < max 1 t := by linarith
  have h₀ : |signal (I k) t - signal (I 0) t| ≤ L*2^m*|k|^(1/2:ℝ)*(max 1 t)^((m:ℝ)+2) := by
    have he := h.change k t hk
    rw [abs_of_pos hT] at he
    have hk' := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg k) hk
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
    rw [Real.rpow_one] at hk'
    have h₁ : (1+t)^m ≤ 2^m*(max 1 t)^((m:ℝ)+2) := by
      calc _ ≤ (2*max 1 t)^m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = 2^m*(max 1 t)^(m:ℝ) := by rw [mul_pow,Real.rpow_natCast]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith)) (by positivity)
    calc _ ≤ L*|k| *(1+t)^m := he
      _ ≤ L*|k|^(1/2:ℝ)*(2^m*(max 1 t)^((m:ℝ)+2)) := by gcongr
      _ = _ := by ring
  have h₁ : |leading G k t - leading G 0 t| ≤ H*|k|^(1/2:ℝ)*(max 1 t)^((m:ℝ)+2) := by
    unfold leading
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h,indicator_of_mem h,max_eq_right (mem_Ioi.mp h).le,← mul_sub,abs_mul,
        abs_of_pos (by positivity)]
      have he := hl (k*t^(2/3:ℝ)) (0*t^(2/3:ℝ))
      rw [zero_mul,sub_zero,abs_mul,abs_of_pos (by positivity : 0 < t^(2/3:ℝ)),
        Real.mul_rpow (abs_nonneg _) (by positivity),← Real.rpow_mul hT.le] at he
      rw [zero_mul]
      calc _ ≤ t^(4/3:ℝ)*(H*(|k|^(1/2:ℝ)*t^(2/3*(1/2):ℝ))) := by gcongr
        _ = H*|k|^(1/2:ℝ)*(t^(4/3:ℝ)*t^(2/3*(1/2):ℝ)) := by ring
        _ = H*|k|^(1/2:ℝ)*t^(5/3:ℝ) := by rw [← Real.rpow_add hT]; norm_num
        _ ≤ _ := by
          have : (0:ℝ) ≤ m := by positivity
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (mem_Ioi.mp h).le (by linarith)) (by positivity)
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,abs_zero]
    positivity
  unfold timeResidual
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

lemma interpolate_power {x P Q θ : ℝ} (hx : 0 ≤ x) (hP : x ≤ P) (hQ : x ≤ Q) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1) : x ≤ P^(1-θ)*Q^θ := by
  calc x = x^(1-θ)*x^θ := by
        rcases hx.eq_or_lt with h | h
        · rw [← h]
          rcases hθ.eq_or_lt with h₁ | h₁
          · rw [← h₁]; simp
          · rw [Real.zero_rpow h₁.ne',mul_zero]
        · rw [← Real.rpow_add h]; simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx hP (by linarith)) (Real.rpow_le_rpow hx hQ hθ)
        (by positivity) (Real.rpow_nonneg (hx.trans hP) _)

/-- The change of the residual as a small power of the momentum times the power `3/2` of the time. This
exponent is above the critical order both at short and at long times. -/
lemma CriticalFamily.residual_power (h : CriticalFamily I G δ B M L m) (hH : 0 ≤ H)
    (hl : ∀ p y : ℝ, |G p-G y| ≤ H*|p-y|^(1/2:ℝ)) :
    ∃ A θ : ℝ, 0 < A ∧ 0 < θ ∧ ∀ k t : ℝ, 0 < |k| → |k| ≤ 1 → 0 < t →
      |timeResidual I G k t - timeResidual I G 0 t| ≤ A*|k|^θ*t^(3/2:ℝ) := by
  have hL := h.change_nonneg
  have hB := h.profile.const_pos
  have hδ := h.profile.delta_pos
  have hM : 0 ≤ M := measureReal_nonneg.trans (h.mass 0)
  have hm : (0:ℝ) ≤ m := by positivity
  obtain ⟨θ,hθ⟩ : ∃ θ : ℝ, θ = 1/(6*((m:ℝ)+2)) := ⟨_,rfl⟩
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hθ₁ : ((m:ℝ)+2)*θ = 1/6 := by rw [hθ]; field_simp
  have hθ₂ : θ ≤ 1/12 := by nlinarith
  obtain ⟨P,hP⟩ : ∃ P, P = 2*(M+B) := ⟨_,rfl⟩
  have hP₀ : 0 < P := by rw [hP]; positivity
  obtain ⟨E,hE⟩ : ∃ E, E = L*2^m+H+1 := ⟨_,rfl⟩
  have hE₀ : 0 < E := by rw [hE]; positivity
  refine ⟨P^(1-θ)*E^θ,1/2*θ,by positivity,by positivity,fun k t hk hk' hT => ?_⟩
  obtain ⟨h₁,h₂⟩ := h.residual_bound hk' hT
  obtain ⟨h₃,h₄⟩ := h.residual_bound (show |(0:ℝ)| ≤ 1 by simp) hT
  have h₅ := h.residual_change hH hl hk' hT
  have h₆ : |timeResidual I G k t - timeResidual I G 0 t| ≤
      E*|k|^(1/2:ℝ)*(max 1 t)^((m:ℝ)+2) := h₅.trans (by gcongr; linarith)
  have hke : (|k|^(1/2:ℝ))^θ = |k|^(1/2*θ) := (Real.rpow_mul hk.le _ _).symm
  rcases le_total t 1 with ht | ht
  · have h₇ : |timeResidual I G k t - timeResidual I G 0 t| ≤ P*t^(2:ℝ) :=
      (abs_sub _ _).trans ((add_le_add h₂ h₄).trans_eq (by rw [hP]; ring))
    rw [max_eq_left ht,Real.one_rpow,mul_one] at h₆
    refine (interpolate_power (abs_nonneg _) h₇ h₆ hθ₀.le (by linarith)).trans ?_
    rw [Real.mul_rpow hP₀.le (by positivity),Real.mul_rpow hE₀.le (by positivity),hke,
      ← Real.rpow_mul hT.le]
    calc _ = P^(1-θ)*E^θ*|k|^(1/2*θ)*t^(2*(1-θ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hT ht (by linarith)) (by positivity)
  · have h₇ : |timeResidual I G k t - timeResidual I G 0 t| ≤ P*t^(4/3:ℝ) := by
      refine (abs_sub _ _).trans ((add_le_add h₁ h₃).trans ?_)
      rw [hP]
      calc _ = 2*(M+B)*t^(4/3-δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)
    rw [max_eq_right ht] at h₆
    refine (interpolate_power (abs_nonneg _) h₇ h₆ hθ₀.le (by linarith)).trans ?_
    rw [Real.mul_rpow hP₀.le (by positivity),Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hE₀.le (by positivity),hke,← Real.rpow_mul hT.le,← Real.rpow_mul hT.le,hθ₁]
    calc _ = P^(1-θ)*E^θ*|k|^(1/2*θ)*(t^(4/3*(1-θ))*t^(1/6:ℝ)) := by ring
      _ = P^(1-θ)*E^θ*|k|^(1/2*θ)*t^(4/3*(1-θ)+1/6) := by rw [← Real.rpow_add hT]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)

theorem CriticalFamily.timePart_integrable (h : CriticalFamily I G δ B M L m) (hg : Continuous G)
    {k : ℝ} (hk : |k| ≤ 1) : IntegrableOn (timePart I G k) (Ioi 0) := by
  have := h.finite k
  have hδ := h.profile.delta_pos
  exact (weighted_between (measurable_residual hg I k) zero_lt_one
    (by linarith : 4/3-δ < 4/3) (by norm_num : (4/3:ℝ) < 2)
    (A := M+B) (B := M+B) (fun t hT => by rw [mul_one]; exact (h.residual_bound hk hT).2)
    (fun t hT => (h.residual_bound hk hT).1)).1

theorem CriticalFamily.timePart_limit (h : CriticalFamily I G δ B M L m) (hg : Continuous G)
    (hH : 0 ≤ H) (hl : ∀ p y : ℝ, |G p-G y| ≤ H*|p-y|^(1/2:ℝ)) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
      |(∫ t in Ioi 0, timePart I G k t) - ∫ t in Ioi 0, timePart I G 0 t| ≤ C*|k|^η := by
  obtain ⟨A,θ,hA,hθ,hr⟩ := h.residual_power hH hl
  have hB := h.profile.const_pos
  have hδ := h.profile.delta_pos
  have hM : 0 ≤ M := measureReal_nonneg.trans (h.mass 0)
  obtain ⟨b,hb⟩ : ∃ b, b = 4/3-δ := ⟨_,rfl⟩
  have hb' : 0 < 4/3-b := by rw [hb]; linarith
  have ha : 0 < 3/2-b := by rw [hb]; linarith
  refine ⟨A/(3/2-4/3)+2*(M+B)/(4/3-b),θ*((4/3-b)/(3/2-b)),
    by have : (0:ℝ) < 3/2-4/3 := by norm_num
       positivity,by positivity,?_⟩
  intro k hk hk'
  have hz : |(0:ℝ)| ≤ 1 := by simp
  have := h.finite k
  have := h.finite 0
  rw [←integral_sub (h.timePart_integrable hg hk') (h.timePart_integrable hg hz),
    Real.rpow_mul hk.le]
  simp_rw [timePart,← sub_mul]
  refine (weighted_between ((measurable_residual hg I k).sub (measurable_residual hg I 0))
    (by positivity : 0 < |k|^θ) (sub_pos.mp hb') (by norm_num : (4/3:ℝ) < 3/2) (A := A)
    (B := 2*(M+B)) (fun t hT => hr k t hk hk' hT) ?_).2
  intro t hT
  refine (abs_sub _ _).trans ((add_le_add (h.residual_bound hk' hT).1
    (h.residual_bound hz hT).1).trans_eq ?_)
  rw [hb]
  ring

end Frequency
end Kpz.Profile
