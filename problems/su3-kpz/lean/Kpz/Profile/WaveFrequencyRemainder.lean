import Kpz.Profile.WaveFrequencySignal
import Kpz.Profile.WaveFrequencyWeighted
import Kpz.Profile.WaveFrequencyLog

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

def timeResidual (q : Matrix (Fin d) (Fin d) ℂ) (G : ℝ → ℝ) (k t : ℝ) :=
  signal q k t - leading G k t

def timePart (q : Matrix (Fin d) (Fin d) ℂ) (G : ℝ → ℝ) (k t : ℝ) :=
  timeResidual q G k t * weight (4/3) t

lemma measurable_residual (hg : Continuous G) (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) :
    Measurable (timeResidual q G k) := by
  have h₀ : Measurable (fun u : ℝ => u^(4/3:ℝ)*G (k*u^(2/3:ℝ))) := by fun_prop
  exact (measurable_signal q k).sub (h₀.indicator measurableSet_Ioi)

lemma residual_change (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {L : ℝ} (hL : 0 < L)
    (hl : ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^(1/2:ℝ))
    {k t : ℝ} (hk : |k| ≤ 1) (hT : 0 < t) :
    |timeResidual q G k t - timeResidual q G 0 t| ≤
      (8+2*L)*|k|^(1/2:ℝ)*t^(3:ℝ) := by
  have h₀ : |signal q k t - signal q 0 t| ≤ 8*|k|^(1/2:ℝ)*t^3 := by
    have he := signal_lipschitz hH h0 ht k 0 t
    rw [sub_zero,abs_of_pos hT] at he
    have hk' := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg k) hk
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
    rw [Real.rpow_one] at hk'
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk' (by positivity)) (by positivity))
  have h₁ : |leading G k t - leading G 0 t| ≤ 2*L*|k|^(1/2:ℝ)*t^3 := by
    unfold leading
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h,indicator_of_mem h]
      have he := Optical.holder_time hL.le (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl k 0 t
      rw [abs_of_pos hT,sub_zero,mul_assoc (2:ℝ) _ (G _),mul_assoc (2:ℝ) _ (G _),
        ←mul_sub,abs_mul,abs_two] at he
      have hs : 1+t^2 ≤ 2*t^3 := by
        have hh := (mem_Ioi.mp h).le
        linarith [one_le_pow₀ hh (n := 2),pow_le_pow_right₀ hh (by decide : 2 ≤ 3)]
      have he' := he.trans (mul_le_mul_of_nonneg_left hs
        (by positivity : 0 ≤ 2*L*|k|^(1/2:ℝ)))
      linarith only [he']
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,abs_zero]
    positivity
  unfold timeResidual
  rw [sub_sub_sub_comm,Real.rpow_ofNat]
  exact (abs_sub _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

end Frequency

open Frequency

theorem StrongLimit.residual_bound (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ k : ℝ, |k| ≤ 1 → ∀ t : ℝ, 0 < t →
      |timeResidual q G k t| ≤ C*t^(4/3-δ) ∧ |timeResidual q G k t| ≤ C*t^(2:ℝ) := by
  obtain ⟨δ,B,hδ,_,hb,he⟩ := h.optical_transform hd hH h0 ht
  refine ⟨1+B,δ,by positivity,hδ,?_⟩
  intro k hk t hT
  by_cases h₁ : t ∈ Ioi (1:ℝ)
  · have h₂ := he k 1 zero_lt_one (hk.trans (by linarith [Real.pi_gt_three])) t
    rw [Optical.scaled_kernel zero_lt_one,Real.one_rpow,one_mul,Real.one_rpow,
      Real.one_rpow,div_one,abs_of_pos hT,div_one,mul_one] at h₂
    have h₃ : |timeResidual q G k t| ≤ (1+B)*t^(4/3-δ) := by
      rw [timeResidual,signal,leading,indicator_of_mem h₁,abs_le]
      rw [abs_le] at h₂
      have hp : 0 ≤ t^(4/3-δ) := by positivity
      have hh := mul_nonneg hb.le hp
      constructor <;> linarith
    exact ⟨h₃,h₃.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (mem_Ioi.mp h₁).le (by linarith)) (by positivity))⟩
  have h₂ : |timeResidual q G k t| ≤ (1+B)*t^(2:ℝ) := by
    rw [timeResidual,leading,indicator_of_notMem h₁,sub_zero,abs_of_nonneg (signal_nonneg _ _ _),
      Real.rpow_two]
    exact (signal_le hH h0 ht _ _).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  exact ⟨h₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hT (not_lt.mp h₁) (by linarith)) (by positivity)),h₂⟩

theorem StrongLimit.timePart_integrable (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) {k : ℝ} (hk : |k| ≤ 1) :
    IntegrableOn (timePart q G k) (Ioi 0) := by
  obtain ⟨C,δ,_,hδ,hb⟩ := h.residual_bound hd hH h0 ht
  exact (weighted_between (measurable_residual h.continuous q k) zero_lt_one
    (by linarith : 4/3-δ < 4/3) (by norm_num : (4/3:ℝ) < 2)
    (A := C) (B := C) (fun t hT => by rw [mul_one]; exact (hb k hk t hT).2)
    (fun t hT => (hb k hk t hT).1)).1

theorem StrongLimit.timePart_limit (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {L : ℝ} (hL : 0 < L) (hl : ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^(1/2:ℝ)) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
      |(∫ t in Ioi 0, timePart q G k t) - ∫ t in Ioi 0, timePart q G 0 t| ≤ C*|k|^η := by
  obtain ⟨B,δ,hB,hδ,hb⟩ := h.residual_bound hd hH h0 ht
  let b := 4/3-δ
  have hb' : 0 < 4/3-b := by unfold b; linarith
  have ha : 0 < 3-b := by unfold b; linarith
  refine ⟨(8+2*L)/(3-4/3)+2*B/(4/3-b),(1/2)*((4/3-b)/(3-b)),
    by have : (0:ℝ) < 3-4/3 := by norm_num
       positivity,by positivity,?_⟩
  intro k hk hk'
  have hz : |(0:ℝ)| ≤ 1 := by simp
  rw [←integral_sub (h.timePart_integrable hd hH h0 ht hk')
    (h.timePart_integrable hd hH h0 ht hz),Real.rpow_mul hk.le]
  simp_rw [timePart,← sub_mul]
  refine (weighted_between ((measurable_residual h.continuous q k).sub
    (measurable_residual h.continuous q 0)) (by positivity : 0 < |k|^(1/2:ℝ))
      (sub_pos.mp hb') (by norm_num : (4/3:ℝ) < 3) (A := 8+2*L) (B := 2*B)
      (fun _ hT => residual_change hH h0 ht hL hl hk' hT) ?_).2
  intro t hT
  refine (abs_sub _ _).trans ((add_le_add (hb k hk' t hT).1 (hb 0 hz t hT).1).trans_eq ?_)
  unfold b
  ring

end Kpz.Profile
