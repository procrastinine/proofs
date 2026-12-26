import Kpz.Profile.WaveFrequencyOrders
import Kpz.Profile.WaveFrequencyWeighted

/-!
# A power rate for all supercritical frequency moments

The sharp current estimate implies a Hölder bound in momentum for
every current moment of order greater than −2/3. This includes
arbitrarily high powers and the integrable singularities at zero.
The Ward identity then gives the rate for the charge moments above
order four thirds.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

/-- **Comparison of the current moments of two measures.** If the signals differ by at most
`h(1+|t|)^m`, then every absolute moment of an order above `-2/3` differs by at most a power of `h`.
The constants depend on the bounds in `CriticalGrowth` and not on the measures. -/
theorem power_comparison (M : ℕ → ℝ) (C : ℝ) (m : ℕ) {p : ℝ} (hp : 4/3 < p) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ {μ ν : Measure ℝ}, CriticalGrowth μ M C → CriticalGrowth ν M C →
      ∀ {h : ℝ}, 0 < h → (∀ t : ℝ, |signal μ t - signal ν t| ≤ h*(1+|t|)^m) →
        |(∫ w, |w|^(p-2) ∂μ) - ∫ w, |w|^(p-2) ∂ν| ≤ B*h^η := by
  obtain ⟨n,hn⟩ := exists_nat_gt (p+m)
  have hm : (0:ℝ) ≤ m := by positivity
  obtain ⟨L,hL,hl⟩ := differenceSignal_close m n 1
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a = (n:ℝ)+1 := ⟨_,rfl⟩
  have ha₁ : p < a := by linarith
  have hn₁ : p < 2*((n:ℝ)+1) := by linarith
  have hD := cosineIntegral_pos (by linarith : 0 < p) hn₁
  have h₀ := sub_pos.mpr ha₁
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr (hp.trans ha₁)
  obtain ⟨A,hA⟩ : ∃ A, A = √((|M n|+2^n*|C|)*(L*2^m))+1 := ⟨_,rfl⟩
  have hA₀ : 0 < A := by rw [hA]; positivity
  refine ⟨(A/(a-p)+(2^n*|C|+1)/(p-4/3))/cosineIntegral n p,(1/2)*((p-4/3)/(a-4/3)),
    by positivity,by positivity,fun {μ ν} hμ hν {h} hh hs => ?_⟩
  have := hμ.finite
  have := hν.finite
  obtain ⟨hi,_,he⟩ := hμ.difference_formula hp hn₁
  obtain ⟨hi',_,he'⟩ := hν.difference_formula hp hn₁
  have hdiff {x y B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ B) (hy' : y ≤ B) : |x-y| ≤ B := by
    rw [abs_le]; constructor <;> linarith
  have hlarge (t : ℝ) (hT : 0 < t) :
      |differenceSignal μ n 1 t - differenceSignal ν n 1 t| ≤ 2^n*|C| *t^(4/3:ℝ) := by
    have h₃ : 2^n*C*t^(4/3:ℝ) ≤ 2^n*|C| *t^(4/3:ℝ) := by gcongr; exact le_abs_self C
    exact hdiff (differenceSignal_nonneg _ _ _) (differenceSignal_nonneg _ _ _)
      ((hμ.difference_large n hT).trans h₃) ((hν.difference_large n hT).trans h₃)
  have hsmall (t : ℝ) (hT : 0 < t) :
      |differenceSignal μ n 1 t - differenceSignal ν n 1 t| ≤ A*h^(1/2:ℝ)*t^a := by
    have h₃ : M n*t^(2*(n+1)) ≤ |M n| *t^(2*(n+1)) := by gcongr; exact le_abs_self _
    have h₄ := hdiff (differenceSignal_nonneg _ _ _) (differenceSignal_nonneg _ _ _)
      ((hμ.difference_small n (t := t)).trans h₃) ((hν.difference_small n (t := t)).trans h₃)
    have h₅ := hl μ ν hh.le hs t
    rw [abs_of_pos hT] at h₅
    refine (mixed_power (abs_nonneg _) hL (by positivity) hh.le hT (abs_nonneg _) h₄ (hlarge t hT)
      h₅ (by linarith)).trans ?_
    rw [ha,hA]
    gcongr
    linarith
  rw [div_mul_eq_mul_div₀,le_div_iff₀ hD,← abs_of_pos hD,←abs_mul,
    sub_mul,←he,←he',← integral_sub hi hi',Real.rpow_mul hh.le]
  simp_rw [← sub_mul]
  refine (weighted_between ((differenceSignal_measurable μ n 1).sub
    (differenceSignal_measurable ν n 1)) (by positivity : 0 < h^(1/2:ℝ))
    hp ha₁ (A := A) (B := 2^n*|C|+1) hsmall (fun t hT => (hlarge t hT).trans ?_)).2
  gcongr
  linarith

theorem positive_order_rate {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {p : ℝ} (hp : 4/3 < p) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ k j : ℝ,
      |(∫ w, |w|^(p-2) ∂Ik q k) - ∫ w, |w|^(p-2) ∂Ik q j| ≤ B*|k-j|^η := by
  obtain ⟨M,hM⟩ := current_growth hu hc hd hH h0 ht
  obtain ⟨B,η,hB,hη,h⟩ := power_comparison M (2*(3*C+2)) 3 hp
  refine ⟨B*8^η,η,by positivity,hη,fun k j => ?_⟩
  by_cases hk : k = j
  · rw [hk,sub_self,abs_zero]
    positivity
  have hk' := abs_pos.mpr (sub_ne_zero.mpr hk)
  refine (h (hM k) (hM j) (by positivity : 0 < 8*|k-j|) fun t => ?_).trans_eq ?_
  · refine (signal_lipschitz hH h0 ht k j t).trans ?_
    gcongr
    linarith
  · rw [Real.mul_rpow (by norm_num) hk'.le,mul_assoc]

end Frequency

/-- All current moments in the open range satisfy a uniform Hölder
estimate in momentum. -/
theorem CurrentUpper.current_power_holder {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {r : ℝ} (hr : -(2/3) < r) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ k j : ℝ,
      |(∫ w, |w|^r ∂Ik q k) - ∫ w, |w|^r ∂Ik q j| ≤ B*|k-j|^η := by
  simpa only [add_sub_cancel_right] using
    Frequency.positive_order_rate hu hc hd hH h0 ht (by linarith : 4/3 < r+2)

/-- Positive supercritical moment limits with a power error. -/
theorem StrongLimit.frequency_high (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) {p : ℝ} (hp : 4/3 < p) :
    Integrable (fun w => |w|^(p-2)) (Ik q 0) ∧
    0 < (∫ w, |w|^(p-2) ∂Ik q 0) ∧
      ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < Dk k →
        |freqMoment (Sk q k) p / Dk k^2 - ∫ w, |w|^(p-2) ∂Ik q 0| ≤ C*|k|^η := by
  have hr : -(2/3) < p-2 := by linarith
  obtain ⟨A,hA,hu⟩ := h.current_upper hd hH h0 ht
  obtain ⟨C,η,hC,hη,he⟩ := Frequency.positive_order_rate hu hA.le hd hH h0 ht hp
  obtain ⟨_,hb⟩ := current_power_bound hd hr
  obtain ⟨_,hl,hl'⟩ := current_lower_power hd hr
  refine ⟨(hb q hH h0 ht 0).1,hl.trans_le (hl' q hH h0 ht 0),C,η,hC,hη,?_⟩
  intro k hk
  rw [ward_moment hH h0 ht (by linarith : 0 < p) k,mul_div_cancel_left₀ _ (by positivity)]
  simpa only [sub_zero] using he k 0

end Kpz.Profile
