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

lemma differenceSignal_change {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (n : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k j t : ℝ, 0 < t →
      |differenceSignal q k n 1 t - differenceSignal q j n 1 t| ≤
        A*|k-j|^(1/2:ℝ)*t^((2*((n:ℝ)+1)+3)/2) ∧
      |differenceSignal q k n 1 t - differenceSignal q j n 1 t| ≤ B*t^(4/3:ℝ) := by
  obtain ⟨M,hM,hm⟩ := differenceSignal_small hd hH h0 ht n
  obtain ⟨L,hL,hl⟩ := differenceSignal_lipschitz hH h0 ht n 1
  let A := Real.sqrt (M*L)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨A+1,2^n*(2*(3*C+2)),by positivity,by positivity,?_⟩
  intro k j t hT
  have hk := differenceSignal_nonneg q n k t
  have hj := differenceSignal_nonneg q n j t
  constructor
  · have hs : |differenceSignal q k n 1 t - differenceSignal q j n 1 t| ≤
        M*t^(2*((n:ℝ)+1)) := by
      rw [abs_le]
      constructor <;> linarith [hm k t hT,hm j t hT]
    have he := hl k j t
    rw [abs_of_pos hT,←mul_assoc] at he
    refine (mixed_power hM hL (abs_nonneg _) hT hs he).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)
  rw [abs_le]
  constructor <;> linarith [differenceSignal_large hu hc hH h0 ht n k t hT,
    differenceSignal_large hu hc hH h0 ht n j t hT]

theorem positive_order_rate {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {p : ℝ} (hp : 4/3 < p) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ k j : ℝ,
      |(∫ w, |w|^(p-2) ∂Ik q k) - ∫ w, |w|^(p-2) ∂Ik q j| ≤ B*|k-j|^η := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  let a := (2*((n:ℝ)+1)+3)/2
  have hn' : p < 2*((n:ℝ)+1) := by linarith
  have ha : p < a := by unfold a; linarith
  obtain ⟨A,B,hA,hB,hb⟩ := differenceSignal_change hu hc hd hH h0 ht n
  have hD := cosineIntegral_pos (by linarith : 0 < p) hn'
  have h₀ := sub_pos.mpr ha
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr (hp.trans ha)
  refine ⟨(A/(a-p)+B/(p-4/3)) / cosineIntegral n p,
    (1/2)*((p-4/3)/(a-4/3)),by positivity,by positivity,?_⟩
  intro k j
  by_cases h : k = j
  · rw [h,sub_self,abs_zero]
    positivity
  have hk := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨hi,he⟩ := differenceSignal_formula hd hH h0 ht hp hn' k
  obtain ⟨hi',he'⟩ := differenceSignal_formula hd hH h0 ht hp hn' j
  rw [div_mul_eq_mul_div₀,le_div_iff₀ hD,← abs_of_pos hD,←abs_mul,
    sub_mul,←he,←he',← integral_sub hi hi',Real.rpow_mul hk.le]
  simp_rw [← sub_mul]
  exact (weighted_between ((differenceSignal_measurable q k n 1).sub
    (differenceSignal_measurable q j n 1)) (by positivity : 0 < |k-j|^(1/2:ℝ))
    hp ha (A := A) (B := B) (fun t hT => (hb k j t hT).1) (fun t hT => (hb k j t hT).2)).2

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
