import Kpz.ThermalTransport.DifferenceStep

/-!
# Summing the off-diagonal terms of the difference recurrence

A small weight for each created or traced site offsets both subset
sums. The reserve needed for the diagonal coefficient is independent
of the size of the physical chain.
-/

noncomputable section
open Finset Real

namespace Kpz.ThermalTransport

variable {ι : Type*} [DecidableEq ι]

namespace Difference

variable {x δ : ℝ} {S U A L : Finset ι}

omit [DecidableEq ι] in
theorem subset_sum (S : Finset ι) (x : ℝ) :
    ∑ A ∈ S.powerset, x^A.card = (1+x)^S.card := by
  simpa only [prod_const] using (prod_one_add (f := fun _ : ι => x) S).symm

theorem small_exponential (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    exp (δ/2) ≤ 1+δ := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(δ/2))) (by positivity : 0 ≤ 1+δ)
  rw [exp_neg,← div_eq_mul_inv] at h
  have h' : (1:ℝ) ≤ (1+δ)/exp (δ/2) := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hd)]
  simpa using (le_div_iff₀ (exp_pos _)).mp h'

theorem reserve (hU : U ⊆ S) (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hh : 4 * S.card * x ≤ δ) :
    ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset,
      (if A = ∅ ∧ L = ∅ then 0 else x^(A.card + L.card)) ≤ δ := by
  have hsum : ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset,
      (if A = ∅ ∧ L = ∅ then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp
    · exact fun A _ ha => sum_eq_zero fun _ _ => ite_eq_right (fun h => ha h.1)
  have he : ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset, x^(A.card + L.card) ≤ 1+δ := by
    calc
      _ ≤ ∑ A ∈ S.powerset, x^A.card * (1+x)^S.card := by
        refine sum_le_sum fun A _ => ?_
        simp_rw [pow_add,← Finset.mul_sum,subset_sum]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
          (card_le_card (sdiff_subset.trans hU))) (by positivity)
      _ = (1+x)^(S.card+S.card) := by rw [← Finset.sum_mul,subset_sum,pow_add]
      _ ≤ exp x ^ (S.card+S.card) :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) _
      _ ≤ exp (δ/2) := by rw [← exp_nat_mul,exp_le_exp,Nat.cast_add]; linarith
      _ ≤ _ := small_exponential hδ hd
  apply le_of_add_le_add_left (a := (1:ℝ))
  conv_lhs => lhs; rw [← hsum]
  rw [← sum_add_distrib]
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun L _ => ?_
  by_cases h : A = ∅ ∧ L = ∅
  · simp [h.1,h.2]
  · simp [h]

theorem cardinal (hA : A ⊆ S) (hL : L ⊆ U \ A) :
    A.card + L.card + (A ∩ U).card + ((S \ A).card + (U \ (A ∪ L)).card) =
      S.card + U.card := by
  have h : U \ (A ∪ L) = (U \ A) \ L := by ext; simp; tauto
  have h₁ := card_le_card hA
  have h₂ := card_le_card hL
  have h₃ := card_sdiff_add_card_inter U A
  rw [inter_comm] at h₃
  rw [h,card_sdiff_of_subset hA,card_sdiff_of_subset hL]
  omega

end Difference
end Kpz.ThermalTransport
