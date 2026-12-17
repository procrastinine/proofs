import Kpz.ThermalState.BlockDiscount

/-!
# Uniform discount for singleton blocks

A fixed discount and the renewal theorem give constants independent
of the register size. For a variable absorption time M, a path
either has enough singleton blocks to pay the desired exponential,
or its probability is controlled by the fixed discount.
-/

noncomputable section

open Finset Real Kpz.ThermalState.Block

namespace Kpz.ThermalRegister

lemma span_length (js : List ℕ) : js.length ≤ span js 0 := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih => rw [List.length_cons, span]; omega

lemma hits_cons (j : ℕ) (js : List ℕ) :
    hits 1 1 (j::js) = (if j = 0 then 1 else 0) + hits 1 1 js := by
  simp [hits, hit, remaining]

lemma hits_append (js ks : List ℕ) :
    hits 1 1 (js ++ ks) = hits 1 1 js + hits 1 1 ks := by
  induction js with
  | nil => simp [hits]
  | cons j js ih => rw [List.cons_append, hits_cons, hits_cons j js, ih, add_assoc]

lemma hits_reverse (js : List ℕ) : hits 1 1 js.reverse = hits 1 1 js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.reverse_cons, hits_append, ih, hits_cons, hits_cons]
    simp only [hits, zero_add, add_comm]

lemma discount_split {M α : ℝ} (hM : 1 ≤ M) (n k : ℕ) :
    exp (-(k:ℝ)/M) ≤ exp (-α*n/M) + exp (α*n) * exp (-1)^k := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  rcases le_total (α*n) (k:ℝ) with h | h
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  apply le_add_of_nonneg_of_le (exp_pos _).le
  exact exp_le_exp.mpr ((div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg k)) hm.le).trans (by linarith))

/-- A common exponential bound valid for every M ≥ 1, even when
the discount changes with the size of the register. -/
theorem uniform_discount (L : Law) :
    ∃ α C : ℝ, 0 < α ∧ 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ n : ℕ,
      (∑ js ∈ pieces n, L.conditioned n js * exp (-(hits 1 1 js : ℝ)/M)) ≤
        C * exp (-α*n/M) := by
  obtain ⟨c,K,hc,hK,h⟩ := L.conditioned_discount (a:=exp (-1)) (exp_pos _).le
    (exp_lt_one_iff.mpr (by norm_num)) (le_refl 1)
  refine ⟨c/2,1+K,by positivity,by linarith,fun M hM n => ?_⟩
  have hm : 0 < M := zero_lt_one.trans_le hM
  calc
    _ ≤ ∑ js ∈ pieces n, L.conditioned n js *
        (exp (-(c/2)*n/M) + exp ((c/2)*n) * exp (-1)^(hits 1 1 js)) :=
      Finset.sum_le_sum fun js _ => mul_le_mul_of_nonneg_left
        (discount_split hM n (hits 1 1 js)) (L.conditioned_pos _ _).le
    _ = exp (-(c/2)*n/M) + exp ((c/2)*n) *
        ∑ js ∈ pieces n, L.conditioned n js * exp (-1)^(hits 1 1 js) := by
      simp only [mul_add, Finset.sum_add_distrib,
        mul_left_comm (L.conditioned _ _) (exp _), ← Finset.mul_sum, ← Finset.sum_mul,
        L.conditioned_mass, one_mul]
    _ ≤ exp (-(c/2)*n/M) + exp ((c/2)*n) * (K * exp (-c*n)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h n) (exp_pos _).le)
    _ ≤ _ := by
      rw [add_mul, one_mul, mul_left_comm (exp _) K, ← exp_add]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply exp_le_exp.mpr
      rw [le_div_iff₀ hm]
      have hn : 0 ≤ c/2*n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM hn]

end Kpz.ThermalRegister
