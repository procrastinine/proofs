import Kpz.Ballistic.Centering

/-!
# Iterating a renewal bound

A summable source gives a uniform bound. A bounded source costs one
factor of the length. We use these two estimates in succession, first
for the conditional mean and then for the second moment.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

namespace Renewal

variable (L : Law)

lemma accumulate {V F : ℕ → ℝ} (hz : V 0 = 0) (hf : ∀ n, 0 ≤ F n)
    (h : ∀ n, V (n+1) ≤ F n + ∑ j ∈ range (n+1), L.w j * V (n-j)) :
    ∀ n, V n ≤ ∑ i ∈ range n, F i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [hz]
    | succ n =>
      rw [sum_range_succ,add_comm _ (F n)]
      refine (h n).trans (add_le_add le_rfl ?_)
      calc
        _ ≤ ∑ j ∈ range (n+1), L.w j * ∑ i ∈ range n, F i := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            ((ih (n-j) (by omega)).trans ?_) (L.wpos j).le
          exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n j)) fun i _ _ => hf i
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (sum_nonneg fun i _ => hf i)
            (sub_nonneg.mp (L.survival_nonneg _))

lemma bounded {V F : ℕ → ℝ} (hz : V 0 = 0) (hf : ∀ n, 0 ≤ F n)
    (h : ∀ n, V (n+1) ≤ F n + ∑ j ∈ range (n+1), L.w j * V (n-j))
    (hs : Summable F) : ∃ B, 0 ≤ B ∧ ∀ n, V n ≤ B :=
  ⟨∑' n, F n,tsum_nonneg hf,fun n => (accumulate L hz hf h n).trans
    (hs.sum_le_tsum _ fun i _ => hf i)⟩

lemma linear {V : ℕ → ℝ} (hz : V 0 = 0) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n, V (n+1) ≤ C + ∑ j ∈ range (n+1), L.w j * V (n-j)) (n : ℕ) :
    V n ≤ n * C := by
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    accumulate L hz (fun _ => hc) h n

end Renewal

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
variable {R : Gate α d} {D : ∀ n, Joint α d n}
    (η : Bond d) (β : ℝ) (S : Scale (Z η β))

lemma step_cost (n j : ℕ) :
    ‖((law η β S).w j:ℂ) • step η β R j (total η β S D n)‖ ≤
      (law η β S).w j * ‖total η β S D n‖ :=
  Poisson.weighted _ _ (step_norm η β R) _ _

omit [Nonempty α] in
lemma total_zero {D : ∀ n, Joint α d n} (hz : D 0 = 0) : ‖total η β S D 0‖ = 0 := by
  simp [total,hz]

end Kpz.Ballistic
