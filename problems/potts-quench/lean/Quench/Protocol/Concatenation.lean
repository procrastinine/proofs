module

public import Quench.Protocol.RealStability

/-!
# Concatenation and reversal

Appending the negative reversed durations implements the adjoint
of a real pulse train. The overlap identity also checks the order
of the factors, which matters for signed detector tests.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

def followed {α : Type*} (n : ℕ) (a d : ℕ → α) (i : ℕ) :=
  if i ≤ n then a i else d (i-n)

theorem continuous_followed {Y α : Type*} [TopologicalSpace Y] [TopologicalSpace α]
    {a d : Y → ℕ → α} (ha : Continuous a) (hd : Continuous d) (n : ℕ) :
    Continuous (fun y => followed n (a y) (d y)) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ≤ n
  · simpa only [Function.comp_def,followed,ite_eq_left hi] using (continuous_apply i).comp ha
  simpa only [Function.comp_def,followed,ite_eq_right hi] using (continuous_apply (i-n)).comp hd

def reverseTimes (n : ℕ) (t : ℕ → ℝ) (i : ℕ) := -reverseSteps n t i

theorem elapsed_succ (t : ℕ → ℝ) (n : ℕ) : elapsed t (n+1) = elapsed t n + t (n+1) :=
  Finset.sum_range_succ _ _

theorem elapsed_reverse (n : ℕ) (t : ℕ → ℝ) : elapsed (reverseTimes n t) n = -elapsed t n := by
  unfold elapsed
  rw [← Finset.sum_range_reflect (fun i => t (i+1)) n,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh := Finset.mem_range.mp hi
  simp only [reverseTimes,reverseSteps,Nat.add_sub_cancel,show n-1-i+1=n-i by omega]

theorem elapsed_followed (n m : ℕ) (t u : ℕ → ℝ) :
    elapsed (followed n t u) (n+m) = elapsed t n + elapsed u m := by
  unfold elapsed
  rw [Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · exact ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  simp only [followed,ite_eq_right (show ¬n+i+1 ≤ n by omega),show n+i+1-n=i+1 by omega]

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {v w : Columns J H}
    {κ : Type*} [Fintype κ] {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    (c d : ℕ → κ → ℝ) (t u : ℕ → ℝ)

theorem train_prefix {i n : ℕ} (hi : i ≤ n) :
    train ρ hX (followed n c d) (followed n t u) v i = train ρ hX c t v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [train,train,ih (Nat.le_of_succ_le hi)]
    simp only [followed,ite_eq_left hi]

theorem train_followed (n m : ℕ) :
    train ρ hX (followed n c d) (followed n t u) v (n+m) =
      train ρ hX d u (train ρ hX c t v n) m := by
  induction m with
  | zero => exact train_prefix hX c d t u le_rfl
  | succ m ih =>
    rw [← Nat.add_assoc,train,train,ih]
    simp only [followed,ite_eq_right (show ¬n+m+1 ≤ n by omega),show n+m+1-n=m+1 by omega]

theorem train_adjoint (n : ℕ) :
    ⟪v,train ρ hX (reverseSteps n c) (reverseTimes n t) w n⟫_ℂ = ⟪train ρ hX c t v n,w⟫_ℂ := by
  have he (i : ℕ) (hi : i ≤ n) :
      ⟪train ρ hX c t v i,backward ρ hX c t w n i⟫_ℂ = ⟪v,backward ρ hX c t w n 0⟫_ℂ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [train,← backward_step hX t hi,LinearIsometryEquiv.inner_map_map]
      exact ih (Nat.le_of_succ_le hi)
  have hh := he n le_rfl
  rw [backward_last] at hh
  exact hh.symm

end Quench.Protocol
end
