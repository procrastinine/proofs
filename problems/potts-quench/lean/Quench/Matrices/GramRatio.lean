module

public import Quench.Matrices.GramField

/-!
# Shortening a marked trace relative to its unmarked value

For a positive semidefinite transfer the two unmarked traces at
length j and 2j control a single positive insertion at every larger
length. No simplicity or lower bound on the leading eigenvalue is
required.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Heat.Gram

open Matrix
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {A Y : Matrix X X ℝ}
    {j n : ℕ}

theorem pair_nonneg (h : Gram A) (g : Gram Y) :
    0 ≤ trace (Y * A) := by
  rw [h.trace_eq]
  refine sum_nonneg fun i _ => ?_
  rw [← Matrix.mulVec_mulVec,h.eigen,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  exact mul_nonneg (h.root_nonneg i) (g.positive_form _)

theorem root_power_le (h : Gram A) (i : X) (n : ℕ) : h.root i^n ≤ trace (A^n) := by
  rw [h.power_trace]
  exact single_le_sum (f := fun i => h.root i ^ n)
    (fun k _ => pow_nonneg (h.root_nonneg k) _) (mem_univ i)

theorem shorten_ratio [Nonempty X] (h : Gram A) (g : Gram Y) (hn : j ≤ n) :
    trace (Y * A ^ n) * trace (A ^ (2*j)) ≤
      trace (Y * A ^ j) * trace (A ^ j) * trace (A ^ n) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h.root univ_nonempty
  have hm (k) := hi k (mem_univ k)
  have he := h.shorten_pair hm g hn
  have hs := h.shorten_pair (k := j) (m := 2*j) hm (Y := 1)
    (show Gram (1 : Matrix X X ℝ) from ⟨X,inferInstance,1,by simp⟩) (by omega)
  rw [one_mul,one_mul,show 2*j-j=j by omega] at hs
  have h₁ := (h.pow n).pair_nonneg g
  have h₂ := (h.pow j).pair_nonneg g
  refine (mul_le_mul he hs (h.pow _).trace_nonneg (h₁.trans he)).trans ?_
  rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hn,mul_comm]
  exact mul_le_mul_of_nonneg_left (h.root_power_le i n)
    (mul_nonneg h₂ (h.pow _).trace_nonneg)

theorem gram_diagonal (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) : Gram (diagonal f) := by
  let D := diagonal (fun i => Real.sqrt (f i))
  have he : Dᵀ = D := by
    ext i j
    by_cases h : i = j <;> simp [D,h,Ne.symm]
  refine ⟨X,inferInstance,D,?_⟩
  rw [he]
  unfold D
  rw [diagonal_mul_diagonal]
  simp only [fun i => Real.mul_self_sqrt (hf i)]

end Quench.Heat.Gram
end
