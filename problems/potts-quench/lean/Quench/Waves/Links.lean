module

public import Quench.Waves.Sites

/-!
# Positive transitions of the untwisted matrix
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology Real
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
variable {γ c x y : ℝ} {u : Fin n → ℝ}

theorem realB_nonneg (n : ℕ) [NeZero n] (d : ℝ) (hd : 0 ≤ d) (i j : Half n) :
    0 ≤ realB n d 0 i j := by
  unfold realB arrowMatrix
  apply sum_nonneg
  intro k _
  simp only [sign_zero,ite_self]
  positivity

variable [NeZero n] {d : ℝ}

private theorem positive_hop (hd : 0 ≤ d) (y z : Half n) (j : Fin n)
    (he : (vertical y.1 j = 0 ∧ odd y.1 j = z.1) ∨
      (horizontal y.1 j = 0 ∧ even y.1 j = z.1)) :
    0 < realB n d 0 y z := by
  unfold realB arrowMatrix
  apply sum_pos'
  · intro k _
    simp only [sign_zero,ite_self]
    positivity
  refine ⟨j,mem_univ _,?_⟩
  rcases he with ⟨hv,ho⟩|⟨hv,ho⟩ <;>
    simp only [hv,ho,sign_zero,ite_self,ite_true] <;> positivity

/-- Consecutive unequal bits can be exchanged in both directions. -/
theorem adjacent_hop (hd : 0 ≤ d) (y : Half n) (k : Fin (2*n))
    (he : bits y.1 k ≠ bits y.1 (finRotate (2*n) k)) :
    ∃ z : Half n, (∀ p, bits z.1 p = bits y.1 (Equiv.swap k (finRotate (2*n) k) p)) ∧
      0 < realB n d 0 y z ∧ 0 < realB n d 0 z y := by
  obtain ⟨⟨j,b⟩,hk⟩ := (sites n).surjective k
  rw [← hk,sites_apply] at he ⊢
  cases b
  · rw [next_first] at he ⊢
    have hv : vertical y.1 j = 0 := by rw [vertical_zero]; simpa using he
    let z : Half n := ⟨odd y.1 j,odd_balanced hv y.2⟩
    refine ⟨z,bits_odd hv,positive_hop hd y z j (.inl ⟨hv,rfl⟩),
      positive_hop hd z y j (.inl ?_)⟩
    simp [z,hv]
  rw [next_second] at he ⊢
  have hp : prev (finRotate n j) = j := (finRotate n).symm_apply_apply j
  have hv : horizontal y.1 (finRotate n j) = 0 := by
    rw [horizontal_zero,hp]
    simpa using he.symm
  let z : Half n := ⟨even y.1 (finRotate n j),even_balanced hv y.2⟩
  refine ⟨z,?_,positive_hop hd y z _ (.inr ⟨hv,rfl⟩),
    positive_hop hd z y (finRotate n j) (.inr ?_)⟩
  · simpa only [hp] using bits_even hv
  simp only [z,horizontal_even,hv,even_twice,and_self]

end Quench.Bethe
end
