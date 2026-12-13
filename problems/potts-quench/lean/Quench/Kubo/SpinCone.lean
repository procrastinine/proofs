module

public import Quench.Kubo.LocalTerms

/-!
# A spin light cone uniform in the ring length
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo.Locality

open Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {C : Type*} [Fintype C] [DecidableEq C] {n m l : ℕ}
  {i j k c : Fin n} {f : C → ℝ} {t r : ℝ}


def terms (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) :
    Fin n ⊕ Fin n → Matrix (Fin n → C) (Fin n → C) ℂ :=
  Sum.elim (flip C) (fun i => edge C i (finRotate n i))

theorem hamiltonian_eq (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) :
    hamiltonian C n = (2*n : ℝ) • (1 : Matrix (Fin n → C) (Fin n → C) ℂ) - ∑ i, terms C n i := by
  have he : embed (Fin n → C) (G (finRotate n)) = ∑ i, terms C n i := by
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    ext b a
    rw [embed_apply,Matrix.map_apply,G_apply,Complex.ofReal_sum,Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [terms,Sum.elim_inl,Sum.elim_inr,flip,edge,embed_apply,Matrix.map_apply,
      Matrix.add_apply,Complex.ofReal_add,diagonal_apply,δ]
    by_cases h : b = a <;> simp [h]
  rw [← he,G,map_sub,map_smul,map_one,Fintype.card_fin,sub_sub_cancel,hamiltonian]

def Far (c : Fin n) (r : ℕ) (i : Fin n) : Prop :=
  r ≤ c.val ∧ c.val+r < n ∧ (i.val + r ≤ c.val ∨ c.val + r ≤ i.val)

theorem Far.prev {r : ℕ} (hi : Far c (r+1) i) : Far c r i := by
  unfold Far at *
  omega

theorem Far.ne {r : ℕ} (hi : Far c (r+1) i) : i ≠ c := by
  unfold Far at *
  omega

theorem rotate_steps (i : Fin n) :
    (finRotate n i).val = i.val+1 ∨ ((finRotate n i).val = 0 ∧ i.val+1=n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply,Fin.val_add_one]
    split_ifs <;> simp_all

theorem Far.right {r : ℕ} (hi : Far c (r+1) i) : Far c r (finRotate n i) := by
  have h := rotate_steps i
  unfold Far at *
  omega

theorem Far.left {r : ℕ} (hi : Far c (r+1) i) : Far c r ((finRotate n).symm i) := by
  have h := rotate_steps ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at h
  unfold Far at *
  omega

def Outside (C : Type*) [Fintype C] [DecidableEq C] (c : Fin n) (r : ℕ) (M : Matrix (Fin n → C) (Fin n → C) ℂ) : Prop :=
  (∃ i, Far c r i ∧ M = flip C i) ∨ (∃ i j, Far c r i ∧ Far c r j ∧ M = edge C i j)

theorem Outside.size {j : ℕ} {M : Matrix (Fin n → C) (Fin n → C) ℂ} (h : Outside C c j M) : ‖M‖ ≤ q C := by
  rcases h with ⟨i,_,rfl⟩|⟨i,k,_,_,rfl⟩
  · exact flip_norm C i
  exact edge_norm C i k

theorem Outside.start {j : ℕ} {M : Matrix (Fin n → C) (Fin n → C) ℂ} (h : Outside C c (j+1) M) :
    ⁅M,embed (Fin n → C) (Twist.site c f)⁆ = 0 := by
  rw [commute_iff]
  rcases h with ⟨i,hi,rfl⟩|⟨i,k,_,_,rfl⟩
  · exact flip_spin hi.ne
  exact edge_diagonal i k _

theorem Outside.step {r : ℕ} {M : Matrix (Fin n → C) (Fin n → C) ℂ} (h : Outside C c (r+1) M) :
    Outside C c r M ∧ ∃ s : Finset (Fin n ⊕ Fin n), s.card ≤ 2 ∧
      (∀ i ∈ s, Outside C c r (terms C n i)) ∧
      ⁅M,hamiltonian C n⁆ = -∑ i ∈ s, ⁅M,terms C n i⁆ := by
  have hh : ∃ u : ℝ, hamiltonian C n = u • (1 : Matrix (Fin n → C) (Fin n → C) ℂ) - ∑ i, terms C n i :=
    ⟨_,hamiltonian_eq C n⟩
  rcases h with ⟨i,hi,rfl⟩|⟨i,k,hi,hk,rfl⟩
  · refine ⟨Or.inl ⟨i,hi.prev,rfl⟩,{Sum.inr i,Sum.inr ((finRotate n).symm i)},?_,?_,?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact Or.inr ⟨_,_,hi.prev,hi.right,rfl⟩
      exact Or.inr ⟨_,_,hi.left,by simpa only [Equiv.apply_symm_apply] using hi.prev,rfl⟩
    · refine restrict_sum _ _ hh ?_
      rintro (j|j) hj
      · exact flip_commute C _ _
      simp only [mem_insert,mem_singleton,Sum.inr.injEq,not_or] at hj
      exact flip_edge C (Ne.symm hj.1) (fun h => hj.2 (by rw [h,Equiv.symm_apply_apply]))
  refine ⟨Or.inr ⟨i,k,hi.prev,hk.prev,rfl⟩,{Sum.inl i, Sum.inl k},?_,?_,?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Or.inl ⟨i,hi.prev,rfl⟩
    exact Or.inl ⟨k,hk.prev,rfl⟩
  · refine restrict_sum _ _ hh ?_
    rintro (j|j) hj
    · simp at hj
      exact (flip_edge C hj.1 hj.2).symm
    exact edge_diagonal i k _

variable [Nonempty C]

theorem edge_cone {r : ℕ} (hi : Far c r i) (hj : Far c r j) (f : C → ℝ) (t : ℝ) :
    ‖⁅edge C i j,moved t (embed (Fin n → C) (Twist.site c f))⁆‖ ≤
      2*q C*‖embed (Fin n → C) (Twist.site c f)‖*(1/2:ℝ)^r * Real.exp (16*q C*|t|) := by
  rw [moved_eq]
  have h := propagation (P := Outside C c) (hermitian C n) (Nat.cast_nonneg _ : 0 ≤ q C)
    (terms C n) (fun _ _ => Outside.size) (fun _ _ => Outside.start (f := f))
    (fun _ _ => Outside.step) r (M := edge C i j) (Or.inr ⟨i,j,hi,hj,rfl⟩) t
  norm_num at h
  exact h

end Quench.Potts.Kubo.Locality
end
