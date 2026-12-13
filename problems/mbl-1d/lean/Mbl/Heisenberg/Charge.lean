module

public import Mbl.Heisenberg.Model

/-!
# Conservation of spin on an open chain

The exchange on a bond is the only term that can change the number of
up spins to its left. At the right end this proves total conservation.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Memory.Ising Mbl.LateTime
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {x y i : ℤ}

/-- Projector onto spin up, extended by zero outside the volume. -/
def number (Λ : Finset ℤ) (i : ℤ) : Op Λ :=
  if i ∈ Λ then (1/2 : ℂ) • (1 + Z Λ i) else 0

/-- The observable measured to the left of the bond (x, x+1). -/
def left (Λ : Finset ℤ) (x : ℤ) : Op Λ := realDiag (count Λ x)

lemma left_selfAdjoint (Λ : Finset ℤ) (x : ℤ) : IsSelfAdjoint (left Λ x) :=
  (realDiag_hermitian _).isSelfAdjoint

lemma number_norm_le (Λ : Finset ℤ) (i : ℤ) : ‖number Λ i‖ ≤ 1 := by
  unfold number
  split
  · rw [norm_smul]
    have hh := (norm_add_le (1 : Op Λ) (Z Λ i)).trans
      (add_le_add (norm_one (α := Op Λ)).le (Z_norm_le Λ i))
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (by norm_num)
  · simp

lemma number_apply (i : ↥Λ) (s r : Config Λ) :
    number Λ i.val s r = if s = r then (if s i then 1 else 0) else 0 := by
  rw [number, ite_eq_left i.property, Z, dite_eq_left i.property]
  by_cases h : s = r
  · subst r
    cases hi : s i <;> norm_num [Matrix.smul_apply, siteZ, realDiag, spin, hi]
  · simp [Matrix.smul_apply, siteZ, realDiag, h]

lemma left_eq_sum (Λ : Finset ℤ) (x : ℤ) :
    left Λ x = ∑ i ∈ Λ with i ≤ x, number Λ i := by
  rw [sum_filter, ← sum_coe_sort]
  ext s r
  rw [Matrix.sum_apply]
  by_cases h : s = r
  · subst r
    simp only [left, count, realDiag, diagonal_apply_eq, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h₁ h₂ h₂
    · rw [number_apply, ite_eq_left rfl, ite_eq_left h₁.2, Complex.ofReal_one]
    · exact (h₂ h₁.1).elim
    · rw [number_apply, ite_eq_left rfl, ite_eq_right (fun he => h₁ ⟨h₂, he⟩), Complex.ofReal_zero]
    · simp
  · rw [left, realDiag, diagonal_apply_ne _ h]
    exact (Finset.sum_eq_zero fun i _ => by split <;> simp [number_apply, h]).symm

lemma left_sub_eq_sum (h : x ≤ y) (Λ : Finset ℤ) :
    left Λ y - left Λ x = ∑ i ∈ Finset.Ioc x y, number Λ i := by
  have hs : Λ.filter (fun i => i ≤ x) ⊆ Λ.filter (fun i => i ≤ y) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩
  rw [left_eq_sum, left_eq_sum, ← Finset.sum_sdiff_eq_sub hs]
  apply Finset.sum_subset
  · intro i hi
    simp only [mem_sdiff, mem_filter, mem_Ioc] at hi ⊢
    exact ⟨lt_of_not_ge (fun e => hi.2 ⟨hi.1.1, e⟩), hi.1.2⟩
  · intro i hi hn
    have he : i ∉ Λ := by
      intro hm
      exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm, (mem_Ioc.mp hi).2⟩,
        fun hx => (mem_Ioc.mp hi).1.not_ge (mem_filter.mp hx).2⟩)
    simp [number, he]

lemma left_sub_norm (h : x ≤ y) (Λ : Finset ℤ) :
    ‖left Λ y - left Λ x‖ ≤ (y : ℝ) - x := by
  rw [left_sub_eq_sum h]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun i _ => number_norm_le Λ i)).trans ?_)
  rw [nsmul_eq_mul, mul_one, Int.card_Ioc, ← Int.cast_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub]

lemma count_swapSites (a b : ↥Λ) (h : a.val ≤ x ↔ b.val ≤ x) (s : Config Λ) :
    count Λ x (swapSites a b s) = count Λ x s := by
  let f := fun k : ↥Λ => if k.val ≤ x ∧ s k = true then (1 : ℝ) else 0
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap a b) f)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val ≤ x ↔ (Equiv.swap a b k).val ≤ x := by
    by_cases ha : k = a
    · simpa [ha] using h
    by_cases hb : k = b
    · simpa [hb] using h.symm
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  unfold f
  simp only [swapSites, Function.comp_apply, hk]

lemma swapOp_commute_left (a b : ↥Λ) (h : a.val ≤ x ↔ b.val ≤ x) :
    Commute (swapOp a b) (left Λ x) := by
  show swapOp a b * left Λ x = left Λ x * swapOp a b
  ext s r
  rw [swapOp_mul, mul_swapOp, left, realDiag, diagonal_apply, diagonal_apply,
    count_swapSites a b h]
  simp only [swapSites_eq_iff a b s r]

lemma exchange_commute_left (Λ : Finset ℤ) (h : i ≠ x) :
    Commute (exchange Λ i) (left Λ x) := by
  unfold exchange
  split
  · apply Commute.sub_left _ ((Commute.one_left _).smul_left _)
    exact (swapOp_commute_left _ _ (by dsimp; omega)).smul_left _
  · exact Commute.zero_left _

lemma diag_commute {K : Type*} [Fintype K] [DecidableEq K] (f g : K → ℝ) :
    Commute (realDiag f) (realDiag g) := by
  rw [Commute, SemiconjBy, realDiag, realDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

lemma left_commute (Λ : Finset ℤ) (x y : ℤ) : Commute (left Λ x) (left Λ y) :=
  diag_commute _ _

lemma Z_commute_left (Λ : Finset ℤ) (i x : ℤ) : Commute (Z Λ i) (left Λ x) := by
  unfold Z
  split
  · exact diag_commute _ _
  · exact Commute.zero_left _

lemma commutator_left (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) :
    H Λ W ω * left Λ x - left Λ x * H Λ W ω =
      exchange Λ x * left Λ x - left Λ x * exchange Λ x := by
  rw [H, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  have eq (i : ℤ) : (exchange Λ i + ((W * ω i / 2 : ℝ) : ℂ) • Z Λ i) * left Λ x -
      left Λ x * (exchange Λ i + ((W * ω i / 2 : ℝ) : ℂ) • Z Λ i) =
      exchange Λ i * left Λ x - left Λ x * exchange Λ i := by
    rw [add_mul, mul_add, ((Z_commute_left Λ i x).smul_left _).eq, add_sub_add_right_eq_sub]
  simp_rw [eq]
  apply sum_eq_single x
  · intro i _ hi
    exact sub_eq_zero.mpr (exchange_commute_left Λ hi).eq
  · intro hx
    simp [exchange, hx]

lemma left_commute_H_of_end (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (h : x + 1 ∉ Λ) :
    Commute (H Λ W ω) (left Λ x) := by
  apply sub_eq_zero.mp
  rw [commutator_left]
  simp [exchange, h]

end Mbl.Heisenberg
