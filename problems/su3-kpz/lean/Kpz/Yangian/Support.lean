import Kpz.Yangian.Place

/-!
# Hilbert--Schmidt orthogonality on distinct exact supports

After subtracting both one-site pieces of a traceless pair,
its translates are pairwise orthogonal and orthogonal to every
single-site operator. These identities are finite-volume equalities.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

section General

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

lemma ms_add_orth {X Y : Matrix ι ι ℂ} (h : ntr (Xᴴ * Y) = 0) :
    ms (X + Y) = ms X + ms Y := by
  rw [ms_add, h, Complex.zero_re, mul_zero, add_zero]

lemma ms_sum (s : Finset α) (F : α → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ntr ((F i)ᴴ * F j) = 0) :
    ms (∑ i ∈ s, F i) = ∑ i ∈ s, ms (F i) := by
  rw [ms, conjTranspose_sum, Finset.sum_mul, ntr_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, ntr_sum, Finset.sum_eq_single_of_mem i hi
    (fun j hj he => h i hi j hj he.symm)]
  rfl

end General

variable {d n : ℕ} [NeZero d]

omit [NeZero d] in
lemma ntr_trL (X : Two d) : ntr (trL X) = ntr X := by
  rw [sum_two X]
  simp only [trL_sum, trL_smul, trL_kron, ntr_sum, ntr_smul, ntr_kronecker]

/-- Remove the one-site terms of a traceless operator. -/
def core (X : Two d) : Two d := X - (trR X ⊗ₖ 1 + 1 ⊗ₖ trL X)

lemma core_left {X : Two d} (hx : ntr X = 0) : trL (core X) = 0 := by
  rw [core, trL_sub, trL_add, trL_kron, trL_kron, ntr_one, Kpz.LaxChain.ntr_trR,
    hx, zero_smul, one_smul, zero_add, sub_self]

lemma core_right {X : Two d} (hx : ntr X = 0) : trR (core X) = 0 := by
  rw [core, trR_sub, trR_add, trR_kron, trR_kron, ntr_one, ntr_trL,
    hx, zero_smul, one_smul, add_zero, sub_self]

lemma place_orth_loc {X : Two d} (hl : trL X = 0) (hr : trR X = 0)
    (j : Fin n) (x : Fin (n+1)) (A : One d) :
    ntr ((place j X)ᴴ * loc x A) = 0 := by
  by_cases he : x = j.castSucc
  · subst x
    refine ntr_orth (j := j.succ) ?_ (comm_loc_of_ne ?_ _)
    · rw [place_ptr_right, hr, loc_zero]
    · intro h; simpa using congrArg Fin.val h
  · refine ntr_orth (j := j.castSucc) ?_ (comm_loc_of_ne he _)
    rw [place_ptr_left, hl, loc_zero]

lemma place_orth_place {X : Two d} (hl : trL X = 0) (hr : trR X = 0)
    {i j : Fin n} (he : i ≠ j) (Y : Two d) :
    ntr ((place i X)ᴴ * place j Y) = 0 := by
  rcases lt_or_gt_of_ne he with h | h
  · refine ntr_orth (j := i.castSucc) ?_ (place_away ?_ ?_ _)
    · rw [place_ptr_left, hl, loc_zero]
    · simpa using he
    · intro e
      have := congrArg Fin.val e
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
  · refine ntr_orth (j := i.succ) ?_ (place_away ?_ ?_ _)
    · rw [place_ptr_right, hr, loc_zero]
    · intro e
      have := congrArg Fin.val e
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    · simpa using he

def translateSum (X : Two d) (n : ℕ) : ChainOp d (n+1) := ∑ i : Fin n, place i X

lemma ms_translateSum {X : Two d} (hl : trL X = 0) (hr : trR X = 0) (n : ℕ) :
    ms (translateSum X n) = n * ms X := by
  rw [translateSum, ms_sum _ _ (fun _ _ _ _ he => place_orth_place hl hr he _)]
  simp only [ms_place, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma translate_orth_loc {X : Two d} (hl : trL X = 0) (hr : trR X = 0)
    (x : Fin (n+1)) (A : One d) :
    ntr ((translateSum X n)ᴴ * loc x A) = 0 := by
  rw [translateSum, conjTranspose_sum, Finset.sum_mul, ntr_sum]
  exact Finset.sum_eq_zero (fun i _ => place_orth_loc hl hr i x A)

lemma ms_sites {A : One d} (hA : ntr A = 0)
    (x : Fin n → Fin m) (hx : Function.Injective x) :
    ms (∑ j, loc (x j) A) = n * ms A := by
  rw [ms_sum _ _ (fun _ _ _ _ he => loc_orth (hx.ne he) hA _)]
  simp only [ms_loc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Kpz.Yangian
