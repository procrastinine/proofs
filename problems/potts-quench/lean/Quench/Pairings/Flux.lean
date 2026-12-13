module

public import Quench.Pairings.Orientation

/-!
# Sliding the cut past a complete set of oriented chords
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}
variable {A : Matching n} {i k : Fin (2*n)} {y z : Arrows n}

def total (y : Arrows n) := ∑ j, sign (bits y j)

theorem sign_opposite : ∀ a b : Bit, a ≠ b → sign a = -sign b := by
  intro a b h
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp_all

theorem total_zero (y : Half n) : total y.val = 0 := by
  have hs (b : Bit) : sign b = 1 - 2*(b.val:ℝ) := by
    rcases bit b with rfl|rfl <;> simp [show (1:Bit).val = 1 by decide]; norm_num
  have hm : ∑ j, (bits y.val j).val = n := (sum_bits y.val).trans y.2
  have he : (∑ j, ((bits y.val j).val:ℝ)) = n := by exact_mod_cast hm
  simp only [total,hs,sum_sub_distrib,← mul_sum,he,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem fits.cancel (h : fits A y) (P : Fin (2*n) → Prop) [DecidablePred P]
    (hp : ∀ j, P j ↔ P (A.pair j)) :
    (∑ j, if P j then sign (bits y j) else 0) = 0 := by
  let σ : Equiv.Perm (Fin (2*n)) := ⟨A.pair,A.pair,A.involutive,A.involutive⟩
  let f (j : Fin (2*n)) := if P j then sign (bits y j) else 0
  have he (j : Fin (2*n)) : f (σ j) = -f j := by
    change (if P (A.pair j) then sign (bits y (A.pair j)) else 0) = -f j
    simp only [f,← hp j,sign_opposite _ _ (h j)]
    split <;> simp
  have ht := Equiv.sum_comp σ f
  simp only [he,sum_neg_distrib] at ht
  change (∑ j, f j) = 0
  linarith

theorem flux_eq (y : Arrows n) (i : Fin (2*n)) :
    flux y i = ∑ j, if j < i then sign (bits y j) else 0 := by
  rw [flux,← sum_filter]
  congr 1
  ext j
  simp

theorem flux_next (y : Half n) (i : Fin (2*n)) :
    flux y.val (finRotate (2*n) i) = flux y.val i + sign (bits y.val i) := by
  have hv := rotate_val i
  have ht (j : Fin (2*n)) :
      (if j < finRotate (2*n) i then sign (bits y.val j) else 0) +
        (if i.val+1=2*n then sign (bits y.val j) else 0) =
      (if j < i then sign (bits y.val j) else 0) +
        (if j=i then sign (bits y.val i) else 0) := by
    by_cases he : j=i
    · subst j
      split_ifs at hv ⊢ <;> first | omega | ring
    split_ifs at hv ⊢ <;> first | omega | ring
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl fun j _ => ht j
  simp only [sum_add_distrib,← flux_eq] at hs
  have hz := total_zero y
  unfold total at hz
  by_cases h : i.val+1=2*n
  · simpa [h,hz] using hs
  simpa [h] using hs

theorem fits.slide {b : Half n} (h : fits A b.val) (i : Fin (2*n)) :
    flux b.val (finRotate (2*n) (A.pair i)) = flux b.val i := by
  have ht (j : Fin (2*n)) :
      (if arc i (A.pair i) j then sign (bits b.val j) else 0) =
      (if j < A.pair i then sign (bits b.val j) else 0) +
      (if j = A.pair i then sign (bits b.val (A.pair i)) else 0) -
      (if j < i then sign (bits b.val j) else 0) +
      (if i ≤ A.pair i then 0 else sign (bits b.val j)) := by
    unfold arc
    by_cases he : j=A.pair i
    · subst j
      split_ifs <;> first | omega | ring
    split_ifs <;> first | omega | ring
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl fun j _ => ht j
  rw [h.cancel _ (A.interval i)] at hs
  simp only [sum_add_distrib,sum_sub_distrib,← flux_eq] at hs
  rw [flux_next]
  by_cases he : i ≤ A.pair i
  · simp [he] at hs
    linarith
  have hz := total_zero b
  unfold total at hz
  simp [he,hz] at hs
  linarith

theorem short_empty {k : Fin (2*n)} (hk : k.val % 2 = 0) (h : fits (short n) y) :
    flux y k = 0 := by
  rw [flux_eq]
  apply h.cancel
  intro j
  apply sites_cases _ j
  intro a b
  cases b
  · rw [short_first,Fin.lt_def,Fin.lt_def]
    simp only [site,Bool.toNat_false,Bool.toNat_true]
    omega
  rw [short_second,Fin.lt_def,Fin.lt_def]
  simp only [site,Bool.toNat_false,Bool.toNat_true]
  omega

theorem v_canon [NeZero n] (A : Matching n) (k : Fin (2*n)) (c : ℝ) :
    v (canon A k).1 (canon A k).2 c = v A k c := by
  unfold canon
  split
  · rename_i h
    rw [h.1]
    funext y
    by_cases hf : fits (short n) y.val
    · simp [v,origin,hf,short_empty h.2 hf]
    simp [v,origin,hf]
  rfl

end Quench.Bethe.Pairings
end
