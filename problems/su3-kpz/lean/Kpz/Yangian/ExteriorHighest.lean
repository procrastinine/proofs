import Kpz.Yangian.Fermions
import Kpz.Yangian.ColumnDistance

/-!
# A highest operator for a two-column weight

Take a product with a doubled factor CᵢDᵢ for every row in both
columns and a single factor Cᵢ + Dᵢ for each remaining row.
Acting by a positive root can only replace an index by an earlier
one. That term vanishes by alternation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Fermions

variable {m n : ℕ} (F : Fermions m n)

lemma product_next (a l : ℕ) :
    F.product a 0 (l+1) = F.product a 0 l * F.factor a l := by
  rw [product_succ, zero_add]

lemma annihilate {a l i : ℕ} (hi : i < l)
    {X : One m} (hc : ∀ j, X * F.C j = -(F.C j * X))
    (hd : ∀ j, X * F.D j = -(F.D j * X)) (hf : F.factor a i * X = 0) :
    F.product a 0 l * X = 0 := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [product_next, mul_assoc]
    by_cases he : l = i
    · rw [he, hf, mul_zero]
    have hz := ih (by omega)
    rw [factor]
    split
    · rw [← anti_even (hc l) (hd l), ← mul_assoc, hz, zero_mul]
    rw [B, anti_symm (anti_sum (hc l) (hd l)), mul_neg, ← mul_assoc, hz, zero_mul, neg_zero]

lemma annihilateC {a l i : ℕ} (hi : i < l) (ha : i < a) :
    F.product a 0 l * F.C i = 0 := by
  apply F.annihilate hi (F.CC i) (F.CD i)
  rw [factor, ite_eq_left ha, mul_assoc, F.DC, mul_neg, ← mul_assoc,
    anti_square (F.CC i i), zero_mul, neg_zero]

lemma annihilateD {a l i : ℕ} (hi : i < l) (ha : i < a) :
    F.product a 0 l * F.D i = 0 := by
  apply F.annihilate hi (F.DC i) (F.DD i)
  rw [factor, ite_eq_left ha, mul_assoc, anti_square (F.DD i i), mul_zero]

lemma annihilateB (a : ℕ) {l i : ℕ} (hi : i < l) :
    F.product a 0 l * F.B i = 0 := by
  by_cases ha : i < a
  · rw [B, mul_add, F.annihilateC hi ha, F.annihilateD hi ha, add_zero]
  apply F.annihilate hi (fun j => anti_symm (F.CB j i)) (fun j => anti_symm (F.DB j i))
  rw [factor, ite_eq_right ha, anti_square (F.BB i i)]

/-- A raising operator either kills all p-indices, or moves
a single index to an earlier one. -/
def Raising (E : One m) : Prop :=
  ∀ j, j < n → (adM E (F.C j) = 0 ∧ adM E (F.D j) = 0) ∨
    ∃ i < j, ∃ z : ℂ, adM E (F.C j) = z • F.C i ∧ adM E (F.D j) = z • F.D i

lemma raised_factor {E : One m} (h : F.Raising E) (a : ℕ) {j : ℕ} (hj : j < n) :
    F.product a 0 j * adM E (F.factor a j) = 0 := by
  rcases h j hj with ⟨hc,hd⟩ | ⟨i,hi,z,hc,hd⟩
  · rw [factor]
    split
    · rw [ad_mul, hc, hd, zero_mul, mul_zero, add_zero, mul_zero]
    rw [B, map_add, hc, hd, add_zero, mul_zero]
  rw [factor]
  split
  next ha =>
    rw [ad_mul, hc, hd, smul_mul_assoc, mul_smul_comm, mul_add, mul_smul_comm,
      mul_smul_comm, F.CD j i, ← mul_assoc, F.annihilateC hi (hi.trans ha), zero_mul,
      smul_zero, zero_add, mul_neg, ← mul_assoc, F.annihilateD hi (hi.trans ha),
      zero_mul, neg_zero, smul_zero]
  rw [B, map_add, hc, hd, ← smul_add, mul_smul_comm, ← B, F.annihilateB a hi, smul_zero]

theorem raising_zero {E : One m} (h : F.Raising E) (a : ℕ) {l : ℕ} (hl : l ≤ n) :
    adM E (F.product a 0 l) = 0 := by
  induction l with
  | zero => rw [product, ad_apply, mul_one, one_mul, sub_self]
  | succ l ih =>
    rw [product_next, ad_mul, ih (by omega), zero_mul, zero_add, F.raised_factor h a hl]

/-- Cartan action in the common scale δ of the coordinates. -/
def CartanAction (δ : ℝ) (t : ℕ) (H : One m) : Prop :=
  ∀ j, j < n → adM H (F.C j) = (if t = j then (δ : ℂ) else 0) • F.C j ∧
    adM H (F.D j) = (if t = j then (δ : ℂ) else 0) • F.D j

theorem product_weight {H : One m} {δ : ℝ} {t : ℕ} (h : F.CartanAction δ t H)
    (a : ℕ) {l : ℕ} (hl : l ≤ n) :
    adM H (F.product a 0 l) =
      ((δ : ℂ) * (↑(Columns.box (min a l) t + Columns.box l t) : ℂ)) • F.product a 0 l := by
  induction l with
  | zero => simp [product, Columns.box, ad_apply]
  | succ l ih =>
    obtain ⟨hc,hd⟩ := h l hl
    rw [product_next, ad_mul, ih (by omega), smul_mul_assoc, factor]
    split
    next ha =>
      rw [ad_mul, hc, hd, smul_mul_assoc, mul_smul_comm, mul_add, mul_smul_comm,
        ← add_smul, ← add_smul]
      congr 1
      unfold Columns.box
      split_ifs <;> first | omega | ring
    rw [B, map_add, hc, hd, ← smul_add, mul_smul_comm, ← add_smul]
    congr 1
    unfold Columns.box
    split_ifs <;> first | omega | ring

theorem two_column_weight {H : One m} {δ : ℝ} {t : ℕ} (h : F.CartanAction δ t H)
    {u v : ℕ} (hl : u+v ≤ n) :
    adM H (F.product (u-v) 0 (u+v)) =
      ((δ : ℂ) * (Columns.row u v t : ℂ)) • F.product (u-v) 0 (u+v) := by
  rw [F.product_weight h _ hl, min_eq_left (by omega), Columns.row]

end Kpz.Yangian.Fermions
