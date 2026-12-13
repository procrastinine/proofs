module

public import Monitored.PairSwap

/-!
# Products of two-time laws
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

abbrev States (α : Type*) := α → Pair

variable {α : Type*} [DecidableEq α]

def over (s : Finset α) (M : α → Table Pair) : Table (States α) :=
  Matrix.of fun x y => ∏ i ∈ s, M i (x i) (y i)

theorem over_pos (s : Finset α) (M : α → Table Pair) (hm : ∀ i, (M i).PosSemidef) :
    (over s M).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    have h : over ∅ M = vecMulVec (fun _ => (1 : ℝ)) (star (fun _ => (1 : ℝ))) := by
      ext; simp [over, vecMulVec]
    rw [h]
    exact posSemidef_vecMulVec_self_star _
  | @insert a s ha ih =>
    have h := ((hm a).submatrix (fun x : States α => x a)).hadamard ih
    convert h using 1
    ext x y
    simp [over,prod_insert,ha]

theorem over_sub (s : Finset α) (M N : α → Table Pair)
    (hm : ∀ i, (M i).PosSemidef) (hn : ∀ i, (N i).PosSemidef)
    (h : ∀ i, (M i - N i).PosSemidef) : (over s M - over s N).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show over ∅ M = over ∅ N by ext; simp [over], sub_self]
    exact PosSemidef.zero
  | @insert a s ha ih =>
    let r := fun x : States α => x a
    have hu := (((h a).submatrix r).hadamard (over_pos s M hm)).add
      (((hn a).submatrix r).hadamard ih)
    convert hu using 1
    ext x y
    simp [over,prod_insert,ha,r]
    ring

variable [Fintype α] {M : α → Table Pair}

abbrev productLaw (M : α → Table Pair) := over univ M

theorem product_joint (h : ∀ i, Joint (M i)) : Joint (productLaw M) := by
  refine ⟨fun x y => prod_nonneg fun i _ => (h i).nonneg _ _,?_,
    over_pos _ _ fun i => (h i).psd⟩
  change (∑ x : States α, ∑ y : States α, ∏ i, M i (x i) (y i)) = 1
  have hi (x : States α) : (∑ y : States α, ∏ i, M i (x i) (y i)) =
      ∏ i, ∑ b, M i (x i) b := (Fintype.prod_sum (κ := fun _ => Pair)
        (fun i b => M i (x i) b)).symm
  simp only [hi]
  rw [← Fintype.prod_sum (κ := fun _ => Pair) (fun i a => ∑ b, M i a b)]
  exact prod_eq_one fun i _ => (h i).mass

theorem product_floor (h : ∀ i, Safe (M i)) : Floor (productLaw M) ((1/8)^Fintype.card α) := by
  let N := fun _ : α => (1/8:ℝ) • (1 : Table Pair)
  have he : over univ N = (1/8:ℝ)^Fintype.card α • (1 : Table (States α)) := by
    ext x y
    simp [over,N,Matrix.one_apply,mul_ite,prod_ite_zero,funext_iff]
  rw [Floor,← he]
  exact over_sub _ M N (fun i => (h i).1.psd)
    (fun _ => PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/8)) (fun i => (h i).2)

end Monitored.Exclusion
