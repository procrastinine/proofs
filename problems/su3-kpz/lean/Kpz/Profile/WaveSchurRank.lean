module

public import Kpz.Profile.WaveSchurRigid

/-!
# The commutator on the two halves of the moving basis
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.ComplexKernel

open UniformColour.Certificate.Square.Circle
open HalfLine Axis

attribute [local instance] nontrivial_space
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


def pos (b : ℝ → ℕ → ℝ) (L : ℝ) (n : ℕ) := W b L (basis n)
def neg (b : ℝ → ℕ → ℝ) (L : ℝ) (n : ℕ) := W b L (basis (-(n:ℤ)-1))

lemma positive_sign (i : ℕ) : signOp (basis (i:ℤ)) = basis (i:ℤ) := by
  rw [sign_mode,ite_eq_left (Int.natCast_nonneg _)]

lemma negative_sign (i : ℕ) : signOp (basis (-(i:ℤ)-1)) = -basis (-(i:ℤ)-1) := by
  rw [sign_mode,ite_eq_right (by omega)]

include h hL

lemma commuted (x : Space) :
    bracket (involution b L) (motion b 0) (W b L x) =
      W b L (bracket signOp (motion b L) x) := by
  have hk : involution b L * W b L = W b L * signOp := by
    rw [involution,mul_assoc,Unitary.star_mul_self_of_mem (unitary_W h hL),mul_one]
  rw [← mul_apply_eq_comp,bracket,sub_mul,mul_assoc,mul_assoc,← intertwine h hL,hk,
    ← mul_assoc,← mul_assoc,hk,← intertwine h hL,mul_assoc,mul_assoc,
    ← mul_sub,mul_apply_eq_comp,bracket]

lemma comm_pos (i : ℕ) :
    bracket (involution b L) (motion b 0) (pos b L i) = (2*b L (i+1)) • neg b L i := by
  rw [pos,neg,commuted h hL,bracket,_root_.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    positive_sign,shift_pos h hL,map_sub signOp,ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower,negative_sign,sign_mode,
    ite_eq_left (show (0:ℤ) ≤ (i:ℤ)+1 by omega)]
  simp only [map_neg,map_sub,ContinuousLinearMap.map_smul_of_tower]
  module

lemma comm_neg (i : ℕ) :
    bracket (involution b L) (motion b 0) (neg b L i) = (2*b L i) • pos b L i := by
  rw [pos,neg,commuted h hL,bracket,_root_.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    negative_sign,map_neg]
  cases i with
  | zero =>
    rw [h.boundary L hL,Nat.cast_zero,neg_zero,zero_sub,shift_zero h hL,
      show signOp (basis 0) = basis 0 from positive_sign 0,map_sub,map_neg]
    module
  | succ i =>
    rw [shift_neg h hL,map_add,ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower,negative_sign,sign_mode,
      ite_eq_left (show (0:ℤ) ≤ (i:ℤ)+1 by omega)]
    simp only [Nat.cast_add,Nat.cast_one,map_neg,map_sub,map_add,ContinuousLinearMap.map_smul_of_tower]
    module

lemma op_piece (n : ℕ) (v : Space) : integral (piece b L n) v =
    (2*b L n) • (⟪neg b L n,v⟫_ℂ • pos b L n) +
    (2*b L (n+1)) • (⟪pos b L n,v⟫_ℂ • neg b L n) := by
  have hg : embed (upper b L n) = pos b L n := (columns h hL n).1.symm
  have hj : embed (lower b L n) = neg b L n := (columns h hL n).2.symm
  rw [piece,map_add,ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,
    _root_.add_apply,smul_apply,smul_apply,tensor_action,tensor_action,hg,hj]

lemma piece_pos (i n : ℕ) : integral (piece b L n) (pos b L i) =
    if n = i then (2*b L (i+1)) • neg b L i else 0 := by
  rw [op_piece h hL]
  have hz : ⟪neg b L n,pos b L i⟫_ℂ = 0 := by
    rw [neg,pos,inner_map_map_of_mem_unitary (unitary_W h hL)]
    exact basis.orthonormal.inner_eq_zero (by omega)
  have hf : ⟪pos b L n,pos b L i⟫_ℂ = if n = i then 1 else 0 := by
    rw [pos,pos,inner_map_map_of_mem_unitary (unitary_W h hL),
      orthonormal_iff_ite.mp basis.orthonormal]
    simp
  rw [hz,hf]
  split <;> simp_all

lemma piece_neg (i n : ℕ) : integral (piece b L n) (neg b L i) =
    if n = i then (2*b L i) • pos b L i else 0 := by
  rw [op_piece h hL]
  have hz : ⟪pos b L n,neg b L i⟫_ℂ = 0 := by
    rw [neg,pos,inner_map_map_of_mem_unitary (unitary_W h hL)]
    exact basis.orthonormal.inner_eq_zero (by omega)
  have hf : ⟪neg b L n,neg b L i⟫_ℂ = if n = i then 1 else 0 := by
    rw [neg,neg,inner_map_map_of_mem_unitary (unitary_W h hL),
      orthonormal_iff_ite.mp basis.orthonormal]
    split_ifs <;> first | rfl | omega
  rw [hz,hf]
  split <;> simp_all

end Kpz.Profile.Schur.ComplexKernel
