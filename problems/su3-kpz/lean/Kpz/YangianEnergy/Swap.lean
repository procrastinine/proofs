import Kpz.YangianEnergy.Cycle
import Kpz.Rows.Finite.RowK

/-!
# Regularity of the periodic transfer matrix

A swap with an unused site moves the entire auxiliary dependence
of an operator into that site. Applying this to a product of swaps
shows that the normalized trace at zero is a unitary divided by
the dimension of the auxiliary space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker

namespace Kpz.Yangian

namespace Periodic

variable {d L : ℕ}

abbrev register (d L : ℕ) := PairM (Fin d) (Cfg d L)

def exchangeAt (i : Fin L) : register d L := thA i swapM

lemma exchangeAt_star (i : Fin L) : (exchangeAt (d := d) i)ᴴ = exchangeAt i := by
  rw [exchangeAt, ← thA_conjTranspose, swapM_herm]

lemma exchangeAt_square (i : Fin L) : exchangeAt (d := d) i * exchangeAt i = 1 := by
  rw [exchangeAt, ← map_mul, swapM_mul_swapM, map_one]

lemma exchangeAt_move (i : Fin L) (A : One d) :
    exchangeAt i * auxHom (Fin d) (Cfg d L) A =
    siteHom (Fin d) (Cfg d L) (loc i A) * exchangeAt i := by
  rw [exchangeAt, ← thA_aux i, ← thA_site, ← map_mul, ← map_mul]
  congr 1
  ext ⟨x,y⟩ ⟨x',y'⟩
  rw [swapM_mul_apply, mul_swapM_apply, auxHom_apply, siteHom_apply, kronecker_apply,
    kronecker_apply, mul_comm]

lemma exchangeAt_reverse (i : Fin L) (A : One d) :
    auxHom (Fin d) (Cfg d L) A * exchangeAt i =
    exchangeAt i * siteHom (Fin d) (Cfg d L) (loc i A) := by
  have he := congrArg (fun M => exchangeAt i * M * exchangeAt i) (exchangeAt_move i A)
  simp only [← mul_assoc, exchangeAt_square, one_mul] at he
  rw [mul_assoc, exchangeAt_square, mul_one] at he
  exact he

lemma exchangeAt_trace (i : Fin L) :
    ptrA (exchangeAt (d := d) i) = (d : ℂ)⁻¹ • 1 := by
  ext x y
  simp only [exchangeAt, ptrA, thA_apply, thF, swapM, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fintype.card_fin]
  by_cases he : x = y
  · subst y
    simp [ite_and]
  rw [ite_eq_right he, mul_zero, Finset.sum_eq_zero, mul_zero]
  intro a _
  split_ifs with h h'
  · exact False.elim (he (by rw [h, ← h'.1, ← h'.2, Function.update_eq_self]))
  all_goals rfl

variable [NeZero d]

lemma physical_of_commute {M : register d L}
    (h : ∀ A, Commute (auxHom (Fin d) (Cfg d L) A) M) :
    siteHom (Fin d) (Cfg d L) (ptrA M) = M := by
  rw [← stdMU_ptr]
  exact MU.ptr_of_comm _ (fun a b => (h _).symm.eq)

lemma exchangeAt_physical {i : Fin L} {M : register d L}
    (h : ∀ A, Commute (siteHom (Fin d) (Cfg d L) (loc i A)) M) :
    siteHom (Fin d) (Cfg d L) (ptrA (exchangeAt i * M * exchangeAt i)) =
      exchangeAt i * M * exchangeAt i := by
  apply physical_of_commute
  intro A
  show _ * _ = _ * _
  rw [← mul_assoc, ← mul_assoc, exchangeAt_reverse, mul_assoc (exchangeAt i), (h _).eq,
    mul_assoc (exchangeAt i), mul_assoc M, ← exchangeAt_move]
  simp only [mul_assoc]

lemma exchangeAt_unitary {i : Fin L} {M : register d L}
    (h : ∀ A, Commute (siteHom (Fin d) (Cfg d L) (loc i A)) M) (hm : Mᴴ * M = 1) :
    let X := ptrA (exchangeAt i * M * exchangeAt i)
    Xᴴ * X = 1 ∧ ptrA (M * exchangeAt i) = (d : ℂ)⁻¹ • X := by
  intro X
  have he : siteHom (Fin d) (Cfg d L) X = exchangeAt i * M * exchangeAt i :=
    exchangeAt_physical h
  constructor
  · apply siteHom_injective (α := Fin d)
    rw [map_mul, map_one, ← conjTranspose_siteHom, he, conjTranspose_mul, conjTranspose_mul,
      exchangeAt_star, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (exchangeAt i) (exchangeAt i),
      exchangeAt_square, mul_one, mul_assoc _ Mᴴ M, hm, mul_one, exchangeAt_square]
  · have hu : M * exchangeAt i = exchangeAt i * siteHom (Fin d) (Cfg d L) X := by
      rw [he, ← mul_assoc, ← mul_assoc, exchangeAt_square, one_mul]
    rw [hu, ptrA_mul_siteHom, exchangeAt_trace, smul_mul_assoc, one_mul]

omit [NeZero d] in
lemma swap_row_unitary (l : List (Fin L)) :
    let M := monodromy (fun _ => (swapM : Two d)) l
    Mᴴ * M = 1 := by
  induction l with
  | nil => simp [monodromy]
  | cons i l ih =>
    rw [monodromy_cons]
    change (exchangeAt i * _)ᴴ * (exchangeAt i * _) = _
    rw [conjTranspose_mul, exchangeAt_star, ← mul_assoc, mul_assoc _ (exchangeAt i)
      (exchangeAt i), exchangeAt_square, mul_one]
    exact ih

end Periodic

namespace RationalSquare
open Periodic
variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    [NeZero d] [NeZero L]

theorem transfer_zero :
    ∃ U : ChainOp d L, Uᴴ * U = 1 ∧ Q.transfer L 0 = (d : ℂ)⁻¹ • U := by
  let i : Fin L := 0
  let l := segment (i+1) (L-1)
  let M := monodromy (fun _ => (swapM : Two d)) l
  have hf : i ∉ l := first_fresh i (Nat.sub_lt (NeZero.pos L) (by decide))
  have hh : ∀ A, Commute (siteHom (Fin d) (Cfg d L) (loc i A)) M :=
    monodromy_disjoint _ hf
  have hs := segment_start i (L-1)
  rw [Nat.sub_add_cancel (NeZero.pos L)] at hs
  have he : Q.transfer L 0 = ptrA (M * exchangeAt i) := by
    rw [transfer, Q.regular, ← trace_segment _ i, hs, monodromy_append, monodromy_cons,
      show monodromy (fun _ : Fin L => (swapM : Two d)) [] = 1 by simp [monodromy], mul_one]
    rfl
  rw [he]
  exact ⟨_, exchangeAt_unitary hh (swap_row_unitary l)⟩

theorem transfer_unit : IsUnit (Q.transfer L 0) := by
  obtain ⟨U, hu, he⟩ := Q.transfer_zero (L := L)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [he]
  refine ⟨⟨_, (d : ℂ) • Uᴴ, ?_, ?_⟩, rfl⟩
  · rw [smul_mul_assoc, mul_smul_comm, mul_eq_one_comm.mp hu, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  · rw [smul_mul_assoc, mul_smul_comm, hu, smul_smul, mul_inv_cancel₀ hd, one_smul]

end RationalSquare

end Kpz.Yangian
