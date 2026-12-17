import Kpz.ThermalPressure.Depth
import Kpz.ThermalCurrent.VertexSpectrum

/-!
# Centred diagonal operators and their partial traces
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion
variable {N k m : ℕ} [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Rep G α} {J I : Type} [Fintype J] [Fintype I]
    {P : PairSpectrum A V J} {C : Coordinates J I} {w : ℂ} {i : RowIndex k}

omit [NeZero d] [Nonempty α] in
lemma ntr_ptr (X : Term α d) : ntr (ptrA X) = ntr X := by
  rw [ntr,ntr,trace_ptrA,Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

lemma invariant_ptr (X : Term α d)
    (h : ∀ a, Commute X (siteL A a + siteR V a)) :
    ptrA (centred X) = 0 := by
  have hc (a : Fin N) : ptrA X * V.T a = V.T a * ptrA X := by
    have hh : X * (auxHom α (Fin d) (A.T a) + siteHom α (Fin d) (V.T a)) =
        (auxHom α (Fin d) (A.T a) + siteHom α (Fin d) (V.T a)) * X := (h a).eq
    have he := congrArg ptrA hh
    rw [Matrix.mul_add,Matrix.add_mul,Rows.ptrA_add,Rows.ptrA_add,ptrA_aux_mul,
      ptrA_siteHom_mul,ptrA_mul_siteHom] at he
    exact add_left_cancel he
  obtain ⟨r,hr⟩ := V.irred _ hc
  have he : ntr X = r := by rw [←ntr_ptr,hr,ntr_smul,ntr_one,mul_one]
  have ho : ptrA (1:Term α d) = 1 := by
    simpa only [map_one] using (Gate.ptrA_siteHomG (α:=α) (1:One d))
  rw [centred,←ptrAL_apply,map_sub,map_smul,ptrAL_apply,ptrAL_apply,ho,hr,he,sub_self]

lemma diagonal_ptr (P : PairSpectrum A V J) (z : J → ℂ) :
    ptrA (centred (P.op z)) = 0 := invariant_ptr _ (P.op_inv z)

lemma diagonal_norm (P : PairSpectrum A V J) {z : J → ℂ}
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ j, ‖z j‖ ≤ B) :
    ‖centred (P.op z)‖ ≤ 2*B := by
  have ht : ‖ntr (P.op z)‖ ≤ B := by
    rw [op_trace]
    refine (norm_sum_le ..).trans (le_trans ?_
      (show ∑ j, B * rankWeight P j ≤ B by rw [←Finset.mul_sum,weights_sum,mul_one]))
    exact Finset.sum_le_sum fun j _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rankWeight_pos P j)]
      exact mul_le_mul_of_nonneg_right (h j) (rankWeight_pos P j).le
  rw [centred,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (Sparse.spectral_norm P hb h) ?_)
  rw [norm_smul,norm_one,mul_one]
  exact ht

omit [NeZero d] [Nonempty α] in
lemma diagonal_sub (P : PairSpectrum A V J) (z y : J → ℂ) :
    centred (P.op z) - centred (P.op y) = centred (P.op (z-y)) := by
  change centreMap _ _ (Sparse.spectralHom P z) - centreMap _ _ (Sparse.spectralHom P y) =
    centreMap _ _ (Sparse.spectralHom P (z-y))
  rw [map_sub,map_sub]

end Kpz.ThermalPressure
