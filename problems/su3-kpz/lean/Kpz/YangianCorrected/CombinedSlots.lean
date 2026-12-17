import Kpz.YangianCorrected.SlotLog
import Kpz.YangianCorrected.RegisterSeries

/-!
# Doublet sums compressed to the symmetric register
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


theorem reduce_tensor (U : Mat α) (V : Mat (Cfg 2 s)) :
    reduce α s (U ⊗ₖ V) = ((symJ 2 s)ᴴ * V * symJ 2 s) ⊗ₖ U := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [reduce,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,
    Fintype.sum_prod_type,kronecker_apply,inclusion,conjTranspose_apply,of_apply,
    apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  simp only [Finset.sum_mul]
  refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_
  ring

lemma sum_term (U : Mat α) (i k : Fin 2) :
    ∑ a : Fin s, auxHom α (Cfg 2 s) U * siteHom α _ (loc a (eu i k)) =
      U ⊗ₖ Gfull 2 s i k := by
  rw [← Finset.mul_sum,← map_sum,← tensor_product,Gfull]

lemma sum_slots (X : Block (Mat α)) (s : ℕ) :
    reduce α s (∑ a, (register α s).put a X) =
      ∑ i, ∑ k, symG (s:=s) i k ⊗ₖ X i k := by
  simp only [Slots.put,place,place_entries,flatten_entry]
  rw [Finset.sum_comm]
  simp only [sum_term,map_sum,reduce_tensor,Fintype.sum_prod_type]
  rfl

theorem combined_matrix (q : Triple (Mat α)) (s : ℕ) :
    (register α s).combined (reduce α s) q =
      symG (s:=s) (0:Fin 2) 0 ⊗ₖ q .h +
      symG (s:=s) (0:Fin 2) 1 ⊗ₖ (2*q .f) +
      (symG (s:=s) (1:Fin 2) 0 ⊗ₖ (2*q .e) +
      symG (s:=s) (1:Fin 2) 1 ⊗ₖ (-q .h)) := by
  rw [Slots.combined,sum_slots,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  rfl

end Kpz.Yangian.Corrected.Symmetric
