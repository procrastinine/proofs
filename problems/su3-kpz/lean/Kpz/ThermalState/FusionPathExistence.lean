import Kpz.ThermalState.FusionClassSum
import Kpz.ThermalState.FusionRectangleSum

/-!
# Existence of the highest vector on a rectangular path

The two signs in the transposition formula count the other entries
of the same row and the other entries of the same column. The sum
of the contents therefore gives the class eigenvalue.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

lemma rowCount (p : Fin (b*m)) :
    (∑ q : Fin (b*m), if p.divNat = q.divNat then (1:ℂ) else 0) = m := by
  rw [← Finset.sum_filter,Finset.sum_const,
    show (univ.filter fun q : Fin (b*m) => p.divNat = q.divNat) =
      rowSlots m p.divNat by ext; simp [mem_rowSlots,eq_comm],
    row_size,nsmul_eq_mul,mul_one]

lemma columnCount (p : Fin (b*m)) :
    (∑ q : Fin (b*m), if p.modNat = q.modNat then (1:ℂ) else 0) = b := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin b × Fin m ≃ Fin (b*m)),
    Fintype.sum_prod_type]
  have he (i : Fin b) (j : Fin m) : (finProdFinEquiv (i,j)).modNat = j :=
    congrArg (fun z : Fin b × Fin m => z.2) (finProdFinEquiv.symm_apply_apply (i,j))
  simp [he]

lemma class_value (hb : b ≤ d) :
    allSwaps d (b*m) (rowVector hb) =
      ((b:ℂ) * m * ((m:ℂ) - b + 1)) • rowVector hb := by
  rw [rowVector,allSwaps_rows,allSwaps_apply]
  simp only [inRows,map_sum]
  have h (p q : Fin (b*m)) := swap_formula hb p q
  unfold inRows at h
  simp only [h,← sum_smul,sum_add_distrib,sum_sub_distrib,rowCount,columnCount,
    Finset.sum_ite_eq,mem_univ,ite_true,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  congr 1
  ring

theorem rowVector_path (hb : b ≤ d) : OnPath (rowVector (m:=m) hb) := by
  refine (symmetric_inRows (columnWord hb)).onPath ?_
  have he := class_value (m:=m) hb
  rw [allSwaps_murphy,Nat.cast_mul] at he
  change (∑ p, murphy p (rowVector (m:=m) hb)) = (∑ p, pathContents b m p) • rowVector hb
  rw [sum_content]
  apply smul_right_injective _ (show (2:ℂ) ≠ 0 by norm_num)
  exact (eq_sub_of_add_eq he).trans (by
    dsimp only
    rw [smul_smul,← sub_smul]
    congr 1
    ring)

end Kpz.ThermalState.Fusion
