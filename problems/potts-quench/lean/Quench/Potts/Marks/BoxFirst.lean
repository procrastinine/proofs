module

public import Quench.Potts.Marks.BoxDiagonal
public import Quench.Potts.Marks.SquareModes

/-!
# A single local measurement in the eigenbasis of the row transfer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open Matrix Heat
variable {C : Type*} [Fintype C] [DecidableEq C]
  {j n m : ℕ} [NeZero n] [NeZero m] {l : ℝ} {P : Bulk l}
  (Y : BoxMark C j)
local notation "B" => transfer C n (scale P) (bond l)

theorem first_trace (P : Bulk l) (hm : 2*(j+1) ≤ m) :
    Y.first P n m =
      trace (Y.matrix P 0 * transfer C n (scale P) (bond l) ^ (m-(j+1))) := by
  have h := Local.insert_trace (transfer C n (scale P) (bond l))
    (Y.view (0:Fin n)) (fun _ => 1) (Nat.lt_succ_self j)
    (show j+(j+1)<m by omega)
  rw [Nat.sub_self,pow_zero,mul_one,Local.insert_const,one_smul,← pow_add,
    Nat.add_sub_of_le (show j+1 ≤ m-(j+1) by omega)] at h
  rw [matrix,h]
  simp only [first,Y.atSite_segment,Fin.val_zero,weight,mul_one]

variable [Nonempty C] (D : Calibrated C P) {S : RowSpectrum C n} (ho : S.Orthonormal)
include D ho

theorem first_expansion (hm : 2*(j+1) ≤ m) :
    Y.first P n m = (∑ i, Y.diagonal P S i *
      (S.line i).square (ringVacuum C n) l ^ (m-(j+1))) * growth C P n ^ m := by
  have ht (A : Matrix (Fin n → C) (Fin n → C) ℝ) :
      ((trace A : ℝ):ℂ) = trace (A.map Complex.ofRealHom) := by simp [Matrix.trace]
  rw [first_trace Y P hm]
  apply Complex.ofReal_injective
  rw [ht,Matrix.map_mul,Matrix.map_pow,ho.trace_eq,Finset.sum_mul,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : (B).map Complex.ofReal *ᵥ (S.line i).v =
      (S.base P i : ℂ) • (S.line i).v := transfer_bare D _
  erw [← Matrix.mulVec_mulVec,power_eigen he,Matrix.mulVec_smul,dotProduct_smul]
  change (S.base P i:ℂ)^(m-(j+1)) * (S.boxEntry P Y i i) = _
  rw [Y.diagonal_entry D,S.base_growth D]
  have h : growth C P n ^ m = growth C P n ^ (j+1) * growth C P n ^ (m-(j+1)) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [h]
  push_cast
  rw [mul_pow]
  ring

theorem mean_expansion (hm : 2*(j+1) ≤ m) :
    Y.mean P n m = (∑ i, Y.diagonal P S i *
      (S.line i).square (ringVacuum C n) l ^ (m-(j+1))) / S.squareSize l m := by
  rw [mean,Y.first_expansion D ho hm,← S.squareSize_mul D,
    mul_div_mul_right _ _ (pow_pos (growth_pos D _) _).ne']

end Quench.Potts.SpinTorus.BoxMark
