module

public import Quench.Potts.Marks.BoxFejer
public import Quench.Potts.Marks.SquareModes

/-!
# Shortening the exterior interval for averaged box measurements
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Matrix SpinTorus
variable {C : Type*} [Fintype C] [DecidableEq C]
    {n m j k t s : ℕ} {l : ℝ} {P : Bulk l} {S : RowSpectrum C n}
local notation "X" => (Fin n → C)
local notation "B" => SpinTorus.transfer C n (SpinTorus.scale P) (SpinTorus.bond l)

variable [Nonempty C] (D : Calibrated C P)
include D in
theorem base_bound (S : RowSpectrum C n) (a : X) :
    S.base P a ≤ growth C P n := by
  rw [S.base_growth D]
  exact mul_le_of_le_one_left (growth_pos D n).le ((S.line a).square_le_one _ D.ang D.acute)

variable [NeZero n] [NeZero m] {r : ℕ} [NeZero r]

omit [Nonempty C] in
theorem boxWeight_shorten (S : RowSpectrum C n) (Y : BoxMark C j) (a b : X)
    {t s u : ℕ} (hs : u ≤ s) :
    S.boxWeight P Y t s a b =
      S.base P a ^ (s-u) * S.boxWeight P Y t u a b := by
  simp only [boxWeight,← mul_assoc,← pow_add,Nat.sub_add_cancel hs]

include D in
theorem Orthonormal.line_shorten (ho : S.Orthonormal) (Y : BoxMark C j) (k : ℕ)
    {i : ℕ} (hi : j < i) (hr : j+i < r) (hm : r ≤ m) :
    Y.line P n k (Fin.ofNat m i) ≤ growth C P n ^ (m-r) * Y.line P n k (Fin.ofNat r i) := by
  have h₁ : (Fin.ofNat m i).val = i := Nat.mod_eq_of_lt (by omega)
  have h₂ : (Fin.ofNat r i).val = i := Nat.mod_eq_of_lt (by omega)
  rw [ho.box_line D Y k _ (by omega) (by omega),h₁,ho.box_line D Y k _ (by omega) (by omega),h₂,
    Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [S.boxWeight_shorten Y a b (u := r-i-(j+1)) (by omega),
    show m-i-(j+1)-(r-i-(j+1)) = m-r by omega,mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (S.base_nonneg _ _) (S.base_bound D _) _)
    (mul_nonneg (S.boxWeight_nonneg _ _ _ _ _ _) (S.boxPhase_nonneg _ _ _))

include D in
theorem Orthonormal.line_diagonal_lower (ho : S.Orthonormal)
    (Y : BoxMark C j) [NeZero k] (i : Fin m) (hi : j < i.val) (hm : j+i.val < m) (a : X) :
    S.boxWeight P Y (i.val-(j+1)) (m-i.val-(j+1)) a a ≤ Y.line P n k i := by
  rw [ho.box_line D _ _ _ hi hm]
  have hp (u v : X) := mul_nonneg (S.boxWeight_nonneg P Y
    (i.val-(j+1)) (m-i.val-(j+1)) u v) (S.boxPhase_nonneg k u v)
  apply le_trans _ (single_le_sum (s := univ) (fun u _ => sum_nonneg fun v _ => hp u v)
    (mem_univ a))
  simpa only [S.boxPhase_self,mul_one] using
    (single_le_sum (s := univ) (fun v _ => hp a v) (mem_univ a))

end Quench.Potts.RowSpectrum
