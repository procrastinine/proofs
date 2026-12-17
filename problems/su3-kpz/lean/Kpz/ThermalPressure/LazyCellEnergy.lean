import Kpz.ThermalPressure.LazyScalar
import Kpz.ThermalPressure.LazyOddRestore

/-!
# The tracial defect and the error at each step of a grouped sweep
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


def size (R : Gate α d) (X : Matrix α α ℂ) : ℝ := hn (defect R X) / Real.sqrt d

omit [Nonempty α] [NeZero d] in
lemma size_nonneg : 0 ≤ size R X :=
  div_nonneg (hn_nonneg _) (Real.sqrt_nonneg _)

omit [NeZero d] in
lemma size_factor (R : Gate α d) (X : Matrix α α ℂ) :
    normalizedHS (defect R X) = size R X / Real.sqrt (Fintype.card α) := by
  rw [size,normalizedHS,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.sqrt_mul
    (by positivity),div_div,mul_comm]

lemma size_formula (R : Gate α d) (X : Matrix α α ℂ) :
    size R X ^ 2 = hn (C R X - X)^2 + (hn X ^ 2 - hn (C R X)^2) := by
  have he := Quadratic.center_norm_sq (defect R X)
  have hc : Quadratic.center (defect R X) = auxHom α (Fin d) (C R X-X) := by
    rw [defect,Quadratic.center_apply,trR_sub,singleton_formula,auxHom_apply X,trR_kron_one]
  have hq : defect R X - Quadratic.center (defect R X) =
      vcj R.R X - Quadratic.center (vcj R.R X) := by
    rw [defect,map_sub,Quadratic.center_apply (auxHom _ _ _),auxHom_apply,trR_kron_one,
      vcj_apply,auxHom_apply,sub_sub_sub_cancel_right]
  rw [hq,hc,hn_auxHom,Fintype.card_fin,mul_pow,Real.sq_sqrt (by positivity)] at he
  have hi := Quadratic.singleton_square R X
  rw [size,div_pow,Real.sq_sqrt (by positivity),div_eq_iff (Nat.cast_ne_zero (R:=ℝ) |>.mpr (NeZero.ne d))]
  linarith only [hi,he]

lemma decreasing (R : Gate α d) (X : Matrix α α ℂ) :
    Antitone (fun j : ℕ => hn ((C R ^ j) X)) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [_root_.pow_succ',mul_apply_eq_comp]
  exact le_of_sq_le_sq (Quadratic.singleton_nonexpansive _ _) (hn_nonneg _)

lemma cell_size_sq (R : Gate α d) (m : ℕ) [NeZero m] (X : Matrix α α ℂ) :
    size (cellGate R m) X ^ 2 =
      hn ((C R ^ m) X - X)^2 + (hn X ^ 2 - hn ((C R ^ m) X)^2) := by
  rw [size_formula,singleton_power]

lemma period_error (R : Gate α d) (m : ℕ) [NeZero m] (X : Matrix α α ℂ) :
    hn ((C R ^ m) X - X) ≤ size (cellGate R m) X := by
  apply le_of_sq_le_sq _ size_nonneg
  rw [cell_size_sq]
  apply le_add_of_nonneg_right
  exact sub_nonneg.mpr (pow_le_pow_left₀ (hn_nonneg _) (by
    simpa only [pow_zero] using! decreasing R X (Nat.zero_le m)) _)

lemma step_loss (R : Gate α d) (m : ℕ) [NeZero m] (X : Matrix α α ℂ) (hj : j < m) :
    hn ((C R ^ j) X)^2 - hn (C R ((C R ^ j) X))^2 ≤ size (cellGate R m) X ^ 2 := by
  rw [cell_size_sq]
  refine le_add_of_nonneg_of_le (sq_nonneg _) (sub_le_sub ?_ ?_)
  · exact pow_le_pow_left₀ (hn_nonneg _) (by simpa only [pow_zero] using! decreasing R X (Nat.zero_le j)) _
  exact pow_le_pow_left₀ (hn_nonneg _) (by simpa only [_root_.pow_succ',mul_apply_eq_comp] using! decreasing R X (show j+1 ≤ m from hj)) _

end OddCell

end Kpz.ThermalPressure.HalfLine
