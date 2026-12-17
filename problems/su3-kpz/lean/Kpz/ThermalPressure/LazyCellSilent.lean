import Kpz.ThermalPressure.LazyCellStep
import Kpz.ThermalCells.CellRotations

/-!
# Conserved means along an exact periodic orbit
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


open Kpz.ThermalCurrent.Reach Kpz.ThermalTransport

omit [Nonempty α] in
lemma size_silent : size R X = 0 ↔ X ∈ silent R := by
  rw [size,div_eq_zero_iff]
  have h : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))).ne'
  rw [or_iff_left h]
  change _ ↔ Commute (auxHom α (Fin d) X) R.R
  constructor
  · intro he
    have h' := congrArg (R.R * ·) (hn_eq_zero he)
    rw [defect,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,R.unit_right,
      Matrix.one_mul,Matrix.mul_zero] at h'
    exact sub_eq_zero.mp h'
  intro he
  rw [defect,Matrix.mul_assoc,he.eq,← Matrix.mul_assoc,R.unit_left,one_mul,sub_self]
  simp [hn]

omit [NeZero d] [Nonempty α] in
lemma trace_through {Y Z : PairM α (Fin d)} (B : PairM α (Fin d))
    (hB : Commute R.R B) (he : R.R * Y = Z * R.R) : trace (B * Y) = trace (B * Z) := by
  calc
    _ = trace ((R.R * (B * Y)) * R.Rᴴ) := by
      rw [trace_mul_comm _ R.Rᴴ,← Matrix.mul_assoc,R.unit_left,one_mul]
    _ = _ := by
      rw [← Matrix.mul_assoc,hB.eq,Matrix.mul_assoc B R.R,he,
        Matrix.mul_assoc,Matrix.mul_assoc,R.unit_right,mul_one]

omit [Nonempty α] in
lemma trace_carried {A : Matrix α α ℂ} {P : One d}
    (hB : Commute R.R (auxHom α (Fin d) A + siteHom α (Fin d) P))
    (he : R.R * auxHom α (Fin d) Y = auxHom α (Fin d) X * R.R) :
    trace (A * Yᴴ) = trace (A * Xᴴ) := by
  have ht : R.R * auxHom α (Fin d) Yᴴ = auxHom α (Fin d) Xᴴ * R.R := by
    have h' := congrArg Matrix.conjTranspose he
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom,conjTranspose_auxHom] at h'
    calc
      _ = R.R * (auxHom α (Fin d) Yᴴ * R.Rᴴ) * R.R := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,R.unit_left,mul_one]
      _ = _ := by rw [h',← Matrix.mul_assoc,R.unit_right,one_mul]
  have hdim : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hh := trace_through 1 (Commute.one_right _) ht
  rw [one_mul,one_mul,auxHom_apply,auxHom_apply,trace_kronecker,trace_kronecker,
    trace_one,Fintype.card_fin] at hh
  have hc := mul_right_cancel₀ hdim hh
  have h := trace_through _ hB ht
  simp only [Matrix.add_mul,trace_add,auxHom_apply,siteHom_apply,
    ← mul_kronecker_mul,one_mul,mul_one,trace_kronecker,trace_one,Fintype.card_fin,hc] at h
  exact mul_right_cancel₀ hdim (add_right_cancel h)

lemma trace_orbit [NeZero m] {A : Matrix α α ℂ} {P : One d}
    (hB : Commute R.R (auxHom α (Fin d) A + siteHom α (Fin d) P))
    (hh : size (cellGate R m) X = 0) (hj : j ≤ m) :
    trace (A * ((C R ^ j) X)ᴴ) = trace (A * Xᴴ) := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    have h := step_error R m X (show j < m from hj)
    rw [hh,mul_zero] at h
    exact (trace_carried hB (sub_eq_zero.mp
      (hn_eq_zero (le_antisymm h (hn_nonneg _))))).trans (ih (Nat.le_of_succ_le hj))


end OddCell

end Kpz.ThermalPressure.HalfLine

