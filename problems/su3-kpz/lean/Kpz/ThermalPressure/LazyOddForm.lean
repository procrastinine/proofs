import Kpz.Profile.ScatterGapForms

/-!
# The two identities of the split gate that control cell powers
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

/-- In a split rectangle, B is the total linear coefficient divided
by the square root of the scalar denominator. -/
structure Shape (M B : Matrix α α ℂ) : Prop where
  unit : Mᴴ*M = 1
  herm : Bᴴ = B
  norm : ‖B‖ ≤ 4
  even : ∃ a : ℝ, 2 ≤ a ∧ M+Mᴴ = (a:ℂ) • 1 - B*B
  odd : ∃ z : ℂ, ‖z‖ ≤ 4 ∧ M*B+B*M = B*(M+Mᴴ) + z • (B*B)

namespace Shape

variable (h : Shape M B)

include h

section
omit [Nonempty α]

lemma left (X : Matrix α α ℂ) : hn (M*X) = hn X := by
  simpa only [conjTranspose_conjTranspose] using hn_mul_unitary_left (N:=X)
    (R:=Mᴴ) (by rw [conjTranspose_conjTranspose,h.unit])

lemma right (X : Matrix α α ℂ) : hn (X*M) = hn X :=
  hn_mul_unitary_right (mul_eq_one_comm.mp h.unit)

lemma right_adj (X : Matrix α α ℂ) : hn (X*Mᴴ) = hn X :=
  hn_mul_unitary_right (by rw [conjTranspose_conjTranspose,h.unit])

lemma left_adj (X : Matrix α α ℂ) : hn (Mᴴ*X) = hn X :=
  hn_mul_unitary_left (mul_eq_one_comm.mp h.unit)

end

lemma size (X : Matrix α α ℂ) : hn (B*X) ≤ 4*hn X :=
  (left_hn B X).trans (mul_le_mul_of_nonneg_right h.norm (hn_nonneg X))

lemma size' (X : Matrix α α ℂ) : hn (X*B) ≤ 4*hn X :=
  (right_hn X B).trans ((mul_le_mul_of_nonneg_left h.norm (hn_nonneg X)).trans_eq (mul_comm _ _))

omit [Nonempty α] in
lemma shift_gram : ∃ a : ℝ, 0 ≤ a ∧ (1-M)ᴴ*(1-M) = B*B - (a:ℂ) • 1 := by
  obtain ⟨a,ha,he⟩ := h.even
  refine ⟨a-2,sub_nonneg.mpr ha,?_⟩
  ·
    rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,h.unit,Complex.ofReal_sub,Complex.ofReal_ofNat,sub_smul,
      two_smul]
    rw [show B*B = (a:ℂ) • (1:Matrix α α ℂ) - (M+Mᴴ) by rw [he,sub_sub_cancel]]
    abel

omit [Nonempty α] in
lemma shift (X : Matrix α α ℂ) : hn ((1-M)*X) ≤ hn (B*X) := by
  obtain ⟨a,ha,hh⟩ := h.shift_gram
  apply le_of_sq_le_sq _ (hn_nonneg _)
  have gram (Y : Matrix α α ℂ) : hn (Y*X)^2 = pair X ((Yᴴ * Y) * X) := by
    rw [hn_sq,conjTranspose_mul,pair,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [gram,gram B,h.herm,hh,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,pair_sub,
    pair_smul,pair_self]
  exact sub_le_self _ (mul_nonneg ha (sq_nonneg _))

end Shape

end OddCell

end Kpz.ThermalPressure.HalfLine

