import Kpz.ThermalPressure.LazyOddForm

/-!
# Transport of the anticommutator by an almost conserved register
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

namespace Shape

variable (h : Shape M B)

include h

omit [Nonempty α] in
lemma mirror (X : Matrix α α ℂ) : hn (X*(1-M)) ≤ hn (X*B) := by
  have he : hn ((1-M)ᴴ*Xᴴ) = hn ((1-M)*Xᴴ) := by
    rw [← h.left ((1-M)ᴴ*Xᴴ),← Matrix.mul_assoc,conjTranspose_sub,conjTranspose_one,
      Matrix.mul_sub,Matrix.mul_one,mul_eq_one_comm.mp h.unit,← neg_sub,Matrix.neg_mul,hn_neg]
  rw [← hn_adjoint (X*(1-M)),conjTranspose_mul,he,← hn_adjoint (X*B),conjTranspose_mul,h.herm]
  exact h.shift Xᴴ

lemma twist (X : Matrix α α ℂ) : hn (M*X*Mᴴ-X) ≤ hn (B*X)+hn (X*B) := by
  rw [← h.right (M*X*Mᴴ-X),Matrix.sub_mul,Matrix.mul_assoc _ Mᴴ M,h.unit,Matrix.mul_one]
  rw [show M*X-X*M = X*(1-M) - (1-M)*X by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]; abel]
  rw [add_comm (hn (B*X))]
  exact (sub_hn _ _).trans (add_le_add (h.mirror X) (h.shift X))

lemma square {X : Matrix α α ℂ} (hx : hn (adM B X) ≤ ε) :
    hn (adM (B*B) X) ≤ 8*ε := by
  have eq : adM (B*B) X = B * adM B X + adM B X * B := by
    simp only [adM_apply'',Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [eq]
  exact (hn_add_le _ _).trans ((add_le_add (h.size _) (h.size' _)).trans (by linarith))

lemma even_ad {X : Matrix α α ℂ} (hx : hn (adM B X) ≤ ε) :
    hn (adM (M+Mᴴ) X) ≤ 8*ε := by
  obtain ⟨a,_,he⟩ := h.even
  have hf : adM (M+Mᴴ) X = -adM (B*B) X := by
    rw [he,adM_apply'',adM_apply'',Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [hf,hn_neg]
  exact h.square hx

lemma shift_ad {X : Matrix α α ℂ} (hx : hn (adM B X) ≤ ε) :
    hn (adM (M*B+B*M) X) ≤ 66*ε := by
  obtain ⟨z,hz,he⟩ := h.odd
  have hf : adM (M*B+B*M) X =
      B * adM (M+Mᴴ) X + (adM B X * M + adM B X * Mᴴ) + z • adM (B*B) X := by
    rw [he]
    simp only [adM_apply'',Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    abel
  rw [hf]
  have h₁ := (h.size _).trans (mul_le_mul_of_nonneg_left (h.even_ad hx) (by norm_num))
  have h₂ := hn_add_le (adM B X * M) (adM B X * Mᴴ)
  rw [h.right,h.right_adj] at h₂
  have h₃ : hn (z • adM (B*B) X) ≤ 4*(8*ε) := by
    rw [hn_smul]
    exact mul_le_mul hz (h.square hx) (hn_nonneg _) (by norm_num)
  exact (hn_add_le _ _).trans ((add_le_add ((hn_add_le _ _).trans (add_le_add h₁ h₂))
    h₃).trans (by linarith))

omit [Nonempty α] in
lemma even_commute : Commute B (M+Mᴴ) := by
  obtain ⟨a,_,he⟩ := h.even
  rw [he]
  exact ((Commute.one_right _).smul_right _).sub_right ((Commute.refl _).mul_right (.refl _))

omit [Nonempty α] in
lemma adjoint : Shape Mᴴ B := by
  have hh : Mᴴ + Mᴴᴴ = M+Mᴴ := by rw [conjTranspose_conjTranspose,add_comm]
  refine ⟨by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp h.unit],h.herm,h.norm,?_,?_⟩
  · rw [hh]; exact h.even
  obtain ⟨z,hz,he⟩ := h.odd
  refine ⟨star z,by simpa using hz,?_⟩
  have hq := congrArg Matrix.conjTranspose he
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,h.herm,
    conjTranspose_add,conjTranspose_mul,conjTranspose_add,hh,h.herm,
    conjTranspose_smul,conjTranspose_mul,h.herm,← h.even_commute.eq] at hq
  rw [hh,add_comm (Mᴴ*B)]
  exact hq

end Shape

end OddCell

end Kpz.ThermalPressure.HalfLine

