import Kpz.ThermalPressure.LazyOddStep

/-!
# Two successive cell transmissions nearly restore the input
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
lemma reverse_error (X Y : Matrix α α ℂ) :
    hn (Mᴴ*X - Y*Mᴴ) = hn (M*Y - X*M) := by
  rw [← h.left (Mᴴ*X - Y*Mᴴ),← h.right (M*(Mᴴ*X-Y*Mᴴ)),Matrix.mul_sub,
    ← Matrix.mul_assoc M Mᴴ,mul_eq_one_comm.mp h.unit,Matrix.one_mul,Matrix.sub_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,h.unit,Matrix.mul_one,← neg_sub,hn_neg]

lemma moved (hx : hn (adM B X) ≤ ε) (hy : hn (adM B Y) ≤ ε)
    (he : hn (M*Y - X*M) ≤ ε) : hn ((Y-X)*(M*B+B*M)) ≤ 76*ε := by
  let E := M*Y-X*M
  have eq : (Y-X)*(M*B+B*M) =
      -adM (M*B+B*M) Y + (M * adM B Y + adM B X * M) + (E*B+B*E) := by
    simp only [E,adM_apply'',Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_assoc]
    abel
  rw [eq]
  have h₁ := h.shift_ad hy
  have h₂ := hn_add_le (M * adM B Y) (adM B X * M)
  rw [h.left,h.right] at h₂
  have h₃ := (hn_add_le (E*B) (B*E)).trans (add_le_add (h.size' _) (h.size _))
  have h₄ := hn_add_le (-adM (M*B+B*M) Y) (M * adM B Y + adM B X * M)
  rw [hn_neg] at h₄
  change hn E ≤ ε at he
  exact (hn_add_le _ _).trans ((add_le_add h₄ h₃).trans (by linarith))

lemma step_both (hx : hn (adM B X) ≤ ε) (hy : hn (adM B Y) ≤ ε)
    (he : hn (M*Y - X*M) ≤ ε) : hn ((Y-X)*(M+Mᴴ)*B) ≤ 76*ε := by
  have h₁ := h.moved hx hy he
  have h₂ := h.adjoint.moved hy hx (by rwa [h.reverse_error])
  rw [← neg_sub Y X,Matrix.neg_mul,hn_neg] at h₂
  have id : (Y-X)*(M*B+B*M) + (Y-X)*(Mᴴ*B+B*Mᴴ) =
      (2:ℂ) • ((Y-X)*(M+Mᴴ)*B) := by
    rw [← Matrix.mul_add,show M*B+B*M+(Mᴴ*B+B*Mᴴ) =
      (M+Mᴴ)*B+B*(M+Mᴴ) by rw [Matrix.add_mul,Matrix.mul_add]; abel,
      h.even_commute.eq,Matrix.mul_add,← Matrix.mul_assoc,two_smul]
  have ht := (hn_add_le _ _).trans (add_le_add h₁ h₂)
  rw [id,hn_smul,Complex.norm_ofNat] at ht
  linarith

lemma two_right (hx : hn (adM B X) ≤ ε) (hy : hn (adM B Y) ≤ ε)
    (he : hn (M*Y - X*M) ≤ ε) (hf : hn (M*Z-Y*M) ≤ ε) :
    hn ((Z-X)*B) ≤ 116*ε := by
  have h₀ := h.step_both hx hy he
  let E := M*Z-Y*M
  let D := Mᴴ*X-Y*Mᴴ
  have eq : M*((Z-X)*B) = (Y-X)*(M+Mᴴ)*B + ((D+E) - adM (M+Mᴴ) X)*B := by
    simp only [D,E,adM_apply'',Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  have hD : hn D ≤ ε := by rwa [show D = _ from rfl,h.reverse_error]
  have hE : hn E ≤ ε := hf
  have h₁ := (h.size' _).trans (mul_le_mul_of_nonneg_left ((sub_hn _ _).trans
    (add_le_add ((hn_add_le _ _).trans (add_le_add hD hE)) (h.even_ad hx))) (by norm_num))
  rw [← h.left ((Z-X)*B),eq]
  exact (hn_add_le _ _).trans ((add_le_add h₀ h₁).trans (by linarith))

end Shape

end OddCell

end Kpz.ThermalPressure.HalfLine

