import Kpz.ThermalPressure.LazyOddTwo

/-!
# An estimate for approximate two-step periodicity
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
lemma dual (X Y W : Matrix α α ℂ) : pair W (Y-X) =
    pair (M*W) (M*Y-X*M) + pair (M*W*Mᴴ-W) X := by
  rw [pair_sub,pair_sub,pair_sub_left]
  simp only [pair,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Mᴴ M,h.unit,Matrix.one_mul,trace_mul_comm M]
  simp only [Matrix.mul_assoc,sub_add_sub_cancel]

omit [Nonempty α] in
lemma upper_dual (W : Matrix α α ℂ) (he : hn (M*Y-X*M) ≤ ε)
    (ht : hn (M*W*Mᴴ-W) ≤ 234*ε) (hx : hn X ≤ D) :
    pair W (Y-X) ≤ hn W * ε + 234*ε*D := by
  rw [h.dual,pair_sub_left]
  have hq := pair_le (M*W*Mᴴ-W) X
  rw [pair_sub_left] at hq
  have h₁ := pair_le (M*W) (M*Y-X*M)
  rw [h.left] at h₁
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left he (hn_nonneg _)))
    (hq.trans (mul_le_mul ht hx (hn_nonneg _) ((hn_nonneg _).trans ht)))

/-- Only the real part and the anticommutator of the gate are used.
A one-step change need not be small at a near reversal, so the estimate
compares steps zero and two. -/
theorem restore (hx : hn (adM B X) ≤ ε) (hy : hn (adM B Y) ≤ ε)
    (hz : hn (adM B Z) ≤ ε) (he : hn (M*Y-X*M) ≤ ε) (hf : hn (M*Z-Y*M) ≤ ε)
    (hX : hn X ≤ D) (hY : hn Y ≤ D) (hZ : hn Z ≤ D) :
    hn (Z-X)^2 ≤ 472*ε*D := by
  have ht := h.two_right hx hy he hf
  have hk : hn (B*(Z-X)) ≤ 118*ε := by
    rw [show B*(Z-X) = (Z-X)*B+(adM B Z-adM B X) by
      rw [← map_sub,adM_apply'']; abel]
    exact (hn_add_le _ _).trans ((add_le_add ht
      ((sub_hn _ _).trans (add_le_add hz hx))).trans (by linarith))
  have hw := (h.twist _).trans ((add_le_add hk ht).trans (by
    linarith : 118*ε+116*ε ≤ 234*ε))
  have h₁ := h.upper_dual (Z-X) he hw hX
  have h₂ := h.upper_dual (Z-X) hf hw hY
  have hr := add_le_add h₂ h₁
  rw [← pair_add,sub_add_sub_cancel,pair_self] at hr
  have ha := (sub_hn _ _).trans (add_le_add hZ hX)
  linarith only [hr,mul_le_mul_of_nonneg_right ha ((hn_nonneg _).trans he)]

end Shape

end OddCell

end Kpz.ThermalPressure.HalfLine

