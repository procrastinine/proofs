import Kpz.ThermalRegister.CutBoxMargins

/-!
# Uniform comparison of local thermal pairings across finite cuts

Any geometric precision in the radius of support is attained once the
smaller box is at least a suitable multiple of that radius. The bound
is in the two thermal norms on the smaller cut. It is uniform over
registers with bounded endpoint terms, regardless of their dimension.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

variable [Nonempty α] (β : ℝ)

lemma rms_unit (n : ℕ) : T.rms β n 1 = 1 := by
  rw [rms,thermalNorm,conjTranspose_one,Matrix.one_mul,gibbs_one _ _ (T.centre_herm _),
    Complex.one_re,Real.sqrt_one]

lemma numerator_difference (n m : ℕ) (X : Joint α d (edges n+1))
    (Y : Joint α d (edges m+1)) :
    gibbs (T.centre n) β X - gibbs (T.centre m) β Y =
      gibbs (T.centre n) β (relative (T.centre n) (free η α (edges n)) β) *
        ((T.numerator β n X - T.numerator β m Y) -
          (T.numerator β n 1 - T.numerator β m 1) * gibbs (T.centre m) β Y) := by
  have he := T.numerator_scale β n
  rw [numerator_one] at he
  rw [numerator_one,numerator_one,numerator_eq,numerator_eq]
  linear_combination -(gibbs (T.centre n) β X - gibbs (T.centre m) β Y) * he

lemma box_comparison (η : Bond d) (β B : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {R : Gate α d} (T : Train η R), T.FixedEnds → T.B ≤ B →
      ∀ {r l m n : ℕ}, 1 ≤ l → r ≤ l → K*l ≤ m → m ≤ n →
        ∀ X Y : Joint α d (edges m+1), Middle m r X → Middle m r Y →
        ‖gibbs (T.centre n) β ((boxPad m n X)ᴴ * boxPad m n Y) -
          gibbs (T.centre m) β (Xᴴ * Y)‖ ≤
          C * (1/q)^l * T.rms β m X * T.rms β m Y := by
  obtain ⟨K,hK,C,hC,h⟩ := numerator_margins η β B hq
  have hf := freePrice_pos η β B
  refine ⟨K,hK,2 * freePrice η β B * C,by positivity,?_⟩
  intro α _ _ _ R T hT hB r l m n hl hr hm hn X Y hx hy
  have h₁ : Middle (d:=d) m r (1 : Joint α d (edges m+1)) := by
    intro _ _ _ _ _
    rw [Matrix.mul_one,Matrix.one_mul]
  have he := h T hT hB hl hr hm hn 1 1 h₁ h₁
  rw [conjTranspose_one,Matrix.one_mul,show boxPad (α:=α) (d:=d) m n 1 = 1 from pad_one,
    rms_unit,mul_one,mul_one] at he
  have hp : 0 < q := by linarith
  rw [← boxPad_star,← boxPad_mul hn,numerator_difference,norm_mul]
  refine (mul_le_mul ((norm_gibbs_le _ _ _ (T.centre_herm n)).trans
    (T.free_ratios β hB n).forward) (norm_sub_le _ _) (norm_nonneg _) hf.le).trans ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h T hT hB hl hr hm hn X Y hx hy)
    (mul_le_mul he (thermalNorm_pair _ _ _ _ (T.centre_herm m)) (norm_nonneg _)
      (by positivity))) hf.le).trans ?_
  exact le_of_eq (by unfold rms; ring)

end Train
end Kpz.ThermalTransport
