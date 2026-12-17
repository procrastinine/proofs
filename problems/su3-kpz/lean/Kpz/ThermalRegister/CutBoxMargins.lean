import Kpz.ThermalRegister.CutBoxNumerator

/-!
# Comparing two volumes with a common central interval

Truncate the two Gibbs insertions to that interval. At both volumes
the approximate pairing then comes from the same pair of matrices on
the central interval. All remaining comparisons use free Gibbs states.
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

private lemma three_steps {a b c d : ℂ} {r t : ℝ} (ha : ‖a-b‖ ≤ r) (hb : ‖b-c‖ ≤ t)
    (hc : ‖d-c‖ ≤ r) : ‖a-d‖ ≤ r+t+r := by
  rw [show a-d = ((a-b)+(b-c))-(d-c) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

lemma numerator_windows (η : Bond d) (β B : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {R : Gate α d} (T : Train η R), T.FixedEnds → T.B ≤ B →
      ∀ {l m n : ℕ}, 1 ≤ l → K*l ≤ m → m ≤ n → ∀ X Y : Joint α d (edges l+1),
        ‖T.numerator β n (boxPad l n (Xᴴ * Y)) - T.numerator β m (boxPad l m (Xᴴ * Y))‖ ≤
          C * (1/q)^l * thermal η β X * thermal η β Y := by
  have hp : 0 < q := by linarith
  obtain ⟨K,hK,C,hC,h⟩ := free_windows η β hp
  have ht := tailPrice_pos η β B q hp
  have hu := truncPrice_pos η β B q hp
  have hc := one_pos.trans_le (one_le_correctionBound η (β/2))
  refine ⟨K,hK,2 * (tailPrice η β B q * correctionBound η (β/2)^8) +
      C * truncPrice η β B q,by positivity,?_⟩
  intro α _ _ _ R T hT hB l m n hl hm hn X Y
  have hlm : l ≤ m := (le_mul_of_one_le_left (Nat.zero_le l) hK).trans hm
  have he : thermal η β (Y * T.boxInsertion β l l) ≤ truncPrice η β B q * thermal η β Y :=
    (thermalNorm_right _ _ _ _ (free_herm η)).trans (mul_le_mul_of_nonneg_right
      (hT.box_truncated_norm β hB hq hl le_rfl) (thermal_nonneg _ _ _))
  have hx := thermal_nonneg η β X
  refine (three_steps (hT.numerator_local β hB hq hl (hlm.trans hn) X Y)
    ((h hl hm hn X _).trans (mul_le_mul_of_nonneg_left he (by positivity)))
    (hT.numerator_local β hB hq hl hlm X Y)).trans ?_
  exact le_of_eq (by ring)

lemma numerator_margins (η : Bond d) (β B : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {R : Gate α d} (T : Train η R), T.FixedEnds → T.B ≤ B →
      ∀ {r l m n : ℕ}, 1 ≤ l → r ≤ l → K*l ≤ m → m ≤ n →
        ∀ X Y : Joint α d (edges m+1), Middle m r X → Middle m r Y →
        ‖T.numerator β n (boxPad m n (Xᴴ * Y)) - T.numerator β m (Xᴴ * Y)‖ ≤
          C * (1/q)^l * T.rms β m X * T.rms β m Y := by
  have hp : 0 < q := by linarith
  obtain ⟨K,hK,C,hC,h⟩ := numerator_windows η β B hq
  have hc := one_pos.trans_le (one_le_correctionBound η (β/2))
  have hf := freeCost_pos η β B
  refine ⟨K,hK,C * (correctionBound η (β/2)^4 * freeCost η β B)^2,by positivity,?_⟩
  intro α _ _ _ R T hT hB r l m n hl hr hm hn X Y hx hy
  have hlm : l ≤ m := (le_mul_of_one_le_left (Nat.zero_le l) hK).trans hm
  obtain ⟨U,_,rfl⟩ := hx.compress hr hlm
  obtain ⟨V,_,rfl⟩ := hy.compress hr hlm
  have he (Z : Joint α d (edges l+1)) :
      thermal η β Z ≤ correctionBound η (β/2)^4 *
        (freeCost η β B * T.rms β m (boxPad l m Z)) :=
    (thermal_pad_rev η β (boxFits hlm) Z).trans
      (mul_le_mul_of_nonneg_left (T.rms_to_thermal β hB m _) (by positivity))
  rw [← boxPad_star,← boxPad_mul hlm,boxPad_nested hlm hn]
  have hu := T.rms_nonneg β m (boxPad l m U)
  refine (h T hT hB hl hm hn U V).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (he U)
    (by positivity)) (he V) (thermal_nonneg _ _ _) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

end Train
end Kpz.ThermalTransport
