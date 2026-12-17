import Kpz.ThermalRegister.TraceCost
import Kpz.ThermalRegister.TraceStack

/-!
# A linear bound in an arbitrary finite box

For short sweeps we use the exponential estimate. For longer sweeps
the elementary norm bound suffices. This avoids a smallness hypothesis
on the gate, the volume or the total commutator error.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {d : ℕ} [NeZero d]

def rowLoss (d n : ℕ) (ε : ℝ) := (n : ℝ) * FreshGate.loss (Fin d × Fin d) ε

lemma rowLoss_nonneg (d n : ℕ) {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ rowLoss d n ε :=
  mul_nonneg (Nat.cast_nonneg _) (FreshGate.loss_nonneg _ he)

lemma short_row (d n : ℕ) {b c ε : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ ε) (hs : rowLoss d n ε ≤ 1) :
    let L := EntryControl.factor d ε ^ n
    b * c * L + (L-1) ≤ (b+1) * Real.exp 1 * (c + rowLoss d n ε) := by
  let a := FreshGate.loss (Fin d × Fin d) ε
  let x := rowLoss d n ε
  let L := EntryControl.factor d ε ^ n
  have hm : L ≤ Real.exp x := by
    change (1+a)^n ≤ Real.exp ((n:ℝ)*a)
    rw [Real.exp_nat_mul,add_comm]
    exact pow_le_pow_left₀ (add_nonneg (FreshGate.loss_nonneg _ he) zero_le_one)
      (Real.add_one_le_exp _) _
  have hx : 0 ≤ x := rowLoss_nonneg _ _ he
  have h₁ : L ≤ Real.exp 1 := hm.trans (Real.exp_le_exp.mpr hs)
  have h₂ : L - 1 ≤ Real.exp 1 * x :=
    (sub_le_sub hm le_rfl).trans (exp_loss hx hs)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hb hc)) h₂).trans ?_
  change b * c * Real.exp 1 + Real.exp 1 * x ≤ (b+1) * Real.exp 1 * (c+x)
  have h₃ := Real.exp_pos 1
  nlinarith only [mul_nonneg (mul_nonneg hb h₃.le) hx,mul_nonneg h₃.le hc]

variable (η : Bond d) (β B : ℝ)

def rowCost :=
  (biasCost η β B + 1) * Real.exp 1 * splitCost η β B ^ 2 +
    (pullCap η β B + splitCost η β B ^ 2)

lemma rowCost_nonneg : 0 ≤ rowCost η β B := by
  have hb := biasCost_nonneg η β B
  have hp := pullCap_nonneg η β B
  unfold rowCost
  positivity

end Kpz.ThermalTransport.Auxiliary

namespace Kpz.ThermalTransport.Train

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    (T : Train η R) (W : Train η S) (β : ℝ) (b : Bool)
    {D : ℝ} {F : Gate (α × γ) d} {Z : Train η F}

theorem trace_linear (hT : T.B ≤ D) (hW : W.B ≤ D) (hZ : Z.B ≤ D)
    (hz : T.paired W b (edges n) (n+2) = Z.centre n)
    (hc : EntryControl R ε) (he : 0 ≤ ε)
    (A : Joint γ d (edges n+1)) (B : Joint (α × γ) d (edges n+1)) (hb : Half (!b) (n+2) B) :
    ‖gibbs (Z.centre n) β (Bᴴ * insertSide R b (n+2) A) -
      gibbs (W.centre n) β ((meanTest B)ᴴ * A)‖ ≤
      rowCost η β D * (T.B + rowLoss d (edges n+1) ε) *
        Z.rms β n B * W.rms β n A := by
  have ha := W.rms_nonneg β n A
  have hp := Z.rms_nonneg β n B
  have ht := (T.local_term n b).nonneg
  have hl := rowLoss_nonneg d (edges n+1) he
  have hi := biasCost_nonneg η β D
  have hu := pullCap_nonneg η β D
  by_cases hs : rowLoss d (edges n+1) ε ≤ 1
  · refine (T.trace_opposite W β b hT hW hZ hz hc he A B hb).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp) ha
    refine (mul_le_mul_of_nonneg_right (short_row d _ hi ht he hs) (sq_nonneg _)).trans ?_
    rw [mul_right_comm _ (T.B + _)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (add_nonneg hu (sq_nonneg _))) (add_nonneg ht hl)
  · have hu₁ := (T.insert_bound W β b hz A).trans
      (mul_le_mul_of_nonneg_right (pullPrice_le β hT hW) ha)
    have hu₂ := W.meanTest_rms β hW hZ B
    refine (norm_sub_le _ _).trans ((add_le_add
      ((Z.rms_pair _ _ _ _).trans (mul_le_mul_of_nonneg_left hu₁ hp))
      ((W.rms_pair _ _ _ _).trans (mul_le_mul_of_nonneg_right hu₂ ha))).trans ?_)
    rw [← mul_assoc (Z.rms _ _ _),mul_comm (Z.rms _ _ _),← add_mul,← add_mul]
    have hr : pullCap η β D + splitCost η β D ^ 2 ≤ rowCost η β D :=
      le_add_of_nonneg_left (by positivity)
    have ho : 1 ≤ T.B + rowLoss d (edges n+1) ε :=
      (le_of_not_ge hs).trans (le_add_of_nonneg_left ht)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hr.trans (le_mul_of_one_le_right (rowCost_nonneg _ _ _) ho)) hp) ha

end Kpz.ThermalTransport.Train
