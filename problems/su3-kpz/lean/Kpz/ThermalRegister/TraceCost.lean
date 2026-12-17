import Kpz.ThermalRegister.TracePair
import Kpz.ThermalRegister.CutPower
import Kpz.ThermalRegister.CutPreserve

/-!
# Costs uniform over a family of insertions

An upper bound on the sum of endpoint norms suffices. None of the
constants depend on the number of registers.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {d : ℕ} [NeZero d] (η : Bond d) (β : ℝ) {A B D : ℝ}

lemma remoteCost_mono (ha : A ≤ B) (hd : D ≤ B) :
    remoteCost η β A D ≤ remoteCost η β B B := by
  have hl : layerCost η β D ≤ layerCost η β B := by unfold layerCost; gcongr
  have hp : 0 ≤ layerCost η β B := le_max_of_le_left (by positivity)
  have hq : 0 ≤ layerCost η β D := le_max_of_le_left (by positivity)
  unfold remoteCost rapidCost
  gcongr

def pullCap (B : ℝ) :=
  Real.sqrt ((2 * remoteCost η (-(β/2)) B B)^2 * (2 * remoteCost η (-β) B B))

lemma pullCap_nonneg (B : ℝ) : 0 ≤ pullCap η β B := Real.sqrt_nonneg _

end Kpz.ThermalTransport.Auxiliary

namespace Kpz.ThermalTransport.Train

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] {η : Bond d} {T : Train η R} {W : Train η S} {B : ℝ}

lemma pullPrice_le (β : ℝ) (hT : T.B ≤ B) (hW : W.B ≤ B) :
    T.pullPrice W β ≤ pullCap η β B := by
  have ha := remoteCost_pos η (-(β/2)) T.B W.B
  have hb := remoteCost_pos η (-β) T.B W.B
  unfold pullPrice pullCap
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (remoteCost_mono _ _ hT hW) (by norm_num)) _)
    (mul_le_mul_of_nonneg_left (remoteCost_mono _ _ hT hW) (by norm_num))
    (by positivity) (sq_nonneg _)

end Kpz.ThermalTransport.Train
