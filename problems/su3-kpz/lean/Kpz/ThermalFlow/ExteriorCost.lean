import Kpz.ThermalFlow.FreeEstimate
import Kpz.ThermalFlow.CellMean

/-!
# The cost of the free-interval estimate

The two factors of inverse register size come from the endpoint
perturbation and the mean estimate respectively. The dependence
on the left length is cubic and on the number of rows quadratic.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


open Sparse

variable {e m l p : ℕ} {F : Fin N → One e} {q : One e} {D B δ s b : ℝ}

def exteriorCost (V : Rep G (Fin d)) (m : ℕ) (F : Fin N → One e) (q : One e)
    (D B δ : ℝ) : ℝ :=
  meanLoss V m (Real.pi * B / δ) (pairFlowCost V B / δ) * (2*D*‖q‖) +
    (Turn.cost V * m * (Real.pi / δ)) * (4*D*(2*‖F‖)*(2*‖q‖))

lemma exteriorCost_nonneg (V : Rep G (Fin d)) (m : ℕ) (F : Fin N → One e)
    (q : One e) (hD : 0 ≤ D) (hB : 0 ≤ B) (hδ : 0 < δ) :
    0 ≤ exteriorCost V m F q D B δ := by
  have hv := Turn.cost_nonneg V
  have hp := pairFlowCost_nonneg V hB
  unfold exteriorCost meanLoss
  positivity

set_option maxHeartbeats 800000 in
lemma rate (V : Rep G (Fin d)) (m l p : ℕ) (F : Fin N → One e) (q : One e)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hs : 0 < s) (hl : 1 ≤ l)
    (hb : 0 ≤ b) (hb' : b ≤ D/s) :
    (p*meanLoss V (m*l) (Real.pi*B/(δ*s)) (pairFlowCost V B/(δ*s))) *
      (2*(p*b)*(‖q‖*l)) + (p*(Turn.cost V * (↑(m*l:ℕ):ℝ) * (Real.pi / (δ*s)))) *
      (4*(p*b)*entryCost F l*(2*(‖q‖*l))) ≤
    exteriorCost V m F q D B δ * (p:ℝ)^2 * (l:ℝ)^3 / s^2 := by
  have hv := Turn.cost_nonneg V
  have hp := pairFlowCost_nonneg V hB
  have hl' : (l:ℝ) ≤ (l:ℝ)^2 := le_self_pow₀ (by exact_mod_cast hl) (by decide)
  have hμ : meanLoss V (m*l) (Real.pi*B/(δ*s)) (pairFlowCost V B/(δ*s)) ≤
      meanLoss V m (Real.pi*B/δ) (pairFlowCost V B/δ) * (l:ℝ)^2 / s := by
    unfold meanLoss
    rw [Nat.cast_mul]
    refine (add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg m))
          (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ Real.pi*B/(δ*s)))
      le_rfl).trans_eq ?_
    ring
  unfold entryCost
  have hμ' := meanLoss_nonneg V (m*l) (by positivity : 0 ≤ Real.pi*B/(δ*s))
    (by positivity : 0 ≤ pairFlowCost V B/(δ*s))
  calc
    _ ≤ (p*(meanLoss V m (Real.pi*B/δ) (pairFlowCost V B/δ) * (l:ℝ)^2 / s)) *
        (2*(p*(D/s))*(‖q‖*l)) + (p*(Turn.cost V * (↑(m*l:ℕ):ℝ) * (Real.pi / (δ*s)))) *
        (4*(p*(D/s))*(2*‖F‖*l)*(2*(‖q‖*l))) := by
      have := hμ'.trans hμ
      gcongr
    _ = _ := by
      unfold exteriorCost
      rw [Nat.cast_mul]
      ring

end Kpz.ThermalFlow
