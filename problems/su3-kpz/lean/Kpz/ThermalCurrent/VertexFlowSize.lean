import Kpz.ThermalCurrent.VertexFlowAverage

/-!
# Polynomial costs for an exponential approximation

For an interval of length n, both losses are at most a constant
times (1+n)²/s. The repeated current estimate consequently needs
only a fixed sixth power of the total size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

variable {M U W J ξ δ s : ℝ}

def driftCost (V : Rep G (Fin d)) (M : ℝ) := (2 + 4 * (cost V)^2) * M

theorem driftCost_nonneg (V : Rep G (Fin d)) (hM : 0 ≤ M) : 0 ≤ driftCost V M := by
  unfold driftCost
  positivity

theorem drift_bound (V : Rep G (Fin d)) (n : ℕ) (hM : 0 ≤ M) (hs : 0 ≤ s) :
    meanLoss V n (M/s) (M/s) ≤ driftCost V M * (1+(n:ℝ))^2 / s := by
  have hn : (n:ℝ) ≤ (1+(n:ℝ))^2 := by nlinarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have hn' : (n:ℝ)^2 ≤ (1+(n:ℝ))^2 := by gcongr; linarith
  unfold meanLoss driftCost
  calc _ ≤ 2 * (1+(n:ℝ))^2 * (M/s) + 4*(cost V)^2 * (1+(n:ℝ))^2 * (M/s) := by
            gcongr
       _ = _ := by ring

def sizeCost (U W J : ℝ) := 1 + 2*W + U*W*J

theorem sizeCost_pos (hu : 0 ≤ U) (hw : 0 ≤ W) (hj : 0 ≤ J) :
    0 < sizeCost U W J := by unfold sizeCost; positivity

theorem flow_arithmetic (hu : 0 ≤ U) (hw : 0 ≤ W) (hj : 0 ≤ J) (hs : 0 < s)
    (n k : ℕ) (hξ : ξ ≤ U * (1+(n:ℝ))^2 / s)
    (hδ : δ ≤ W * (1+(n:ℝ))^2 / s) (hd : 0 ≤ δ)
    (hsize : sizeCost U W J * ((1+n+k:ℕ):ℝ)^6 ≤ s) :
    2 * (k:ℝ) * δ ≤ 1 ∧
    (k:ℝ)^2 * ξ * δ * J ≤ sizeCost U W J * ((1+n+k:ℕ):ℝ)^6 / s^2 := by
  let X := ((1+n+k:ℕ):ℝ)
  have hx : 1 ≤ X := by unfold X; exact_mod_cast (by omega : 1 ≤ 1+n+k)
  have hk : (k:ℝ) ≤ X := Nat.cast_le.mpr (by omega)
  have hn : 1 + (n:ℝ) ≤ X := by unfold X; push_cast; simp
  have hU : ξ ≤ U * X^2 / s := hξ.trans (by gcongr)
  have hW : δ ≤ W * X^2 / s := hδ.trans (by gcongr)
  have hc := sizeCost_pos hu hw hj
  constructor
  · calc
      _ ≤ 2 * X * (W * X^2 / s) := by gcongr
      _ = (2*W*X^3) / s := by ring
      _ ≤ 1 := by
        refine (div_le_one hs).mpr (le_trans ?_ hsize)
        refine mul_le_mul ?_ (pow_le_pow_right₀ hx (by decide : 3 ≤ 6))
          (by positivity) hc.le
        unfold sizeCost
        linarith only [show 0 ≤ U*W*J by positivity]
  · calc
      _ ≤ (k:ℝ)^2 * (U * X^2 / s) * δ * J := by gcongr
      _ ≤ X^2 * (U * X^2 / s) * (W * X^2 / s) * J := by gcongr
      _ = U*W*J * X^6 / s^2 := by ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (show 0 ≤ 1+2*W by positivity)) (by positivity)) (sq_nonneg s)

end Turn
end Kpz.ThermalCurrent
