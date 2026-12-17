import Kpz.ThermalCurrent.VertexDivided

/-!
# A bound for the divided difference with spectator registers

Assume that every power of the local coupling obeys the same
bound on derivatives, with a geometric prefactor. A divided
difference adds just twice that bound on derivatives since each
summand has only one power on each side of the input.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {T : Fin N → Matrix τ τ ℂ} {X Y Z : Matrix τ τ ℂ}
    {D M g B : ℝ} {c : ℕ → ℂ} {L : ℕ}

def powerCost (B : ℝ) (j : ℕ) := ∑ a ∈ range j, B^a * B^(j-1-a)

def dividedCost (B : ℝ) (L : ℕ) := ∑ j ∈ range (L+1), B * powerCost B j

theorem powerCost_nonneg (hb : 0 ≤ B) (j : ℕ) : 0 ≤ powerCost B j :=
  sum_nonneg fun _ _ => by positivity

theorem dividedCost_nonneg (hb : 0 ≤ B) (L : ℕ) : 0 ≤ dividedCost B L :=
  sum_nonneg fun j _ => mul_nonneg hb (powerCost_nonneg hb j)

theorem Regular.dividedPower (hy : Regular T D M Y)
    (hz : ∀ j : ℕ, Regular T g (B^j) (Z^j)) (j : ℕ) :
    Regular T (D+2*g) (powerCost B j * M) (Sparse.dividedPower Z j Y) := by
  have hg := (hz 0).radius
  have hd := hy.radius
  rw [powerCost, Finset.sum_mul, Sparse.dividedPower]
  refine Regular.sum (by positivity) fun a _ => ?_
  exact (((hz a).mul hy).mul (hz (j-1-a))).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Regular.divided (hy : Regular T D M Y) (hb : 0 ≤ B)
    (hz : ∀ j : ℕ, Regular T g (B^j) (Z^j))
    (hc : ∀ j ∈ range (L+1), ‖c j‖ ≤ B) :
    Regular T (D+2*g) (dividedCost B L * M) (Sparse.divided Z c L Y) := by
  have hg := (hz 0).radius
  have hd := hy.radius
  rw [dividedCost, Finset.sum_mul, Sparse.divided]
  refine Regular.sum (by positivity) fun j hj => ?_
  refine ((hy.dividedPower hz j).smul (c j)).mono le_rfl ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hc j hj) (powerCost_nonneg hb j)) hy.nonneg

end Sparse
end Kpz.ThermalCurrent
