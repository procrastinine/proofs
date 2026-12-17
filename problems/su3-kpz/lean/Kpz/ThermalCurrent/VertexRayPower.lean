import Kpz.ThermalCurrent.VertexRayChart
import Kpz.ThermalCurrent.VertexRootCascade

/-!
# Physical powers of a cominuscule weight

A chain whose site is a positive multiple of the grading weight may
have several constituents at the same grade. The long roots in the
two diagonal restrictions are chosen from the grading itself.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Kpz.ThermalRegister.Casimir Branching

/-- Root data for a physical site of highest weight `pω`. -/
structure PowerRay (U : RootBasis V L J) (ω ρ : L → ℝ) (p : ℕ) : Prop where
  frame : RootFrame U ρ
  highest : ∃ x, U.HighestColumn ((p:ℝ) • ω) x
  full : FullRank U.rootWeight
  grades : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1
  long : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2
  positive : 1 ≤ p

namespace PowerRay

variable {p : ℕ}

lemma two_le (h : PowerRay U ω ρ p) : 2 ≤ d := by
  obtain ⟨j,hj,_⟩ := h.long
  have he := U.linearH_eig ω j
  change U.values ω j = 1 at hj
  rw [hj,Complex.ofReal_one,one_smul] at he
  by_contra hn
  have hc (X Y : One d) : X * Y = Y * X := by
    ext i k
    have hu (a b : Fin d) : a = b := Fin.ext (by omega)
    rw [hu k i,Matrix.mul_apply,Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [hu j i,mul_comm]
  exact h.frame.faithful j (he.symm.trans (sub_eq_zero.mpr (hc _ _)))

end PowerRay
end Kpz.ThermalCurrent
