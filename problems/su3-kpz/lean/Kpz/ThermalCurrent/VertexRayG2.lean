import Kpz.ThermalCurrent.VertexRayChartPath

/-!
# The seven-dimensional site of type G₂

The two coordinates of the six positive roots are given in units of
squared lengths one sixth and one half. The short and long simple
roots are the first two entries. Multiplying all scalar products by
six makes the spectral and edge tests integral.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {r m' : ℕ}

namespace G2Table

def coords : Fin 6 → ℤ × ℤ :=
  ![(2,0),(-3,1),(-1,1),(1,1),(3,1),(0,2)]

def gram (i j : Fin 6) : ℤ :=
  (coords i).1 * (coords j).1 + 3 * (coords i).2 * (coords j).2

def cost : ℕ → ℤ
  | 0 => 0
  | 1 => 48
  | 2 => 56
  | _ => 24

/-- In path order the highest weights are zero, the highest long
root, twice the highest short root and the highest short root. -/
def data : Data 6 4 where
  scale := 6
  gram := gram
  highest := 3
  omitted := 0
  label := ![(-1,3),(1,2),(1,3),(0,3)]
  top := 2
  cost := cost

theorem path : data.Path where
  pos := by decide
  least := by decide
  generates := by
    intro i
    fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr (Or.inr ⟨0,1,by unfold Data.split; decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0,2,by unfold Data.split; decide⟩))
    · exact Or.inr (Or.inr (Or.inl (by decide)))
    exact Or.inr (Or.inr (Or.inl (by decide)))
  zero := ⟨3,rfl⟩
  dominant := by decide
  unique := by decide
  casimir := by
    intro i
    fin_cases i <;> simp only [Data.score,Fin.sum_univ_succ,Fin.sum_univ_zero] <;> decide
  gaps := by decide
  step := by
    intro s t h
    have hp : (s=0 ∧ t=2) ∨ (s=0 ∧ t=3) ∨ (s=1 ∧ t=3) := by omega
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr ⟨3,0,4,by unfold Data.obstruction Data.split; decide⟩)
    exact Or.inr (Or.inl ⟨2,0,1,by unfold Data.obstruction Data.split; decide⟩)

end G2Table
end ShortRoot
end Kpz.ThermalCurrent
