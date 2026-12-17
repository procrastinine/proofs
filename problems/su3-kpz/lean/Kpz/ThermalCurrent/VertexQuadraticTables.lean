import Kpz.ThermalCurrent.VertexQuadraticRoots
import Kpz.ThermalCurrent.VertexRayExceptional

/-!
# Highest long roots in G₂ and F₄

The three possible shifts in each family are selected by checking
the perpendicular roots in the same Gram tables as the square.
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


variable {θ ν τ : L → ℝ} {h : ℝ} {r m' : ℕ}

namespace G2Table

theorem raising : data.Raising 5 4 (1,0) (-1,2) where
  pos := by decide
  longest := by decide
  dominant := by decide
  norm := by decide
  cas := by simp only [Data.value,Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  left := by decide
  middle := by decide
  correction := by simp only [Data.value,Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  subtract := by decide
  generates := by
    intro k
    fin_cases k
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr ⟨0,1,by unfold Data.split; decide⟩)
    · exact Or.inr (Or.inr ⟨0,2,by unfold Data.split; decide⟩)
    · exact Or.inr (Or.inl (by decide))
    exact Or.inr (Or.inl (by decide))
  survives := by decide

end G2Table

namespace F4Table

private def parts : Fin 24 → Fin 24 × Fin 24 :=
  ![(1,4),(2,7),(0,0),(0,0),
    (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
    (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
    (0,0),(0,0),(0,0),(0,0),(1,16),(1,17),(1,18),(1,19)]

private lemma parent' (i : Fin 24) : data.gram 10 i = 0 ∨
    data.gram data.highest data.highest < data.gram i i ∨
    data.split i (parts i).1 (parts i).2 := by
  unfold Data.split
  fin_cases i <;> decide

theorem raising : data.Raising 10 9 (1,19) (-1,1) where
  pos := by decide
  longest := by decide
  dominant := by decide
  norm := by decide
  cas := by simp only [Data.value,Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  left := by decide
  middle := by decide
  correction := by simp only [Data.value,Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  subtract := by decide
  generates := by
    intro i
    rcases parent' i with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr ⟨_,_,h⟩)
  survives := by intro i; fin_cases i <;> decide

end F4Table
end ShortRoot
end Kpz.ThermalCurrent
