import Kpz.ThermalCurrent.VertexRayChartPath

/-!
# The 26-dimensional site of type F₄

Use orthogonal coordinates scaled by a factor of two. The first four
roots are the axes, followed by the differences, the sums and the
eight half sums in sign order. The fourfold Gram matrix is integral.
On the path of possible joint highest weights, the source and target
obstructions exclude all nonconsecutive pairs of admissible length.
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

namespace F4Table

def coords : Fin 24 → ℤ × ℤ × ℤ × ℤ :=
  ![(2,0,0,0),(0,2,0,0),(0,0,2,0),(0,0,0,2),
    (2,-2,0,0),(2,0,-2,0),(2,0,0,-2),(0,2,-2,0),(0,2,0,-2),(0,0,2,-2),
    (2,2,0,0),(2,0,2,0),(2,0,0,2),(0,2,2,0),(0,2,0,2),(0,0,2,2),
    (1,-1,-1,-1),(1,-1,-1,1),(1,-1,1,-1),(1,-1,1,1),
    (1,1,-1,-1),(1,1,-1,1),(1,1,1,-1),(1,1,1,1)]

def gram (i j : Fin 24) : ℤ :=
  (coords i).1 * (coords j).1 + (coords i).2.1 * (coords j).2.1 +
    (coords i).2.2.1 * (coords j).2.2.1 + (coords i).2.2.2 * (coords j).2.2.2

def cost : ℕ → ℤ
  | 0 => 0
  | 1 => 72
  | 2 => 104
  | 3 => 96
  | _ => 48

/-- The sector order is the singlet, adjoint, Cartan square,
the remaining antisymmetric sector and the original site. -/
def data : Data 24 5 where
  scale := 4
  gram := gram
  highest := 0
  omitted := 16
  label := ![(-1,0),(1,1),(1,0),(1,23),(0,0)]
  top := 2
  cost := cost

private def pair : Fin 24 → Fin 24 × Fin 24 :=
  ![(16,23),(0,0),(0,0),(0,0),
    (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
    (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
    (0,0),(16,3),(16,2),(18,3),(16,1),(20,3),(20,2),(22,3)]

private lemma parent (i : Fin 24) : data.gram data.highest i = 0 ∨ i = data.omitted ∨
    data.gram data.highest data.highest < data.gram i i ∨ data.split i (pair i).1 (pair i).2 := by
  unfold Data.split
  fin_cases i <;> decide

private lemma cost_formula (i : Fin 5) :
    data.score (data.label i) = data.cost i.val := by
  fin_cases i <;> simp only [Data.score,Fin.sum_univ_succ,Fin.sum_univ_zero] <;> decide

theorem path : data.Path where
  pos := by decide
  least := by decide
  generates := by
    intro i
    rcases parent i with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    exact Or.inr (Or.inr (Or.inr ⟨_,_,h⟩))
  zero := ⟨4,rfl⟩
  dominant := by decide
  unique := by decide
  casimir := cost_formula
  gaps := by decide
  step := by
    intro s t h
    have hp : (s=0 ∧ t=2) ∨ (s=0 ∧ t=3) ∨ (s=0 ∧ t=4) ∨
        (s=1 ∧ t=3) ∨ (s=1 ∧ t=4) ∨ (s=2 ∧ t=4) := by omega
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr ⟨0,1,10,by unfold Data.obstruction Data.split; decide⟩)
    · exact Or.inr (Or.inr ⟨19,16,15,by unfold Data.obstruction Data.split; decide⟩)
    · exact Or.inr (Or.inl ⟨1,2,7,by unfold Data.obstruction Data.split; decide⟩)
    exact Or.inr (Or.inl ⟨0,1,4,by unfold Data.obstruction Data.split; decide⟩)

end F4Table
end ShortRoot
end Kpz.ThermalCurrent
