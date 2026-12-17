import Kpz.Yangian.DiagramG2
import Kpz.Yangian.DiagramF4
import Kpz.Yangian.DiagramLabel

/-!
# The two exceptional diagrams

The two short paths of total length four give the simple roots in
Bourbaki order. For a triple edge the first simple root is the short
one. In both cases checking the simple pairings generates the entire
positive-root table and fixes the physical highest weight.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

variable {x y : ℕ → K} {m n a₀ b₀ : ℕ}

open Kpz.ThermalCurrent.ShortRoot Kpz.ThermalRegister.Casimir

namespace Arms

def gNodes (p q : K) : Fin 2 → K := ![q,p]

def fNodes (p q : K) (x y : ℕ → K) : Fin 4 → K := ![x 1,p,q,y 1]

theorem g2_based (h : D.Arms p q x y 1 1) (hp : D.sq p = 2) (hq : D.sq q = 2/3) :
    D.Based (gNodes p q) 6 G2Table.gram TypeG2.index := by
  refine ⟨TypeG2.table,by decide,?_,?_⟩
  · intro k
    rcases h.surj k with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact ⟨1,by rw [show a = 0 by omega,h.left.first];rfl⟩
    exact ⟨0,by rw [show a = 0 by omega,h.right.first];rfl⟩
  have h₁ : D.node p ⬝ᵥ D.node p = 2 := hp
  have h₂ : D.node q ⬝ᵥ D.node q = 2/3 := hq
  have h₃ : D.node p ⬝ᵥ D.node q = -1 := by linarith [h.edge.2]
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gNodes,G2Table.gram,G2Table.coords,TypeG2.index,h₁,h₂,h₃,
      dotProduct_comm (D.node q) (D.node p)]

theorem f4_based (h : D.Arms p q x y 2 2) (fr : RootFrame R ρ)
    (hp : D.sq p = 2) (hq : D.sq q = 1) :
    D.Based (fNodes p q x y) 4 F4Table.gram TypeF4.index := by
  refine ⟨TypeF4.table,by decide,?_,?_⟩
  · intro k
    rcases h.surj k with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · interval_cases a
      · exact ⟨1,by rw [h.left.first];rfl⟩
      exact ⟨0,rfl⟩
    interval_cases a
    · exact ⟨2,by rw [h.right.first];rfl⟩
    exact ⟨3,rfl⟩
  have h₁ : D.node p ⬝ᵥ D.node p = 2 := hp
  have h₂ : D.node q ⬝ᵥ D.node q = 1 := hq
  have h₃ : D.node p ⬝ᵥ D.node q = -1 := by linarith [h.edge.2]
  have h₄ : D.node (x 1) ⬝ᵥ D.node (x 1) = 2 :=
    (h.left.length fr (a₀:=1) (by decide)).trans hp
  have h₅ : D.node (y 1) ⬝ᵥ D.node (y 1) = 1 :=
    (h.right.length fr (a₀:=1) (by decide)).trans hq
  have h₆ := h.cross 1 1 (by decide) (by decide) (by decide)
  have h₇ := h.cross 1 0 (by decide) (by decide) (by decide)
  have h₈ := h.cross 0 1 (by decide) (by decide) (by decide)
  rw [h.right.first] at h₇
  rw [h.left.first] at h₈
  have h₉ : D.node p ⬝ᵥ D.node (x 1) = -1 := by
    have he := (h.left.thin fr (a₀:=0) (by decide)).2
    rw [h.left.first] at he
    linarith
  have h₁₀ : D.node q ⬝ᵥ D.node (y 1) = -1/2 := by
    have he := (h.right.thin fr (a₀:=0) (by decide)).2
    rw [h.right.first] at he
    linarith
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [fNodes,F4Table.gram,F4Table.coords,TypeF4.index,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,
      dotProduct_comm (D.node q) (D.node p),dotProduct_comm (D.node (y 1)) (D.node (x 1)),
      dotProduct_comm (D.node q) (D.node (x 1)),dotProduct_comm (D.node (y 1)) (D.node p),
      dotProduct_comm (D.node (x 1)) (D.node p),dotProduct_comm (D.node (y 1)) (D.node q)]

end Arms

end Kpz.Yangian.SimpleRoots

