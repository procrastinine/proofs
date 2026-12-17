import Kpz.Yangian.DiagramShape
import Kpz.Yangian.DiagramOdd
import Kpz.Yangian.DiagramColumn
import Kpz.ThermalCurrent.ClassicalTransport

/-!
# Transport rows for the two classical paths

For a double edge with a single long node the support of a short
fundamental determines a symplectic column. With a single short
node the grading comes from the odd orthogonal spinor. The remaining
cases have either two nodes of each length or an isolated triple edge.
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

open Kpz.ThermalRegister.Casimir

variable [NeZero d] [DecidableEq K] {Y : Matrix (Fin d) Unit ℂ}

theorem ClassicalPath.symplectic_rows (P : D.ClassicalPath p x n (1/2))
    (fr : RootFrame R ρ) (full : FullRank R.rootWeight) (hb : b₀ < n)
    (H : D.HighestWeight (Pi.single (x b₀) 1) v)
    (hx : R.HighestColumn H.ν Y) : GradedSite V ∧ Nonempty (RationalSquare V) := by
  let δ := Real.sqrt (1/2)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by norm_num)
  have h₂ : δ^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have P' : D.ClassicalPath p x n (δ^2) := h₂.symm ▸ P
  have A := P'.axes hδ full
  have h := A.highest hx
  rw [P.column_highest hδ h₂ hb H] at h
  have C := P.column_frame A hδ h₂ fr
  exact ⟨C.rows (A.frame fr) h,C.rational (A.frame fr) h (by omega)⟩

theorem HighestWeight.short_rows (H : D.HighestWeight (Pi.single i 1) v)
    (fr : RootFrame R ρ) (full : FullRank R.rootWeight)
    (hx : R.HighestColumn H.ν Y) (hi : D.sq i < 2) :
    (GradedSite V ∧ Nonempty (RationalSquare V)) ∨
      (∃ p q x y, D.Arms p q x y 2 2 ∧ D.sq p = 2 ∧ D.sq q = 1 ∧
        (i = q ∨ i = y 1)) ∨
      (∃ p q x y, D.Arms p q x y 1 1 ∧ D.sq p = 2 ∧ D.sq q = 2/3 ∧ i = q) := by
  obtain ⟨p,q,n,m,x,y,h,hp,⟨b,hb,hi'⟩,he⟩ := D.short_shapes fr hi
  rcases he with ⟨hq,hm|hn|⟨hn,hm⟩⟩|⟨hq,hn,hm⟩
  · subst m
    have he : i = q := hi'.symm.trans (by rw [show b = 0 by omega,h.right.first])
    clear hi'
    subst i
    exact Or.inl ((h.odd fr hp hq).odd_rows fr full H hx)
  · subst n
    subst i
    exact Or.inl ((h.symplectic fr hp hq).symplectic_rows fr full hb H hx)
  · subst n m
    refine Or.inr (Or.inl ⟨p,q,x,y,h,hp,hq,?_⟩)
    interval_cases b
    · exact Or.inl (hi'.symm.trans h.right.first)
    exact Or.inr hi'.symm
  subst n m
  exact Or.inr (Or.inr ⟨p,q,x,y,h,hp,hq,hi'.symm.trans (by rw [show b = 0 by omega,h.right.first])⟩)

end Kpz.Yangian.SimpleRoots
