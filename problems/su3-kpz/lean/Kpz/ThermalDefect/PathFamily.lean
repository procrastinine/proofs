import Kpz.ThermalDefect.PathRealization
import Kpz.ThermalDefect.SlotFamily

/-!
# The physical family from classical rectangular data

All rows use the same classical embedding. Each row is specified by
its representation, the spectral coordinates of its tensor product
with the site and the highest weight of that product.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker ComplexConjugate Topology

namespace Kpz.ThermalDefect.Slots

variable {d k a s b m n : ℕ}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {P : Placement k d b m}

open Kpz.Profile.Cut
variable {N : ℕ} {G : LieAlg N} {F : Rep G (Fin k)} {V : Rep G (Fin d)}
  [NeZero d] [NeZero k] {Q : RationalSquare V} {site : RowIndex k}

/-- Spectral coordinates with the top line fixed by the chosen spin. -/
def TopChannel (F : Rep G (Fin k)) (V : Rep G (Fin d)) (v : Fin d → ℂ)
    (R : RectangleModule ι k a s) (U : ℂ → Term ι d) :=
  ∃ (A : Rep G ι) (J I : Type) (_ : Fintype J) (_ : Fintype I)
      (S : PairSpectrum A V J) (C : Coordinates J I) (r : J),
      CasimirShift A F (flatten R.centered) ∧ C.Matches S ∧ Phases C ∧
      (∀ i, C.pos r i = 0) ∧
      S.P r *ᵥ (fun p => R.ξ p.1 * v p.2) = (fun p => R.ξ p.1 * v p.2) ∧
      U = spectralGate S C

def PhysicalFamily.ofPaths
    {P : Placement k d (site.1.val+1) (site.2+1)} (h : P.IsPath)
    (hf : CasimirShift F F swapM) (hv : P.Carries F V)
    {v : Fin d → ℂ} (hw : P.Top v)
    (row : ℕ → ℕ → SpectralRow Q)
    (rep : ∀ a s, a ≤ k → RectangleModule (row a s).Aux k a s)
    (hc : ∀ a s (ha : a ≤ k), TopChannel F V v (rep a s ha) (row a s).U)
    (ht : ∀ a s, a = 0 ∨ k ≤ a ∨ s = 0 → (row a s).U = fun _ => 1) :
    PhysicalFamily Q site where
  copy := P
  row := row
  rep := rep
  trivial := ht
  restriction a s ha := by
    have hb : site.1.val+1 ≤ k := by have hj := site.1.isLt; omega
    obtain ⟨A,J,I,t,u,S,C,r,hr,he,hp,h₀,hy,hu⟩ := hc a s ha
    rw [hu]
    exact h.realizes hf hv hb ha hr he hp hw h₀ hy

end Kpz.ThermalDefect.Slots
