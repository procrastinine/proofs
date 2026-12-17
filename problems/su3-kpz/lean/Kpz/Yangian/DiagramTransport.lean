import Kpz.Yangian.DiagramRule
import Kpz.Yangian.SupportedTransport

/-!
# Reduction of the thermal transport law to the exceptional sites

From a single nonzero direction of the bond test, every case other
than two explicit exceptional Gram matrices now has graded rows.
For each remaining matrix the fundamental weight is identified by
the simple pairings. At node three of type F the sum of two rows
is recorded separately from the highest short root.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}

open Kpz.ThermalCurrent.ShortRoot Kpz.ThermalRegister.Casimir Kpz.Setting
open Kpz.Yangian.SimpleRoots

def Exceptional (V : Rep G (Fin d)) : Prop :=
  ∃ (r : ℕ) (J : Type) (_ : Fintype J) (U : RootBasis V (Fin r) J)
    (ρ : Fin r → ℝ) (x : Matrix (Fin d) Unit ℂ),
    RootFrame U ρ ∧ FullRank U.rootWeight ∧ U.Commuting ∧
    ShortHighest U x

variable [NeZero d]

theorem HighMarkFundamental.alternatives (h : HighMarkFundamental V) :
    (∃ (r : ℕ) (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (U : RootBasis V (Fin r) J) (ρ : Fin r → ℝ), RootFrame U ρ ∧ GradedSite V ∧ Nonempty (RationalSquare V)) ∨
    Exceptional V := by
  obtain ⟨r,J,K,τ,κ,δ,U,ρ,D,x,i,H,fr,full,hx,hc,hs,_⟩ := h
  have ho : ¬ D.InnerShortF4 i := fun h => (h.obstruction fr full H hx) hc
  rcases H.short_cases fr full hx hs ho with h|h
  · exact Or.inl ⟨r,J,τ,⟨D.θ⟩,U,ρ,fr,h⟩
  exact Or.inr ⟨r,J,τ,U,ρ,x,fr,full,hc,h⟩

theorem transport_or_exceptional {η : Bond d} {k : Two d} {y : Fin N → ℝ} {σ : ℝ}
    (hd : 2 ≤ d) (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) :
    (∀ (v : Fin N → ℝ), v ≠ 0 → ∀ β : ℝ, ThreeHalves η (V.act v) β ↔ σ ≠ 0) ∨
    (σ ≠ 0 ∧ ∃ (t : ℝ) (hp : 0 < t), Exceptional (Rescale.representation V hp.ne')) := by
  rcases transport_or_high_mark hd he hi hy ht with h | ⟨hσ,t,hp,h⟩
  · exact Or.inl h
  rcases h.alternatives with ⟨r,J,τ,_,U,ρ,fr,rows,_⟩|h
  · exact Or.inl (rescaled_rows (hp:=hp) fr rows he hi hy ht)
  exact Or.inr ⟨hσ,t,hp,h⟩

end Kpz.Yangian.RootConstruction
