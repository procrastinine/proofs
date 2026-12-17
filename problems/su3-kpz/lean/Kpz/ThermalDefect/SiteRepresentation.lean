import Kpz.ThermalDefect.RectangularPlacement
import Kpz.ThermalDefect.PathReversal

/-!
# Restriction for all probes on one rectangular spin

Only the spectral data of pairs of spins appear in the hypothesis
about the probes. The physical embedding and the two normalizations
of the tensor Casimir are constructed once for the whole family.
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

variable [NeZero d] [NeZero k] {S : Kpz.LaxFamily.Setting n k}
  {D : RectangleModule (Fin d) k b m} {R : RectangleModule ι k a s}

def siteSpin (hS : IsDefiningSU S) (D : RectangleModule (Fin d) k b m) (hb : b ≤ k) :=
  unitScale (D.aux S hS hb)

theorem rectangular_restriction (hS : IsDefiningSU S)
    (D : RectangleModule (Fin d) k b m) (hb : b ≤ k) :
    ∃ P : Placement k d b m, P.p = P.jᴴ ∧ P.IsPath ∧ P.Units D ∧
      (∃ c : ℂ, reverseSites k (b*m) * P.j = c • P.j) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a s : ℕ}
        (R : RectangleModule ι k a s) (ha : a ≤ k) {J I : Type} [Fintype J] [Fintype I]
        (T : PairSpectrum (unitScale (R.aux S hS ha)) (siteSpin hS D hb) J)
        (C : Coordinates J I) (_ : C.Matches T) (_ : Phases C) (r : J)
        (_ : ∀ i, C.pos r i = 0)
        (_ : T.P r *ᵥ (fun x => R.ξ x.1 * D.ξ x.2) = (fun x => R.ξ x.1 * D.ξ x.2)),
        P.realizes R (spectralGate T C) := by
  obtain ⟨P,had,hp,hu⟩ := placement_exists D hb
  have hv := hu.carries hS hb
  refine ⟨P,had,hp,hu,hp.scalar_reverse hv,?_⟩
  intro α _ _ _ a s R ha J I _ _ T C he hf r h₀ ht
  exact hp.realizes (fundamental_shift hS) hv hb ha (rectangle_shift hS R ha)
    he hf hu.top h₀ ht

end Kpz.ThermalDefect.Slots
