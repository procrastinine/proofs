import Kpz.ThermalDefect.RectangularSpectrum
import Kpz.ThermalState.FusionLeviCoordinates
import Kpz.ThermalPressure.WeightShift

/-!
# A phase chart from the two rectangular highest weights

The highest weights provide an orthogonal coordinate system, the
Casimir gives the price of each step, and the transition bound ensures
that no spin edge changes two coordinates at once. The integral
heights and the number of coordinates are bounded by the rank of
the defining representation, independently of either width.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalDefect.Slots

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a s b m : ℕ}
  [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)

open Kpz.ThermalState.Fusion

namespace Rectangular

variable (hS : IsDefiningSU S) (ha : a ≤ d) (hb : b ≤ d)

include ha hb in
omit [NeZero d] [Nonempty ι] [Nonempty κ] in
lemma diagram (j : Index R D) : Levi.Diagram a s b m j.val := by
  obtain ⟨z,hn,h⟩ := j.property
  exact Levi.diagram R D ha hb hn h

def data : Cominuscule (spectrum R D hS ha hb) s m (Levi.Axis d a b) (Fin d) where
  roots := Levi.roots d a b
  m j := Levi.position j.val
  highest j i := (j.val i).re
  top := Levi.top a s b m
  ρ := halfSum d
  offset := Sectors.value (Scatter.level a s : Fin d → ℝ) +
    Sectors.value (Scatter.level b m : Fin d → ℝ) + 2 * traceShift d a s b m
  bounded j := (diagram R D ha hb j).bounded
  pairing := Levi.charge s m
  dominant i := by rw [Levi.height]; positivity
  coordinates j := (diagram R D ha hb j).coordinates
  distinct := real_injective (diagonalAction_star R.herm D.herm)
  casimir j := by
    change price R D j = _
    unfold price amount Sectors.value
    ring
  selection := fun {_ _} hx => step_bound R D hS ha hb hx

theorem heights : (data R D hS ha hb).IntegralHeights :=
  fun i => ⟨_,(Levi.height_bounds i).1,Levi.height i⟩

abbrev chart := (data R D hS ha hb).chart

theorem matches_chart : (chart R D hS ha hb).Matches (spectrum R D hS ha hb) :=
  (data R D hS ha hb).matches_spectrum

theorem phases : Phases (chart R D hS ha hb) := (heights R D hS ha hb).phases

lemma axis_count (d a b : ℕ) : Fintype.card (Levi.Axis d a b) ≤ d := by
  simpa using Fintype.card_le_of_injective
    (Subtype.val : Levi.Axis d a b → Fin d) Subtype.val_injective

lemma peak (i : Levi.Axis d a b) :
    (m : ℝ) + (data R D hS ha hb).ρ ⬝ᵥ (data R D hS ha hb).roots.γ i ≤
      ((d*m + (m+d) : ℕ) : ℝ) := by
  change (m : ℝ) + halfSum d ⬝ᵥ (Levi.roots d a b).γ i ≤ _
  rw [Levi.height]
  exact_mod_cast (show m + (i.dst.val - i.val.val) ≤ d*m + (m+d)
    by have := (Levi.height_bounds i).2;omega)

end Rectangular
end Kpz.ThermalDefect.Slots
