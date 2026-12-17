import Kpz.ThermalDefect.RectangularSwap
import Kpz.Yangian.SquareSpectrum

/-!
# The physical rational square for each rectangular spin

The same gate appears in the physical Hamiltonian and in the family
of probes. It is normalized to fix the product of highest vectors.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.ThermalState.Fusion
open Kpz.ThermalPressure Kpz.Profile.Cut Kpz.CurrentBound

namespace Kpz.ThermalDefect.Slots.Rectangular

variable {n d p a s b m : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (B : RectangleModule (Fin p) d b m) (hS : IsDefiningSU S) (hb : b ≤ d)

lemma signs (j : Index B B) :
    swapM * (spectrum B B hS hb hb).P j =
      (sign B j : ℂ) • (spectrum B B hS hb hb).P j := sign_sector B hb j

include hS hb in
lemma symmetric : sign B (root B B) = 1 := by
  have hh (i : Levi.Axis d b b) : Levi.position (root B B).val i = 0 :=
    at_root B B hS hb hb i
  simp only [sign,hh,sum_const_zero,pow_zero]

def square : RationalSquare (unitScale (B.aux S hS hb)) :=
  ((data B B hS hb hb).phases (root B B)).square (signs B hS hb) (symmetric B hS hb)

lemma square_gate (u : ℝ) :
    (square B hS hb).R u = gate B B hS hb hb u := by
  rw [square,PairSpectrum.Labels.square_gate,gate,spectralGate,
    raw_labels _ (root B B) (at_root B B hS hb hb)]

end Kpz.ThermalDefect.Slots.Rectangular
