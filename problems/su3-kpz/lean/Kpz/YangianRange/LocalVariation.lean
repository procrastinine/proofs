import Kpz.YangianRange.RowConservation
import Kpz.ThermalTransport.JointBlock

/-!
# A local variation of the scattering product

Slide an insertion from the first m sites across a single gate.
Its difference from the corresponding insertion on the last m
sites is the commutator of the row with the density. The relation
is only required for sufficiently large real rapidities.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.Rows Kpz.ThermalState
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary

namespace Kpz.Yangian.Range.Row

open Periodic

variable {N d m : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def LocalVariation (Q : RationalSquare V) (A : Obs d (m+1)) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∃ X : register d m,
    adM (phys A) (full Q (m+1) t) =
      pad (m+1) 1 X * Q.placed 0 t - Q.placed (Fin.last m) t * pad (m+1) 0 X

end Kpz.Yangian.Range.Row
