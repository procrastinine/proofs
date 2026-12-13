module

public import Quench.Three.Characters.ThetaAngles

/-!
# An integral calculation of the Fourier coefficients of the four characters
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

def column : Index → Index → ℤ × ℤ :=
  ![![(1,0),(0,1),(0,2),(2,0)],
    ![(0,1),(-1,0),(-2,0),(0,2)],
    ![(0,1),(-1,0),(1,0),(0,-1)],
    ![(1,0),(0,1),(0,-1),(-1,0)]]

theorem column_value (i j : Index) : value (column i j) = entry i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [value,column,entry,first,second,colour,golden] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem transform_table (i : Index) (k : Fin 60) :
    vertical (first i) k.val • horizontal (second i) k.val =
      ∑ j, cosineWeight j k.val • column i j := by
  rw [(show Four 0 1 2 3 by decide).sum]
  revert k
  fin_cases i <;> decide

theorem transform_value (i : Index) (k : Fin 60) :
    value (vertical (first i) k.val • horizontal (second i) k.val) =
      ∑ j, entry i j * (cosineWeight j k.val:ℂ) := by
  rw [transform_table,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_zsmul,column_value,zsmul_eq_mul,mul_comm]

end Quench.Potts.Three.Modular
end
