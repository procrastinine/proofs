module

public import Quench.Three.Characters.ThetaCosine
public import Quench.Three.Characters.ThetaTransform

/-!
# Inversion of the four three-state theta quotients
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

theorem cosine_matrix (i : Index) (k : Fin 60) :
    (combine i fun m => wave (m*k.val)) =
      ∑ j, (Real.sqrt 15:ℂ) * entry i j * (cosineWeight j k.val:ℂ) := by
  rw [factorization,transform_value,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem f_S (i : Index) (z : ℂ) (hz : 0 < z.im) :
    f i (-(1/z)) = ∑ j, entry i j * f j z := by
  rw [f]
  simp_rw [fun m => strand_S m z hz]
  rw [combine_transform i (fun m k => wave (m*k.val)) (fun k => strand k.val z)]
  simp_rw [fun k => cosine_matrix i k,sum_mul]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc (↑(Real.sqrt 15) * entry i j),← mul_sum,recover]
  have h : (Real.sqrt 15:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

end Quench.Potts.Three.Modular
end
