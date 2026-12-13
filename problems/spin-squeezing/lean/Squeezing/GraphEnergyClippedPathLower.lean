module

public import Squeezing.GraphEnergyClippedPathTest

@[expose] public section

/-!
# Lower bound for a transverse bond sum

For a state of unit norm, the only extensive quantity on the right is
the singlet energy of bonds inside this open interval.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


variable (q : Fin (r+1) ↪ Fin N)

theorem lower (h : y^2+z^2=1) (hv : ‖v‖ = 1) :
    -bonds q v y z ≤ 1 + 2*(r:ℝ)*(r+1)*energy q v := by
  obtain ⟨s⟩ := spectrum_exists r
  let u := fun e : Fin r => Radius.separation v (q e.castSucc) (q e.succ)
  let w := fun e : Fin r => ‖evenSample q e y z (s.mask q v y z e) v‖
  have he : -bonds q v y z - 1/4 ≤ 2 * ∑ e, u e * w e := by
    refine (s.mask_eval q h hv).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [←mul_assoc]
    exact (le_abs_self _).trans (odd_test q e h (s.mask q v y z e) v)
  have hi : (∑ e, u e * w e)^2 ≤ energy q v * (3/2*(r:ℝ)*(r+1)) :=
    (sum_mul_sq_le_sq_mul_sq univ u w).trans
      (mul_le_mul_of_nonneg_left (s.mask_cost q h hv) (energy_nn q v))
  linarith only [he,hi,sq_nonneg ((∑ e, u e * w e)-3/4)]

end Path

end Squeezing.GraphEnergy.Clipped
