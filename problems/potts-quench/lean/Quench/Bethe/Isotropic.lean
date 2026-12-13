module

public import Quench.Bethe.Dressing
public import Quench.Bethe.PoissonPair
public import Quench.Rapidities.RationalSlope

/-!
# The exact four-state kernel at the isotropic point
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


namespace Four

theorem half_exp (t : ℝ) :
    exponentialDual (1/2) t = density t + exponentialDual 1 t * density t := by
  have he : density t = 1/(exp (π*|t|) + exp (-(π*|t|))) := by
    have hd : density |t| = density t := by
      rcases le_total t 0 with h|h
      · rw [abs_of_nonpos h,density_neg]
      · rw [abs_of_nonneg h]
    conv => lhs; rw [← hd,density,cosh_eq]
    field_simp
  unfold exponentialDual
  rw [he,show -(1/2:ℝ)*(2*π*|t|)= -(π*|t|) by ring,
    show -(1:ℝ)*(2*π*|t|)= -(π*|t|)+ -(π*|t|) by ring,exp_add,exp_neg]
  have h := exp_pos (π*|t|)
  field_simp

def isotropicDressing : Dressing (rational (1/2)) (rational 1) (rational (1/2)) where
  X := exponentialDual (1/2)
  Y := exponentialDual 1
  Z := exponentialDual (1/2)
  bare := rational_pair (by norm_num)
  scattering := rational_pair one_pos
  auxiliary := rational_pair (by norm_num)
  positive t := (exp_pos _).le
  first := half_exp
  second t := by
    unfold exponentialDual
    rw [← exp_add]
    congr 1
    ring

theorem isotropic_kernel :
    CriticalKernel (rational (1/2)) (rational 1) (smoothing (rational (1/2))) (1/2) := by
  have hp : 0 < (1:ℝ)/2 := by norm_num
  have hi := rational_integrable hp
  exact ⟨hi,rational_integrable one_pos,rational_even _,isotropicDressing.dressed,
    smoothing_diff hi,smoothing_even (rational_even _),smoothing_integrable hi,
    (smoothing_mass hi).trans (by rw [rational_mass hp]),smoothing_deriv_integrable hi,
    rational_smoothing_moment hp⟩

end Four

end Quench.Bethe
end
