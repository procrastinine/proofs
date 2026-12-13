module

public import Quench.Bethe.PhaseTransform
public import Quench.Bethe.Isotropic
public import Quench.Rapidities.Solution

/-!
# The critical dressing identities for all real cluster weights through four
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


variable {γ t : ℝ}

private theorem bare_relation (a b : ℝ) :
    2*cosh b*sinh (a-b) = sinh a + sinh (a-2*b) := by
  rw [show a-2*b=(a-b)-b by ring,sinh_sub (a-b)]
  have h := sinh_add (a-b) b
  rw [sub_add_cancel] at h
  linear_combination -h

theorem bare_dual (hg : 0 < γ) (t : ℝ) :
    phaseDual γ (1/2) t = density t + phaseDual γ 1 t * density t := by
  by_cases ht : t = 0
  · simp [phaseDual,ht,density]
    ring
  have eval (x y : ℝ) (h : sinh x ≠ 0) :
      sinh (x-y) / sinh x = 1/(2*cosh y) + sinh (x-2*y) / sinh x * (1/(2*cosh y)) := by
    have hc := cosh_pos y
    field_simp
    rw [mul_comm y 2]
    linear_combination bare_relation x y
  have hs : sinh (π*t/γ*π) ≠ 0 := sinh_ne_zero.mpr (by positivity)
  have ha : π*t/γ*(π-2*γ*(1/2)) = π*t/γ*π - π*t := by field_simp
  have hb : π*t/γ*(π-2*γ*1) = π*t/γ*π - 2*(π*t) := by field_simp
  simp only [phaseDual, ht,ite_false,density]
  rw [ha,hb]
  exact eval _ _ hs

theorem auxiliary_dual (hg : 0 < γ) (he : γ ≤ π/2) (t : ℝ) :
    phaseDual γ (1/2) t * phaseDual (π*γ/(π-γ)) (1/2) t = phaseDual γ 1 t := by
  have h : 0 < π-γ := by linarith [pi_pos]
  by_cases ht : t = 0
  · simp only [phaseDual,ht,ite_true]
    field_simp
    ring
  have h1 : (π*t/(π*γ/(π-γ)))*π = π*t/γ*(π-2*γ*(1/2)) := by field_simp
  have h2 : (π*t/(π*γ/(π-γ)))*(π-2*(π*γ/(π-γ))*(1/2)) =
      π*t/γ*(π-2*γ*1) := by field_simp;ring
  have hp : 0 < π - 2*γ*(1/2) := by linarith
  have hs : sinh (π*t/γ*(π-2*γ*(1/2))) ≠ 0 := sinh_ne_zero.mpr (by positivity)
  simp only [phaseDual,ht,ite_false,h1,h2]
  field_simp

/-- All three Fourier multipliers are computed from the strip kernel.
The rational endpoint has an independent inversion proof. -/
def phaseDressing : DressingFamily := by
  intro γ hg he
  by_cases hz : γ = 0
  · subst γ
    unfold DressAt
    rw [phaseP_zero,phaseDensity_zero,phaseDensity_zero]
    exact Four.isotropicDressing
  have h := lt_of_le_of_ne hg (Ne.symm hz)
  have hh : 0 < π-γ := by linarith [pi_pos]
  have hp : 0 < π*γ/(π-γ) := by positivity
  exact {
    X := phaseDual γ (1/2)
    Y := phaseDual γ 1
    Z := phaseDual (π*γ/(π-γ)) (1/2)
    bare := phase_pair h (by norm_num) (by linarith)
    scattering := phase_pair h one_pos (by linarith)
    auxiliary := phase_pair hp (by norm_num) (phaseP_range hg he).2
    positive := fun t => (phaseDual_nonneg_le h one_pos (by linarith) t).1
    first := bare_dual h
    second := auxiliary_dual h he }

/-- These are the phase densities of the finite equations themselves. -/
theorem critical_kernel (hg : 0 ≤ γ) (he : γ ≤ π/2) :
    CriticalKernel (phaseDensity γ (1/2)) (phaseDensity γ 1) (smoothing (phaseP γ))
      ((π-2*γ)/(2*(π-γ))) := phase_critical (phaseDressing γ hg he) hg he

theorem phase_semidefinite (hg : 0 ≤ γ) (he : γ ≤ π/2)
    {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    0 ≤ ∑ i, v i * ∑ j, phaseDensity γ 1 (u i - u j) * v j :=
  (phaseDressing γ hg he).scattering.squares (phaseDressing γ hg he).positive u v

end Quench.Bethe
end
