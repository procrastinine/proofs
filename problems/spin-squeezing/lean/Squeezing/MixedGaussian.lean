module

public import Squeezing.MixedGaussianProjected
public import Squeezing.Mixed

@[expose] public section

/-!
# The spin density after the field returns to another coordinate

Suppose that the initial and final gauge factors use two distinct
rows of an isotropic Gaussian displacement. Removing the uniform
displacement mode correlates those rows. Charge conservation cancels
its effect on the returned spin wave, so the two Gaussian dephasings
multiply exactly. The physical spin density is the twisted product
with polarization $\exp(-g^2/2)$.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange MeasureTheory
open scoped InnerProductSpace

variable {r N : ℕ} {i d : Fin r} {V K : Op N}

/-- The spin wave after the free field evolution has been undone.
The initial field envelope is included in the probability measure. -/
def wave (i d : Fin r) (g : ℝ) (V : Op N) (u : Field r N) : Space N :=
  returned i d g V u (plusX N)

def reduction (ν : Measure ℝ) (f : Field r N → Space N) :=
  ∫ u, projector (f u) ∂projected r N ν

theorem wave_density (ν : Measure ℝ) (i d : Fin r) (g : ℝ) (V : Op N) :
    reduction ν (wave i d g V) = marginal ν i d g V (projector (plusX N)) := by
  simp only [marginal,evolve_projector,reduction,wave]

theorem wave_element (ν : Measure ℝ) [IsProbabilityMeasure ν] (i d : Fin r)
    (g : ℝ) (V : Op N) (x y : Config N) :
    element (reduction ν (wave i d g V)) x y =
      ∫ u, wave i d g V u x * star (wave i d g V u y) ∂projected r N ν := by
  rw [wave_density,marginal,integrate_element (returned_integrable _ _ _ _ _)]
  simp only [evolve_projector,element_projector,wave]

theorem vacuum_channel (hz : Commute V (jz N)) (hd : i ≠ d) (g : ℝ) (A : Op N) :
    marginal vacuum i d g V A =
      dephase (Real.exp (-g^2/4)) (evolve V (dephase (Real.exp (-g^2/4)) A)) :=
  (vacuum_damping g).projected_channel hz hd A

theorem gaussian_pair (hK : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hz : Commute K (jz N)) (hd : i ≠ d) (g t μ : ℝ) :
    reduction vacuum (wave i d g (propagator K t * twist N μ)) =
      state N (Real.exp (-g^2/2)) μ := by
  have hc : Commute (propagator K t * twist N μ) (jz N) :=
    (propagator_commutes hz t).mul_left (twist_commutes (Commute.refl _) μ).symm
  rw [wave_density,vacuum_channel hc hd]
  change output _ _ _ _ = _
  rw [exchange hK hx hz,←Real.exp_add,show -g^2/4 + -g^2/4 = -g^2/2 by ring]

theorem gaussian_spin (hK : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hz : Commute K (jz N)) (hd : i ≠ d) (g t χ : ℝ) :
    reduction vacuum (wave i d g (propagator (K+(χ:ℂ) • (jz N)^2) t)) =
      state N (Real.exp (-g^2/2)) (t*χ) := by
  rw [combined hz,gaussian_pair hK hx hz hd]

theorem phase_projector (v : Space N) (c : ℂ) (hc : ‖c‖ = 1) :
    projector (c • v) = projector v := by
  have hu : star c * c = 1 := by
    rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hc]
    norm_num
  apply ContinuousLinearMap.ext
  intro x
  rw [Complex.star_def] at hu
  rw [projector_apply,projector_apply,inner_smul_left,smul_smul,mul_comm _ c,
    ←mul_assoc,mul_comm c,hu,one_mul]

/-- A coordinate-dependent scalar phase of the returned wave does not
affect the final spin density. -/
theorem returned_spin (hK : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hz : Commute K (jz N)) (hd : i ≠ d) (g t χ : ℝ)
    (f : Field r N → Space N)
    (hf : ∀ᵐ u ∂projected r N vacuum, ∃ c : ℂ, ‖c‖ = 1 ∧
      f u = c • wave i d g (propagator (K+(χ:ℂ) • (jz N)^2) t) u) :
    reduction vacuum f = state N (Real.exp (-g^2/2)) (t*χ) := by
  rw [←gaussian_spin hK hx hz hd g t χ]
  apply integral_congr_ae
  filter_upwards [hf] with u hu
  obtain ⟨c,hc,he⟩ := hu
  rw [he,phase_projector _ _ hc]

end Squeezing.Mixed
