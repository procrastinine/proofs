import Kpz.ThermalPressure.JointNorm
import Kpz.ThermalPressure.PhaseEnergy

/-!
# An integrated strip bound with the full momentum denominator
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

variable {r : ℝ → ι} {b : ℝ → cyclicSpace ρ e}
    {A : Model E R ρ} {D : Transform ρ e} {z : ℂ}

namespace Continuation
open Angle
variable (P : Continuation A D r b)
  (K : StripKernel (fun u v => ⟪b u,b v⟫_ℂ))

lemma energy_eq (hz : z ∈ strip) :
    ∀ᵐ x ∂cyclicLaw ρ e, energy (P.F x z) (P.F x (conj z)) =
      (‖P.V.value z x‖^2 + ‖P.V.value (conj z) x‖^2) * ‖A.delta x‖^2 := by
  filter_upwards [P.increment z hz, P.increment _ (strip_conj hz)] with x hx hy
  rw [energy,norm_sub_rev,norm_sub_rev (P.F _ (conj z)),hx,hy,norm_mul,norm_mul,Model.delta]
  ring

lemma energy_measurable (z : ℂ) : Measurable fun x => energy (P.F x z) (P.F x (conj z)) :=
  (((P.measurable_value _).sub measurable_const).norm.pow_const _).add
    (((P.measurable_value _).sub measurable_const).norm.pow_const _)

lemma energy_nonneg (x : X) (z : ℂ) : 0 ≤ energy (P.F x z) (P.F x (conj z)) := by
  unfold energy; positivity

theorem divided (hz : z ∈ strip) :
    Integrable (fun x => energy (P.F x z) (P.F x (conj z)) / ‖A.delta x‖^2) (cyclicLaw ρ e) ∧
    ∫ x, energy (P.F x z) (P.F x (conj z)) / ‖A.delta x‖^2 ∂cyclicLaw ρ e ≤
      ‖K.K (conj z) z‖ + ‖K.K z (conj z)‖ := by
  have h : ∀ᵐ x ∂cyclicLaw ρ e, ‖energy (P.F x z) (P.F x (conj z)) / ‖A.delta x‖^2‖ ≤
      ‖P.V.value z x‖^2 + ‖P.V.value (conj z) x‖^2 := by
    filter_upwards [P.energy_eq hz] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (P.energy_nonneg _ _) (sq_nonneg _)), hx]
    by_cases hd : A.delta x = 0
    · simp [hd]; positivity
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))]
  have hi := (P.sq_integrable z).add (P.sq_integrable (conj z))
  have ht := hi.mono' ((P.energy_measurable z).div
    (A.delta_measurable.norm.pow_const 2)).aestronglyMeasurable h
  refine ⟨ht,?_⟩
  rw [← P.sq_pair K hz]
  exact integral_mono_ae ht hi (h.mono fun _ hx => (le_abs_self _).trans hx)

theorem analytic (hz : z ∈ strip) :
    ∫ x, (‖1-P.F x z‖^2+‖1-(P.F x z)⁻¹‖^2) / ‖A.delta x‖^2 ∂cyclicLaw ρ e ≤
      ‖K.K (conj z) z‖ + ‖K.K z (conj z)‖ := by
  apply le_trans (le_of_eq ?_) (P.divided K hz).2
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hh := inv_eq_of_mul_eq_one_right ((P.phase x).reflection z hz)
  have he : ‖1-conj (P.F x (conj z))‖ = ‖P.F x (conj z)-1‖ := by
    rw [norm_sub_rev,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]
  dsimp only
  rw [hh, he, norm_sub_rev,energy]

end Continuation

end Joint

end Kpz.ThermalPressure
