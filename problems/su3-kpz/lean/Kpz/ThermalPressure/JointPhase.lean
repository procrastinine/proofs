import Kpz.ThermalPressure.JointGradient
import Kpz.Profile.WaveStripMeasurable

/-!
# Jointly measurable thermal phases and their analytic cut representatives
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

/-- The multiplier has an analytic version on the entire open strip.
The cut vector gives its increment divided by the momentum factor. -/
structure Continuation (A : Model E R ρ) (D : Transform ρ e)
    (r : ℝ → ι) (b : ℝ → cyclicSpace ρ e) where
  V : AnalyticVersion (fun u => D.transform (b u)) strip
  F : X → ℂ → ℂ
  phase : ∀ x, PhasePath (F x)
  measurable : Measurable (Function.uncurry F)
  increment : ∀ z ∈ strip, ∀ᵐ x ∂cyclicLaw ρ e,
    1 - F x z = (1 - A.space (-1) x) * V.value z x
  real : ∀ u : ℝ, ∀ᵐ x ∂cyclicLaw ρ e, F x u = A.row (r u) x

theorem Model.continuation (A : Model E R ρ) (D : Transform ρ e)
    (hg : ∀ u, e - R (r u) e = (b u : H) - E.T (-1) (b u : H))
    (K : StripKernel (fun u v => ⟪b u,b v⟫_ℂ)) :
    Nonempty (Continuation A D r b) := by
  classical
  let : CompleteSpace (cyclicSpace ρ e) := (cyclicSpace_closed _ _).completeSpace_coe
  obtain ⟨V⟩ := K.extend D.transform.toContinuousLinearMap
  let f (x : X) (z : ℂ) := 1 - (1 - A.space (-1) x) * V.path (z,x)
  have ha (u : ℝ) : ∀ᵐ x ∂cyclicLaw ρ e, f x u = A.row (r u) x := by
    filter_upwards [V.version _ (strip_real u), A.gradient D (hg u)] with x hx hr
    dsimp only [f]
    rw [← hx, V.real u (strip_real _)]
    change 1 - (1 - A.space (-1) x) * D.transform (b u) x = _
    rw [← hr, sub_sub_cancel]
  have hp : ∀ᵐ x ∂cyclicLaw ρ e, PhasePath (f x) := by
    filter_upwards [V.analytic_path,ae_all_iff.mpr fun u : ℚ => ha u] with x hx hr
    refine phase_path (analyticOnNhd_const.sub (analyticOnNhd_const.mul hx)) fun u => ?_
    rw [hr u]
    exact unitary_value ρ A.faithful (by rw [A.action]; exact A.unit _) x
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let F (x : X) (z : ℂ) := if x ∈ N then 1 else f x z
  have h : ∀ᵐ x ∂cyclicLaw ρ e, x ∉ N := by simpa [ae_iff] using hn
  refine ⟨⟨V,F,?_,?_,?_,?_⟩⟩
  · intro x
    by_cases hx : x ∈ N
    · simp only [F,ite_eq_left hx]
      exact phase_path analyticOnNhd_const (fun _ => norm_one)
    simp only [F,ite_eq_right hx]
    exact Classical.byContradiction (fun h' => hx (hN h'))
  · exact Measurable.ite (hm.preimage measurable_fst) measurable_const
      (measurable_const.sub ((measurable_const.sub
        ((A.space (-1)).continuous.measurable.comp measurable_fst)).mul
          (V.measurable.comp measurable_swap)))
  · intro z hz
    filter_upwards [h,V.version z hz] with x hx hv
    simp [F,hx,f,← hv]
  · intro u
    filter_upwards [h,ha u] with x hx hu
    simp [F,hx,hu]

end Joint

end Kpz.ThermalPressure
