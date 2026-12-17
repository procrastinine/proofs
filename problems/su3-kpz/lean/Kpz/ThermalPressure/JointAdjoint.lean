import Kpz.ThermalPressure.JointCoefficient
import Kpz.ThermalPressure.JointPhase

/-!
# Real and adjoint rows on the cyclic coordinates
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
variable (P : Continuation A D r b)

lemma coeff_row (u : ℝ) :
    ∀ᵐ x ∂cyclicLaw ρ e, coeff D (R (r u) e) x = P.F x u := by
  rw [← A.action]
  filter_upwards [coeff_eval D (A.row (r u)),P.real u] with x hx hr
  exact hx.trans hr.symm

lemma coeff_adjoint (v : H) (u : ℝ) :
    ∀ᵐ x ∂cyclicLaw ρ e, coeff D ((R (r u)).adjoint v) x = conj (P.F x u) * coeff D v x := by
  rw [← A.action,← ContinuousLinearMap.star_eq_adjoint,← map_star]
  filter_upwards [coeff_mul D v (star (A.row (r u))),P.real u] with x hx hr
  rw [hx,hr]
  rfl

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma reverse_kernel (A : Model E R ρ) (r : ℝ → ι)
    (K : StripKernel (fun u v => ⟪(R (r u)).adjoint e,(R (r v)).adjoint e⟫_ℂ)) :
    Nonempty (StripKernel (fun u v => ⟪R (r u) e,R (r v) e⟫_ℂ)) := by
  have h (u v : ℝ) : Commute (R (r u)).adjoint (R (r v)).adjoint.adjoint := by
    rw [ContinuousLinearMap.adjoint_adjoint,← ContinuousLinearMap.star_eq_adjoint,
      ← A.action,← A.action,← map_star]
    exact (Commute.all _ _).map ρ
  have hk := K.adjoint (T := fun u => (R (r u)).adjoint) h
  simp only [ContinuousLinearMap.adjoint_adjoint] at hk
  exact ⟨hk⟩

lemma row_version (K : StripKernel (fun u v => ⟪(R (r u)).adjoint e,(R (r v)).adjoint e⟫_ℂ)) :
    ∃ U : AnalyticVersion (fun u => coeff D (R (r u) e)) strip,
      U.path = fun y => P.F y.2 y.1 := by
  obtain ⟨K'⟩ := reverse_kernel A r K
  obtain ⟨W⟩ := K'.extend (coeff D)
  have h : ∀ᵐ x ∂cyclicLaw ρ e, EqOn (fun z => W.path (z,x)) (P.F x) strip := by
    filter_upwards [W.analytic_path,ae_all_iff.mpr fun u : ℚ => P.coeff_row u,
      ae_all_iff.mpr fun u : ℚ => W.version _ (strip_real u)] with x hx hr hv
    refine rational_identity hx (P.phase x).analytic strip_open strip_preconnected (strip_real 0)
      (fun u _ => ?_)
    rw [← hv u,W.real _ (strip_real _)]
    exact hr u
  exact ⟨⟨W.value,_,W.analytic,W.real,P.measurable.comp measurable_swap,
    fun z hz => (W.version z hz).trans (h.mono fun x hx => hx hz),
      ae_of_all _ fun x => (P.phase x).analytic⟩,rfl⟩

end Continuation

end Joint

end Kpz.ThermalPressure
