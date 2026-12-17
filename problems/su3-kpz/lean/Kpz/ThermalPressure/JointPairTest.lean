import Kpz.ThermalPressure.JointAdjoint
import Kpz.ThermalPressure.JointNorm

/-!
# Testing a conjugate pair by the corresponding two-variable kernel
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

def pair (z : ℂ) (x : X) := P.F x z * P.F x (conj z)

lemma pair_unit (hz : z ∈ strip) (x : X) : ‖P.pair z x‖ = 1 := by
  have h := congrArg norm ((P.phase x).reflection z hz)
  rw [norm_mul,Complex.norm_conj,norm_one] at h
  rw [pair,norm_mul]
  exact h

lemma pair_measurable (z : ℂ) : Measurable (P.pair z) :=
  (P.measurable_value _).mul (P.measurable_value _)

lemma pair_test (hz : z ∈ strip) {Y : cyclicSpace ρ e}
    (hy : ∀ᵐ p ∂cyclicLaw ρ e, D.transform Y p = P.pair z p)
    (K₀ : StripKernel (fun u v => ⟪(R (r u)).adjoint e,(R (r v)).adjoint e⟫_ℂ))
    {x : H} (K₁ : StripKernel (fun u v => ⟪(R (r u)).adjoint x,(R (r v)).adjoint x⟫_ℂ))
    (K : StripKernel (fun u v => ⟪x,R (r v) (R (r u) e)⟫_ℂ)) :
    K.K z (conj z) = ⟪x,Y.val⟫_ℂ := by
  obtain ⟨U,hU⟩ := P.row_version K₀
  obtain ⟨V⟩ := K₁.extend (coeff D)
  have he (u v : ℝ) : ⟪x,R (r v) (R (r u) e)⟫_ℂ = ⟪V.value v,U.value u⟫_ℂ := by
    rw [V.real _ (strip_real _),U.real _ (strip_real _)]
    have hm : R (r u) e ∈ cyclicSpace ρ e := by
      rw [← A.action]
      exact cyclicSpace_invariant _ _ _ _ (cyclicSpace_generator _ _)
    rw [inner_coeff D _ hm,ContinuousLinearMap.adjoint_inner_left]
  have hh := K.pair U.analytic V.analytic he z hz _ (strip_conj hz)
  rw [starRingEnd_self_apply] at hh
  have hp := U.pair_inner V hz (coeff D x) (D.transform Y)
    (fun p => by rw [hU]; exact (P.phase p).analytic)
    (fun v => by rw [hU]; exact P.coeff_adjoint x v)
    (by rw [hU]; exact hy)
  rw [hh,hp,← coeff_mem D Y.2,inner_coeff D _ Y.2]

end Continuation

end Joint

end Kpz.ThermalPressure
