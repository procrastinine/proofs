import Kpz.ThermalPressure.JointPhase

/-!
# Norm identities for the cut and the momentum factor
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

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
lemma square_integral {μ : Measure X} (v : Lp ℂ 2 μ) :
    ∫ x, ‖v x‖^2 ∂μ = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)

def Model.delta (A : Model E R ρ) (x : X) := 1 - A.space (-1) x

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma Model.delta_le (A : Model E R ρ) (x : X) : ‖A.delta x‖ ≤ 2 := by
  have hu : ‖A.space (-1) x‖ = 1 :=
    unitary_value ρ A.faithful (by rw [A.shift]; exact spatial_unitary _ _) x
  exact (norm_sub_le _ _).trans (by rw [norm_one,hu]; norm_num)

omit [CompactSpace X] [T2Space X] in
lemma Model.delta_measurable (A : Model E R ρ) : Measurable A.delta :=
  measurable_const.sub (A.space (-1)).continuous.measurable

namespace Continuation

variable (P : Continuation A D r b)

lemma sq_integrable (z : ℂ) :
    Integrable (fun x => ‖P.V.value z x‖^2) (cyclicLaw ρ e) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp (P.V.value z)).aestronglyMeasurable).mp (Lp.memLp _)

lemma norm_sq (K : StripKernel (fun u v => ⟪b u,b v⟫_ℂ)) (hz : z ∈ strip) :
    ‖P.V.value z‖^2 = ‖K.K (conj z) z‖ := by
  rw [complex_pair D K P.V hz hz, inner_self_eq_norm_sq_to_K, norm_pow]
  simp

lemma sq_pair (K : StripKernel (fun u v => ⟪b u,b v⟫_ℂ)) (hz : z ∈ strip) :
    ∫ x, (‖P.V.value z x‖^2 + ‖P.V.value (conj z) x‖^2) ∂cyclicLaw ρ e =
      ‖K.K (conj z) z‖ + ‖K.K z (conj z)‖ := by
  rw [integral_add (P.sq_integrable z) (P.sq_integrable _), square_integral, square_integral,
    P.norm_sq K hz,P.norm_sq K (strip_conj hz),starRingEnd_self_apply]

lemma measurable_value (z : ℂ) : Measurable fun x => P.F x z :=
  P.measurable.comp (measurable_id.prodMk measurable_const)

end Continuation

end Joint

end Kpz.ThermalPressure
