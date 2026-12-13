import Kpz.Profile.WaveLag

/-!
# Integrating the spectral formula for a row

A vector integral commutes with the spectral transform. To interpret
the answer at individual spectral points, test against characteristic
functions first. This permits a different exceptional set of points
for each rapidity.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


namespace ChargeSpectrum

variable {D : ChargeSpectrum q κ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {x : X → Hs d}

lemma integral_mem (hi : Integrable x μ) (hx : ∀ u, x u ∈ D.space) :
    ∫ u, x u ∂μ ∈ D.space := by
  let T := D.space.subtypeL.comp D.projection
  have h : (∫ u, x u ∂μ) = T (∫ u, x u ∂μ) := by
    rw [← T.integral_comp_comm hi]
    exact integral_congr_ae (.of_forall fun u => by
      change x u = (D.projection (x u)).val
      rw [D.projection_of_mem (hx u)])
  rw [h]
  exact (D.projection _).property

variable [IsMarkovKernel κ] [IsFiniteMeasure μ] {F : X → ℝ × Ω → ℂ}

theorem integral_coefficient (hi : Integrable x μ)
    (hm : Measurable (Function.uncurry F)) {C : ℝ} (hb : ∀ u p, ‖F u p‖ ≤ C)
    (hv : ∀ u, ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (x u) p = F u p) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (∫ u, x u ∂μ) p = ∫ u, F u p ∂μ := by
  let ν := brillouin ⊗ₘ κ
  have hr (ν' : Measure (ℝ × Ω)) [IsFiniteMeasure ν'] :
      Integrable (Function.uncurry F) (μ.prod ν') :=
    (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun p => hb _ _)
  have hl : Integrable (⇑(D.coefficient (∫ u, x u ∂μ))) ν :=
    (Lp.memLp _).integrable (by norm_num)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hl.integrableOn)
    (fun _ _ _ => (hr ν).integral_prod_right.integrableOn) ?_
  intro s hs hν
  let g := indicatorConstLp 2 hs hν.ne (1:ℂ)
  have hh (y : Lp ℂ 2 ν) : (∫ p in s, y p ∂ν) = ⟪g,y⟫_ℂ := by
    rw [show g = indicatorConstLp 2 hs hν.ne (1:ℂ) by rfl,
      L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ]
    simp [RCLike.inner_apply,ν]
  have hD : Integrable (fun u => D.coefficient (x u)) μ :=
    D.coefficient.integrable_comp hi
  rw [hh,← D.coefficient.integral_comp_comm hi,← integral_inner hD,
    ← integral_integral_swap (hr (ν.restrict s))]
  apply integral_congr_ae
  filter_upwards with u
  rw [← hh]
  exact integral_congr_ae (ae_restrict_of_ae (hv u))

end ChargeSpectrum
end Kpz.Profile.Cut
