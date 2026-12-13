import Kpz.Profile.WaveMultiplier
import Kpz.Profile.WaveAbel

/-!
# Conditioning a common multiplier representation on momentum

A translation-invariant operator on the chain has a canonical action in
each momentum fibre where its Abel limits exist. If the operator acts as
a multiplier in a spectral representation of the charge, the conditional
mean of this multiplier coincides with the corresponding fibre matrix
element almost everywhere. Both sides have the same Fourier coefficients.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {D : ChargeSpectrum q κ} {M : Hs d →L[ℂ] Hs d} {F : ℝ × Ω → ℂ}

theorem Diagonal.conditional [IsMarkovKernel κ] (g : Diagonal D M F)
    (hm : Measurable F) (hu : ∀ z, ‖F z‖ = 1) (hf : ∀ k, Fibred k M)
    {a : Kf d} (ha : (a:Hs d) = qv q 0) :
    ∀ᵐ k ∂brillouin, (∫ z, F (k,z) ∂κ k) = ⟪a,fibOp M k a⟫_ℂ := by
  have hm' : Measurable (fun k => ∫ z, F (k,z) ∂κ k) :=
    by
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_kernel_prod_right
      exact hm.stronglyMeasurable
  have hb (k : ℝ) : ‖∫ z, F (k,z) ∂κ k‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
    exact .of_forall fun z => (hu _).le
  have hg : Measurable (fun k => ⟪a,fibOp M k a⟫_ℂ) :=
    fibre_measurable (B := fun _ => M) a a
      (fun _ => stronglyMeasurable_const) measurable_id hf
  have hc (k : ℝ) : ‖⟪a,fibOp M k a⟫_ℂ‖ ≤ ‖a‖ * (‖M‖ * ‖a‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((fibOp M k).le_opNorm a).trans (mul_le_mul_of_nonneg_right
        (norm_fibOp_le M k) (norm_nonneg _))) (norm_nonneg _))
  refine unique_brillouin hm' hg hb hc ?_
  intro j
  have hi : Integrable (fun p : ℝ × Ω => Fibre.ph p.1 j * F p) (brillouin ⊗ₘ κ) := by
    refine (integrable_const (1:ℝ)).mono'
      (((Fibre.continuous_ph j).measurable.comp measurable_fst).mul hm).aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_mul,Fibre.norm_ph,hu,one_mul]
  rw [fibre_coefficient a a hf,ha,← g.coefficient (hf 0).1 j,Measure.integral_compProd hi]
  exact integral_congr_ae (.of_forall fun k => (integral_const_mul _ _).symm)

end Kpz.Profile.Cut
