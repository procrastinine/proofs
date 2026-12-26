import Kpz.ThermalPressure.SampledPhase

/-!
# The average over samples as a spectral integral

The squared distance of the vectors of the two lists of a sample is a
spectral integral. Averaging first over the samples replaces the product of
the selected phases by a damped cosine, whose exponent is the loss and whose
argument is the phase of the sampling law.
-/

noncomputable section

open Real Filter MeasureTheory ProbabilityTheory Kpz.Profile Kpz.Profile.Cut
open Kpz.ThermalPressure.Kernel Kpz.ThermalState.Fusion Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Cell
open scoped Topology NNReal ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure
open ThermalTransport
namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : Equilibrium H} {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}
  [MeasurableSpace X] [BorelSpace X] {d : ℕ} {F : RowFamily E e d}
  {Y : Type*}

variable (F) in
/-- The difference of the vectors of the two lists of a sample. -/
def sampledSpin (Q P : Set Y) (i : Y → RowIndex d × Bool) (v : Y → ℝ) (s : Sample Y) : H :=
  wordSpin (fun j : Fin s.1 => F.R (i (s.2 j.val)).1 (v (s.2 j.val)))
      (fun j => F.b (i (s.2 j.val)).1 (v (s.2 j.val))) (positiveList Q P s) -
    wordSpin (fun j : Fin s.1 => F.R (i (s.2 j.val)).1 (v (s.2 j.val)))
      (fun j => F.b (i (s.2 j.val)).1 (v (s.2 j.val))) (negativeList Q P s)

variable [MeasurableSpace Y] {Q P : Set Y} {i : Y → RowIndex d × Bool} {v : Y → ℝ}
  {r : ℝ≥0} {ν : Measure Y} [IsProbabilityMeasure ν]

/-- The cost of the average over the samples, divided by the squared momentum factor. -/
def dampedCost (A : Model E F.operators ρ) (G : RowIndex d → X → ℂ → ℂ) (Q : Set Y)
    (i : Y → RowIndex d × Bool) (v : Y → ℝ) (r : ℝ≥0) (ν : Measure Y) (x : X) : ℝ :=
  (1 - exp (-poissonLoss r ν (RowSum.field G Q i v x)) *
    cos (poissonPhase r ν (RowSum.field G Q i v x))) / ‖A.delta x‖^2

/-- **The average over the samples, weighted by a function of the spectrum.** -/
theorem average_weighted (A : Model E F.operators ρ) (D : Transform ρ e) (he : ‖e‖ = 1)
    (hc : e ∈ E.core) {G : RowIndex d → X → ℂ → ℂ} (hG : RowModel A G) (hq : MeasurableSet Q) (hi : Measurable i) (hv : Measurable v)
    (hs : ∀ y ∈ Q, (i y).2 = true ↔ y ∈ P) {W : X → ℝ} (hW : Measurable W) (hW₀ : ∀ x, 0 ≤ W x)
    (hW₁ : ∀ x, W x ≤ 1) :
    Measurable (fun s : Sample Y =>
      ∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e) ∧
    (∫ s, (∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e) / 2
        ∂sampleLaw r ν) =
      ∫ x, W x*dampedCost A G Q i v r ν x ∂cyclicLaw ρ e ∧
    (Integrable (fun s => ∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e)
        (sampleLaw r ν) →
      Integrable (fun x => W x*dampedCost A G Q i v r ν x) (cyclicLaw ρ e)) := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability _ _ he
  have hu := hG.unit
  have hm := RowSum.field_measurable hG.measurable hq hi hv
  have hj : Measurable (fun z : Sample Y × X =>
      sampleProduct (RowSum.field G Q i v z.2) z.1) := joint_sampleProduct hm
  have hδ : Measurable fun x => ‖A.delta x‖^2 := (A.delta_measurable.norm).pow_const 2
  obtain ⟨f,hf⟩ : ∃ f : Sample Y × X → ℝ, f = fun z =>
      W z.2*(‖1 - sampleProduct (RowSum.field G Q i v z.2) z.1‖^2 / ‖A.delta z.2‖^2) :=
    ⟨_,rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact (hW.comp measurable_snd).mul
      (((measurable_const.sub hj).norm.pow_const 2).div (hδ.comp measurable_snd))
  have hf₀ (z) : 0 ≤ f z := by rw [hf]; exact mul_nonneg (hW₀ _) (by positivity)
  have hd (s : Sample Y) : Integrable (fun x => f (s,x)) (cyclicLaw ρ e) ∧
      ∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e =
        ∫ x, f (s,x) ∂cyclicLaw ρ e := by
    obtain ⟨-,h₁⟩ := spin_density (fun j : Fin s.1 => (i (s.2 j.val)).1)
      (fun j => v (s.2 j.val)) A D he hc hG (positiveList Q P s) (negativeList Q P s)
      (ae_of_all _ fun x => sampled_lists hs x)
    have h₂ : (fun x => W x*‖coeff D (sampledSpin F Q P i v s) x‖^2) =ᵐ[cyclicLaw ρ e]
        fun x => f (s,x) := by
      filter_upwards [h₁] with x hx
      rw [hf]
      exact congrArg (W x * ·) hx
    refine ⟨Integrable.congr ?_ h₂,integral_congr_ae h₂⟩
    have h₃ : Integrable (fun x => ‖coeff D (sampledSpin F Q P i v s) x‖^2) (cyclicLaw ρ e) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
    exact h₃.bdd_mul hW.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hW₀ x)]; exact hW₁ x)
  have hsm : Measurable (fun s : Sample Y =>
      ∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e) := by
    simp only [fun s => (hd s).2]
    exact hfm.stronglyMeasurable.integral_prod_right'.measurable
  have hs₀ (s : Sample Y) :
      0 ≤ ∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e :=
    integral_nonneg fun x => mul_nonneg (hW₀ x) (sq_nonneg _)
  have hl (s : Sample Y) : ENNReal.ofReal
      ((∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e) / 2) =
      ∫⁻ x, ENNReal.ofReal (f (s,x) / 2) ∂cyclicLaw ρ e := by
    rw [(hd s).2,← integral_div]
    exact ofReal_integral_eq_lintegral_ofReal ((hd s).1.div_const 2)
      (ae_of_all _ fun x => div_nonneg (hf₀ _) zero_le_two)
  have hx (x : X) : ∫⁻ s, ENNReal.ofReal (f (s,x) / 2) ∂sampleLaw r ν =
      ENNReal.ofReal (W x*dampedCost A G Q i v r ν x) := by
    have hfx : Measurable (RowSum.field G Q i v x) := hm.comp measurable_prodMk_left
    have hux (y) : ‖RowSum.field G Q i v x y‖ = 1 := RowSum.field_unit hu _ _ _ _ _
    have h₁ := poisson_cost r ν hfx hux
    have h₂ : Integrable (fun s => W x*(‖1 - sampleProduct (RowSum.field G Q i v x) s‖^2
        / 2 / ‖A.delta x‖^2)) (sampleLaw r ν) := by
      refine Integrable.const_mul (Integrable.div_const ?_ _) _
      refine (integrable_const (2:ℝ)).mono' (((measurable_const.sub
        (measurable_sampleProduct hfx)).norm.pow_const 2).div_const 2).aestronglyMeasurable
        (.of_forall fun s => ?_)
      have h₃ := norm_sub_le (1:ℂ) (sampleProduct (RowSum.field G Q i v x) s)
      rw [norm_one,norm_sampleProduct hux] at h₃
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (1 - sampleProduct (RowSum.field G Q i v x) s)]
    have h₄ : W x*dampedCost A G Q i v r ν x = ∫ s, W x*(‖1 - sampleProduct
        (RowSum.field G Q i v x) s‖^2 / 2 / ‖A.delta x‖^2) ∂sampleLaw r ν := by
      rw [integral_const_mul,integral_div,h₁]
      rfl
    rw [h₄,ofReal_integral_eq_lintegral_ofReal h₂ (ae_of_all _ fun s =>
      mul_nonneg (hW₀ x) (by positivity))]
    refine lintegral_congr fun s => ?_
    rw [hf]
    congr 1
    ring
  have hm₂ : Measurable fun z : Sample Y × X => ENNReal.ofReal (f z / 2) :=
    (hfm.div_const 2).ennreal_ofReal
  have hdm : Measurable (dampedCost A G Q i v r ν) := by
    have h₁ : Measurable fun x => ∫ y, RowSum.field G Q i v x y ∂ν :=
      hm.stronglyMeasurable.integral_prod_right'.measurable
    unfold dampedCost poissonLoss poissonPhase
    exact (measurable_const.sub ((measurable_const.mul (measurable_const.sub
      (Complex.measurable_re.comp h₁))).neg.exp.mul (measurable_const.mul
        (Complex.measurable_im.comp h₁)).cos)).div hδ
  have hd₀ (x) : 0 ≤ W x*dampedCost A G Q i v r ν x := by
    have h₁ : 0 ≤ poissonLoss r ν (RowSum.field G Q i v x) :=
      poissonLoss_nonneg r ν (fun y => RowSum.field_unit hu _ _ _ _ _)
    refine mul_nonneg (hW₀ x) (div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _))
    have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₁)
    have h₃ := Real.exp_pos (-poissonLoss r ν (RowSum.field G Q i v x))
    nlinarith [Real.cos_le_one (poissonPhase r ν (RowSum.field G Q i v x))]
  have hswap : ∫⁻ s, ENNReal.ofReal
      ((∫ x, W x*‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e) / 2) ∂sampleLaw r ν =
      ∫⁻ x, ENNReal.ofReal (W x*dampedCost A G Q i v r ν x) ∂cyclicLaw ρ e := by
    simp only [hl,← hx]
    exact lintegral_lintegral_swap hm₂.aemeasurable
  refine ⟨hsm,?_,fun h => ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => div_nonneg (hs₀ s) zero_le_two)
      (hsm.div_const 2).aestronglyMeasurable,hswap,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hd₀) (hW.mul hdm).aestronglyMeasurable]
  · refine ⟨(hW.mul hdm).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hd₀),← hswap,
      ← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => div_nonneg (hs₀ s) zero_le_two)]
    exact (h.div_const 2).2

/-- **The average over the samples.** -/
theorem average_distance (A : Model E F.operators ρ) (D : Transform ρ e) (he : ‖e‖ = 1)
    (hc : e ∈ E.core) {G : RowIndex d → X → ℂ → ℂ} (hG : RowModel A G) (hq : MeasurableSet Q) (hi : Measurable i) (hv : Measurable v)
    (hs : ∀ y ∈ Q, (i y).2 = true ↔ y ∈ P) :
    Measurable (fun s : Sample Y => ‖sampledSpin F Q P i v s‖^2) ∧
    (∫ s, ‖sampledSpin F Q P i v s‖^2 / 2 ∂sampleLaw r ν) =
      ∫ x, dampedCost A G Q i v r ν x ∂cyclicLaw ρ e ∧
    (Integrable (fun s => ‖sampledSpin F Q P i v s‖^2) (sampleLaw r ν) →
      Integrable (dampedCost A G Q i v r ν) (cyclicLaw ρ e)) := by
  have h := average_weighted (r := r) (ν := ν) A D he hc hG hq hi hv hs (W := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have h₁ (s : Sample Y) : ∫ x, ‖coeff D (sampledSpin F Q P i v s) x‖^2 ∂cyclicLaw ρ e =
      ‖sampledSpin F Q P i v s‖^2 := by
    obtain ⟨h₂,-⟩ := spin_density (fun j : Fin s.1 => (i (s.2 j.val)).1)
      (fun j => v (s.2 j.val)) A D he hc hG (positiveList Q P s) (negativeList Q P s)
      (ae_of_all _ fun x => sampled_lists hs x)
    exact (L2_norm_sq _).symm.trans (congrArg (·^2) (coeff_isometry D h₂))
  simpa only [one_mul,h₁] using h

end Joint
end Kpz.ThermalPressure
