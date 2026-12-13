import Kpz.Profile.ScatterGaugeTemporalAmount

/-!
# Recovering the signed phase integral

The imaginary part of the centered estimator equals the negative
temporal shear increment plus the deterministic displacement. All
coefficients are kept before exponentiation.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

def increment (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (M ε s : ℝ) (w : ℝ × Ω) :=
  (∫ p in upper, residual C d ε s p * J.phase w (timeMark a M p))/ε^2

lemma residual_phase_integrable (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) (M : ℝ) (w : ℝ × Ω) :
    IntegrableOn (fun p => residual C d ε s p * J.phase w (timeMark a M p)) upper := by
  have hm : Measurable (fun p => J.phase w (timeMark a M p)) :=
    J.measurable_phase.comp (measurable_const.prodMk (measurable_timeMark a M))
  refine (residual_plain he hε hs C d).abs.mono'
    ((residual_measurable C d ε s).mul hm).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (J.phase_bound _ _)

def estimate (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (N ε s : ℝ) (w : ℝ × Ω) (p : Place) :=
  -(residual C d ε s p * J.phase w (timeMark a (N*ε) p)/ε^2) +
    residual C d ε s p * scaledVariance a (N*ε) p * N^2 * (Abel.phase w.1).im

lemma estimate_integrable (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) (w : ℝ × Ω)
    (hM : 8 ≤ N*ε ∧ (d:ℝ) ≤ N*ε) :
    IntegrableOn (estimate J C a N ε s w) upper :=
  ((residual_phase_integrable J C a he hε hs _ w).div_const _).neg.add
    (((component_integrable C a he hε hs hM.1 hM.2).mul_const _).mul_const _)

lemma estimate_value (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) (w : ℝ × Ω)
    (hM : 8 ≤ N*ε ∧ (d:ℝ) ≤ N*ε) :
    (∫ p in upper, estimate J C a N ε s w p) =
      -increment J C a (N*ε) ε s w + component C a (N*ε) ε s*N^2*(Abel.phase w.1).im := by
  unfold estimate component increment
  have hl : IntegrableOn (fun p => -(residual C d ε s p *
      J.phase w (timeMark a (N*ε) p)/ε^2)) upper :=
    ((residual_phase_integrable J C a he hε hs _ w).div_const _).neg
  rw [integral_add hl
    (((component_integrable C a he hε hs hM.1 hM.2).mul_const _).mul_const _),
    integral_neg,integral_div,integral_mul_const,integral_mul_const]

lemma shearRaw_im (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (f : Family e η) (hs : |s| ≤ 1) (hn : 0 < N) (w : ℝ × Ω) (p : Place) :
    slabTail 1 p * (shearRaw J C a e N s p w).im =
      upper.indicator (fun p => (∑ i, estimate J C a N (e i) s w p)/m) p := by
  by_cases hp : p ∈ zone
  · have hm := f.count_pos
    rw [slabTail,indicator_of_mem (show p.1 ∈ Icc (1/4:ℝ) 4 from hp),one_mul,
      indicator_of_mem (zone_upper hp),shearRaw,raw,Complex.im_sum,Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := f.pos i
    have hv := mark_variance_pos S.two_le (timeMark a (N*e i) p)
    rw [Fintype.sum_unique,Complex.im_ofReal_mul,Complex.sub_im,←Complex.ofReal_inv,
      Complex.im_ofReal_mul,Complex.sub_im,Complex.sub_im,Complex.one_im]
    simp only [temporalMarks,temporalCoeffs,estimate,scaledVariance,JointRows.phase,tail]
    field_simp
    ring
  rw [slabTail,indicator_of_notMem (show p.1 ∉ Icc (1/4:ℝ) 4 from hp),zero_mul,zero_mul]
  by_cases h : p ∈ upper
  · have hz (i : Fin m) : residual C d (e i) s p = 0 :=
      not_ne_iff.mp (mt (clipped (f.pos i) ((f.small i).trans f.limit) hs h) hp)
    simp [indicator_of_mem h,estimate,hz]
  rw [indicator_of_notMem h]

lemma average_value (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (f : Family e η) (hs : |s| ≤ 1) (hn : 0 < N) (w : ℝ × Ω)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) :
    averageRaw J C a e N s w = (∑ i, (-increment J C a (N*e i) (e i) s w +
      component C a (N*e i) (e i) s*N^2*(Abel.phase w.1).im))/m := by
  rw [averageRaw,reference_integral]
  simp_rw [shearRaw_im J C a f hs hn w]
  rw [integral_indicator measurable_upper,integral_div,integral_finsetSum _ fun i _ =>
    estimate_integrable J C a (f.pos i) ((f.small i).trans f.limit) hs w (hM i)]
  exact congrArg (·/(m:ℝ)) (Finset.sum_congr rfl fun i _ =>
    estimate_value J C a (f.pos i) ((f.small i).trans f.limit) hs w (hM i))

end Kpz.Profile.Gauge.Shear
