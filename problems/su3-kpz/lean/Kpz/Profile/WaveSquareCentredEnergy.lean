module

public import Kpz.Profile.WaveSquareRandomEnergy
public import Kpz.Profile.WaveSquareAngularSample
public import Kpz.Profile.WaveSquareSampleMean

/-!
# Angular energy of the centred trace

On translating the second angle by the first, the chord in the divided
difference depends only on the increment. This converts a scalar
variance into the integrated variance of the random projection.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Set

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Disk

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {n : ℕ} [NeZero n] {μ : Measure (Table n)} [IsProbabilityMeasure μ]

lemma chord_phase (a t : ℝ) :
    ‖mode 1 (phase (a+t))-mode 1 (phase a)‖ = ‖Complex.exp (Complex.I*t)-1‖ := by
  have he : mode 1 (phase (a+t)) = mode 1 (phase a) * Complex.exp (Complex.I*t) := by
    rw [mode_phase,mode_phase,Complex.ofReal_add,spectral,spectral,Complex.ofReal_one,
      mul_one,mul_add,Complex.exp_add,neg_mul]
  rw [he,← mul_sub_one,norm_mul,active_norm,one_mul]

omit [IsProbabilityMeasure μ] in
lemma trace_residual {A : Table n} (hA : A.Factorization) {c : Kernels}
    (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
      2 * mode 1 y * (kernelMean μ (Table.loop 1) (mode 1 x,mode 1 y) - 1)) (a t : ℝ) :
    ‖Complex.exp (Complex.I*t)-1‖ * ‖(sample A - c) (phase a,phase (a+t))‖ =
      2 * ‖tracePoint μ a t A‖ := by
  have he (x : Point) :
      Table.observation 1 (mode 1 x,mode 1 x) A = 1 := by
    rw [Table.observation,← hA.back,hA.unit,normalized,trace_one,Fintype.card_fin,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  rw [← chord_phase a,← norm_mul,ContinuousMap.sub_apply,mul_sub,sample_value hA,he,hc,
    ← mul_sub,sub_sub_sub_cancel_right,norm_mul,norm_mul,Complex.norm_ofNat,active_norm,mul_one,
    mode_phase,mode_phase,Complex.ofReal_add]
  rfl

variable (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization) {c : Kernels}
  (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
    2 * mode 1 y * (kernelMean μ (Table.loop 1) (mode 1 x,mode 1 y) - 1))

include hc in
lemma variance_off (a t : ℝ) (ht : t ≠ 0) (ht' : |t| ≤ π) :
    (∫ A, ‖(sample A - c) (phase a,phase (a+t))‖^2 ∂μ) =
      Angular.energy (centred h hf a) t := by
  have hd : ‖Complex.exp (Complex.I*t)-1‖ ≠ 0 := by
    intro he
    have hu := Angular.chord ht'
    rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
    exact (not_le_of_gt (by positivity)) hu
  rw [Angular.energy,div_pow,mul_pow,centred_square,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards [hf] with A hA
  apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
  rw [mul_comm,← mul_pow,trace_residual hA hc,mul_pow]

omit [NeZero n] in
lemma difference_integrable (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization) (c : Kernels) :
    Integrable (fun A => ‖sample A - c‖^2) μ := by
  refine (((sample_square h hf).add (integrable_const (‖c‖^2))).const_mul 2).mono'
    ((sample_measurable.sub measurable_const).aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with A
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  change _ ≤ 2 * (‖sample A‖^2 + ‖c‖^2)
  nlinarith [sq_nonneg (‖sample A‖ - ‖c‖)]

include hc in
theorem angular_variance :
    (2*π)^2 * (∫ A, ‖residual c A‖^2 ∂μ) =
      ∫ a in Ioc (-π) π, ∫ t in Ioc (-π) π, Angular.energy (centred h hf a) t := by
  refine (translated_energy (f:=fun A => sample A-c) (sample_measurable.sub measurable_const)
    (difference_integrable h hf c)).trans ?_
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne (0:ℝ))]
    with t ht ht'
  exact variance_off h hf hc a t ht' (abs_le.mpr ⟨ht.1.le,ht.2⟩)

end Kpz.Profile.UniformColour.Certificate.Square.Circle
