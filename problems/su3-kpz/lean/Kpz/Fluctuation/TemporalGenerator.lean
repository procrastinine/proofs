import Kpz.Fluctuation.TemporalRows

/-!
# The regularized time generator

At fixed cutoff the generator is an integral of imaginary parts of
row eigenvalues. Taking the difference of the two orientations
gives precisely this imaginary part. The absolute integral of the
weight bounds each term uniformly in system size.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

open Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
open Kpz.ZeroMomentum

variable [IsMarkovKernel κ] {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {hS : IsDefiningSU S} {J : JointRows hS q Q κ}
  {C : Cutoff} {ε t : ℝ} {B : ℝ}

omit [IsMarkovKernel κ] in
lemma signed_integrable (J : JointRows hS q Q κ) (C : Cutoff) (M : ℝ)
    (i : Fin (d-1)) (b : Bool) (w : ℝ × Ω) :
    IntegrableOn (fun p => (unitWeight C d p:ℂ) *
      J.signed w (label i b M p).1 (label i b M p).2) Shear.upper := by
  have hm : Measurable (fun p => J.signed w (label i b M p).1 (label i b M p).2) :=
    J.signed_measurable.comp (measurable_const.prodMk (measurable_label i b M))
  refine (unit_integrable C d).abs.mono'
    ((Complex.continuous_ofReal.measurable.comp (shape_measurable C d)).aestronglyMeasurable.mul
      hm.aestronglyMeasurable) (.of_forall fun p => ?_)
  simp only [norm_mul,J.signed_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rfl

lemma extract_imaginary (z : ℂ) :
    (-Complex.I/2) * (z + (-1)*conj z) = (z.im:ℂ) := by
  apply Complex.ext <;> simp; ring

omit [IsMarkovKernel κ] in
lemma phase_as_average (J : JointRows hS q Q κ) (C : Cutoff) (i : Fin (d-1))
    (ε : ℝ) (N : ℕ) (w : ℝ × Ω) :
    (-Complex.I/2) * (averagedRow J C ε i true N w +
      (-1)*averagedRow J C ε i false N w) =
    (phaseIntegral J i (N*ε) (unitWeight C d) w:ℂ) := by
  unfold averagedRow phaseIntegral
  rw [neg_one_mul,← sub_eq_add_neg,← integral_sub
    (signed_integrable J C _ i true w) (signed_integrable J C _ i false w),
    ← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with p
  simp only [label,JointRows.signed,Bool.false_eq_true,↓reduceIte,JointRows.phase,
    Complex.ofReal_mul,← mul_sub,mul_left_comm (-Complex.I/2)]
  simp only [sub_eq_add_neg,← neg_one_mul (conj _),extract_imaginary]

theorem phase_preserves (hJ : J.Physical) (C : Cutoff) (he : 0 < ε)
    (i : Fin (d-1)) :
    Preserves J.spectrum (fun N w => (phaseIntegral J i (N*ε) (unitWeight C d) w:ℂ)) := by
  refine ((Preserves.const _ (-Complex.I/2)).mul
    ((average_preserves hJ C he i true).add ((Preserves.const _ (-1)).mul
      (average_preserves hJ C he i false)))).congr (phase_as_average _ _ _ _)

omit [IsMarkovKernel κ] in
lemma phase_bound (J : JointRows hS q Q κ) (C : Cutoff) (i : Fin (d-1))
    (M : ℝ) (w : ℝ × Ω) :
    ‖phaseIntegral J i M (unitWeight C d) w‖ ≤ ∫ p in Shear.upper, |unitWeight C d p| := by
  refine norm_integral_le_of_norm_le (unit_integrable C d).abs (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (J.phase_bound _ _)

omit [IsMarkovKernel κ] in
lemma oneTime_bound (J : JointRows hS q Q κ) (C : Cutoff) (ε t : ℝ) (N : ℕ) (w : ℝ × Ω) :
    ‖(oneTime J C N ε t w:ℂ) * Complex.I‖ ≤
      ∑ _ : Fin (d-1), ‖t/ε^3‖ * ∫ p in Shear.upper, |unitWeight C d p| := by
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (phase_bound _ _ _ _ _) (norm_nonneg _)

theorem oneTime_preserves (hJ : J.Physical) (C : Cutoff) (he : 0 < ε) (t : ℝ) :
    Preserves J.spectrum (fun N => signalPhase (oneTime J C N ε t)) := by
  let f := fun (i : Fin (d-1)) (N : ℕ) w =>
    ((t/ε^3:ℝ):ℂ) * (phaseIntegral J i (N*ε) (unitWeight C d) w:ℂ)
  have hf : ∀ i ∈ univ, Preserves J.spectrum (f i) :=
    fun i _ => (Preserves.const _ _).mul (phase_preserves hJ C he i)
  have ha := (Preserves.sum univ hf).mul (Preserves.const _ Complex.I)
  have hb : Preserves J.spectrum (fun N w => (oneTime J C N ε t w:ℂ) * Complex.I) :=
    ha.congr fun N w => by simp only [oneTime,Complex.ofReal_sum,Complex.ofReal_mul,f]
  refine hb.exp hJ.surjective (fun N => ?_)
    (oneTime_bound J C ε t)
  · refine (Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ ?_)).mul_const _
    exact fun i _ => (phaseIntegral_measurable J i _ (shape_measurable C d)).const_mul _

end Kpz.Fluctuation
