import Kpz.Profile.WaveSmearRate
import Kpz.Profile.WaveSmearEndpoint
import Kpz.Profile.WaveSmearGram

/-!
# The integral of a difference of paired cuts

Near fusion the two cuts have small overlap away from equal rapidity.
The integral is therefore small in the full tracial norm. This gain
persists for its binomial moments because the second vector in each
moment can be estimated by averaging the two auxiliary channels.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Smear

open Real Set

variable {a b B η : ℝ}

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {i : RowIndex d} {M ρ t y : ℝ} {f : ℝ → ℂ}

structure Window (a b M : ℝ) (f : ℝ → ℂ) : Prop where
  left : -M ≤ a
  right : b ≤ M
  width : b-a ≤ 1
  measurable : Measurable f
  size : ∀ u ∈ Icc a b, ‖f u‖ ≤ 1

lemma Window.abs_le (hw : Window a b M f) {u : ℝ} (hu : u ∈ Icc a b) : |u| ≤ M :=
  _root_.abs_le.mpr ⟨hw.left.trans hu.1,hu.2.trans hw.right⟩

lemma Window.distance (hw : Window a b M f) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : |u-v| ≤ 1 := by
  rw [_root_.abs_le]
  constructor <;> linarith [hw.width,hu.1,hu.2,hv.1,hv.2]

lemma Rate.weighted_size (hr : Rate q i M B ρ) (hw : Window a b M f)
    (ht : |t| ≤ 1) (hy : |y| ≤ 1) {u : ℝ} (hu : u ∈ Icc a b) :
    ‖f u • cutDifference q i u t y ht hy‖ ≤ 2*B := by
  rw [norm_smul,two_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw.size u hu)).trans ?_
  exact (norm_sub_le _ _).trans (add_le_add (hr.size _ _ (hw.abs_le hu) ht)
    (hr.size _ _ (hw.abs_le hu) hy))

lemma Rate.weighted_integrable (hr : Rate q i M B ρ) (hw : Window a b M f)
    (ht : |t| ≤ 1) (hy : |y| ≤ 1) :
    IntegrableOn (fun u => f u • cutDifference q i u t y ht hy) (Icc a b) := by
  have hs := hw.measurable.stronglyMeasurable.smul
    ((pairedCut_measurable q i t ht).sub (pairedCut_measurable q i y hy))
  exact (integrable_const (2*B)).mono' hs.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hu => hr.weighted_size hw ht hy hu)

lemma Rate.weighted_support (hr : Rate q i M B ρ) (hw : Window a b M f)
    (ht : |t| ≤ 1) (hy : |y| ≤ 1) :
    (∫ u in Icc a b, f u • cutDifference q i u t y ht hy) ∈ HL (Iic 0) := by
  intro w h
  rw [← inner_ew_left,← integral_inner (hr.weighted_integrable hw ht hy)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with u
  rw [inner_ew_left]
  apply (show f u • cutDifference q i u t y ht hy ∈ HL (Iic 0) from ?_) w h
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Gate.bn_mem _ _) (Gate.bn_mem _ _))

theorem Rate.weighted_moment (hr : Rate q i M B ρ) (hw : Window a b M f)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (ht : |t| ≤ 1) (hy : |y| ≤ 1)
    (hz : ‖∫ u in Icc a b, f u • cutDifference q i u t y ht hy‖ ≤ 3*B*η)
    (l : ℕ) :
    let z := ∫ u in Icc a b, f u • cutDifference q i u t y ht hy
    ‖⟪z,averaged z l⟫_ℂ‖ ≤ 6*B^2*η / (1+ρ)^l := by
  intro z
  have hm : z ∈ HL (Iic 0) := hr.weighted_support hw ht hy
  rw [← inner_conj_symm,Complex.norm_conj]
  change ‖⟪averaged z l,∫ u in Icc a b, f u • cutDifference q i u t y ht hy⟫_ℂ‖ ≤ _
  rw [← integral_inner (hr.weighted_integrable hw ht hy)]
  calc
    _ ≤ ‖z‖*(B/(1+ρ)^l) + ‖z‖*(B/(1+ρ)^l) := by
      refine integral_bound hw.width (by positivity) ?_
      intro u hu
      rw [inner_smul_right,norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hw.size u hu)).trans ?_
      rw [cutDifference,inner_sub_right]
      exact (norm_sub_le _ _).trans (add_le_add (hr.decay _ _ (hw.abs_le hu) ht z hm l)
        (hr.decay _ _ (hw.abs_le hu) hy z hm l))
    _ ≤ 3*B*η*(B/(1+ρ)^l) + 3*B*η*(B/(1+ρ)^l) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hz (by positivity))
        (mul_le_mul_of_nonneg_right hz (by positivity))
    _ = _ := by ring

end Kpz.Profile.Cut.Smear
