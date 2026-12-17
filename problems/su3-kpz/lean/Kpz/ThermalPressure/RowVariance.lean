import Kpz.ThermalPressure.RowSquare
import Kpz.ThermalPressure.BandPhase

/-!
# Thermal band variance and smooth tests of the frequency difference
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}
attribute [local irreducible] stripPhase

open ThermalHierarchy
variable {site : RowIndex d} {c : Flows}

def momentPrice (μ : Measure Ω) (d r : ℕ) (c : Flows) (M B U : ℝ) :=
  2 * frequencyCost μ B c r +
    μ.real Set.univ * (2 * ((3*d*π)*U / M^(2+r))^2)

namespace Window

variable (hw : Window μ F M R D T B)
include hw

lemma variance (c : Flows) (hi : site ∈ rowSupport d M)
    {U : ℝ} (hu : 0 ≤ U) (hm : 2 ≤ M) (ha : BandBound M U r (bandDensity P W r C M)) :
    Measurable (deviation F site c P W r C M) ∧
    Integrable (fun w => deviation F site c P W r C M w ^ 2) μ ∧
    (∫ w, deviation F site c P W r C M w ^ 2 ∂μ) ≤ momentPrice μ d r c M B U := by
  obtain ⟨hf,hg,hh⟩ := (hw.energy site hi).frequency_square hw.aperture
    (hw.regular site).lift c r
  let b := (3*d*π)*U / M^(2+r)
  have hb : Measurable (band F P W r C M) :=
    measurable_weighted _ ha.measurable (angle_measurable hw.regular)
  have he w : deviation F site c P W r C M w ^ 2 ≤
      2 * frequency (F site) c r w ^ 2 + 2 * b ^ 2 := by
    have hq : |band F P W r C M w| ≤ b := ha.supremum hm hu (angle_bound hw.regular) w
    have hk := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at hk
    unfold deviation
    nlinarith [sq_nonneg (frequency (F site) c r w + band F P W r C M w)]
  have h₂ := (hg.const_mul 2).add (integrable_const (2*b^2))
  have ht := h₂.mono' (((hf.sub hb).pow_const 2).aestronglyMeasurable)
    (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he w))
  refine ⟨hf.sub hb,ht,(integral_mono ht h₂ he).trans ?_⟩
  rw [integral_add' (hg.const_mul 2) (integrable_const _),integral_const_mul,
    integral_const,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)) le_rfl

end Window

end RowSum

end Kpz.ThermalPressure
