import Kpz.ThermalPressure.RowJetSquare

/-!
# Flow frequencies have a second moment controlled by strip energy
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

variable {f : ℂ → ℂ} {C : ℝ}
attribute [local irreducible] stripPhase pathDerivative

open ThermalHierarchy Finset

def column (F : Ω → ℂ → ℂ) (j : ℕ) (w : Ω) :=
  iteratedDeriv j (fun y : ℝ => (stripPhase (F w) y).re) 0

def columnCost (μ : Measure Ω) (B : ℝ) (j : ℕ) :=
  if j = 0 then μ.real univ * π^2 else jetCost j * B

def frequencyCost (μ : Measure Ω) (B : ℝ) (c : Flows) (r : ℕ) :=
  (c.support.card:ℝ) * ∑ j ∈ c.support, (c j)^2 * columnCost μ B (j+r)

lemma column_value (ha : StripMean μ (fun w => stripPhase (F w))) (j : ℕ) (w : Ω) :
    column F j w = ((pathDerivative^[j]) (stripPhase (F w)) 0).re := by
  rw [column,StripMean.realJet (ha.analytic w),Complex.ofReal_zero,jet_eq ha (by simp)]

lemma column_measurable (ha : StripMean μ (fun w => stripPhase (F w))) (j : ℕ) :
    Measurable (column F j) := by
  rw [funext (column_value ha j)]
  exact ((jet_mean ha j).measurable.comp measurable_prodMk_right).re

lemma column_square (h : PhaseEnergy μ F T B) (ht : 1/2 ≤ T)
    (ha : StripMean μ (fun w => stripPhase (F w))) (j : ℕ) :
    Integrable (fun w => column F j w ^ 2) μ ∧
    (∫ w, column F j w ^ 2 ∂μ) ≤ columnCost μ B j := by
  have hm : AEStronglyMeasurable (fun w => column F j w ^ 2) μ :=
    ((column_measurable ha j).pow_const 2).aestronglyMeasurable
  have he w : (column F j w)^2 ≤ ‖(pathDerivative^[j]) (stripPhase (F w)) 0‖^2 := by
    rw [column_value ha j w,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  cases j with
  | zero =>
    have hh w : (column F 0 w)^2 ≤ π^2 :=
      (he w).trans (pow_le_pow_left₀ (norm_nonneg _) (h.phase w).normalized _)
    have hi := (integrable_const (π^2)).mono' hm
      (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hh w))
    refine ⟨hi,(integral_mono hi (integrable_const _) hh).trans_eq ?_⟩
    simp [columnCost,smul_eq_mul]
  | succ j =>
    obtain ⟨hh,hb⟩ := h.jet_succ ht ha j
      (show ‖(0:ℂ)‖ ≤ jetRadius (j+1) by rw [norm_zero]; exact (radius_positive _).le)
    have hi := hh.mono' hm
      (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he w))
    exact ⟨hi,(integral_mono hi hh he).trans (by simpa [columnCost] using hb)⟩

theorem frequency_square (h : PhaseEnergy μ F T B) (ht : 1/2 ≤ T)
    (ha : StripMean μ (fun w => stripPhase (F w))) (c : Flows) (r : ℕ) :
    Measurable (frequency F c r) ∧ Integrable (fun w => frequency F c r w ^ 2) μ ∧
    (∫ w, frequency F c r w ^ 2 ∂μ) ≤ frequencyCost μ B c r := by
  let a (j : ℕ) (w : Ω) := (c j)^2 * (column F (j+r) w)^2
  have hm : Measurable (frequency F c r) :=
    Finset.measurable_sum c.support
      (fun j _ => measurable_const.mul (column_measurable ha (j+r)))
  have hq (j : ℕ) := h.column_square ht ha (j+r)
  have ht' (j : ℕ) : Integrable (a j) μ := (hq j).1.const_mul _
  have hb := (integrable_finsetSum c.support fun j _ => ht' j).const_mul
    (c.support.card:ℝ)
  have he (w : Ω) :
      frequency F c r w ^ 2 ≤ (c.support.card:ℝ) * ∑ j ∈ c.support, a j w := by
    simpa only [a,mul_pow,frequency,observation,column] using
      (sq_sum_le_card_mul_sum_sq (s:=c.support) (f:=fun j => c j*column F (j+r) w))
  have hi := hb.mono' (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he w))
  refine ⟨hm,hi,(integral_mono hi hb he).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => ht' j)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  simp only [a,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hq j).2 (sq_nonneg _)

end PhaseEnergy

end Kpz.ThermalPressure
