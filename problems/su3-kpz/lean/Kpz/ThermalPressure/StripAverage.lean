import Kpz.ThermalPressure.StripMean
import Kpz.ThermalPressure.PhaseGap
import Kpz.Profile.JetTest

/-!
# A common spectral test commutes with every hierarchy frequency
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


open ThermalHierarchy

def averageLift (μ : Measure Ω) (Z : Jet.Test Ω) (F : Ω → ℂ → ℂ) (z : ℂ) :=
  ∫ w, (Z.z w:ℂ) * F w z ∂μ

namespace StripMean

omit [SFinite μ] in
lemma tested_norm (Z : Jet.Test Ω) (hi : Integrable (fun w => F w z) μ) :
    Integrable (fun w => (Z.z w:ℂ) * F w z) μ ∧
    ∫ w, ‖(Z.z w:ℂ) * F w z‖ ∂μ ≤ ∫ w, ‖F w z‖ ∂μ := by
  have hh (w : Ω) : ‖(Z.z w:ℂ) * F w z‖ ≤ ‖F w z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Z.bound w)
  have ht : Integrable (fun w => (Z.z w:ℂ) * F w z) μ :=
    hi.norm.mono' (Z.measurable.complex_ofReal.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (.of_forall hh)
  exact ⟨ht,integral_mono ht.norm hi.norm hh⟩

omit [SFinite μ] in
lemma tested (h : StripMean μ F) (Z : Jet.Test Ω) :
    StripMean μ (fun w z => (Z.z w:ℂ) * F w z) := by
  refine ⟨fun w => analyticOnNhd_const.mul (h.analytic w),
    (Z.measurable.complex_ofReal.comp measurable_fst).mul h.measurable,fun z hz => ?_⟩
  obtain ⟨R,C,hr,hs,hi⟩ := h.moment z hz
  refine ⟨R,C,hr,hs,fun y hy => ?_⟩
  obtain ⟨hf,hg⟩ := tested_norm (F:=F) (z:=y) Z (hi y hy).1
  exact ⟨hf,hg.trans (hi y hy).2⟩

lemma tested_jet (h : StripMean μ F) (Z : Jet.Test Ω) (x : ℝ) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ => (averageLift μ Z F y).re) x =
      ∫ w, Z.z w * iteratedDeriv j (fun y : ℝ => (F w y).re) x ∂μ := by
  refine ((h.tested Z).real_average x j).2.trans (integral_congr_ae (.of_forall fun w => ?_))
  have ha := h.analytic w
  have h₀ : (x:ℂ) ∈ strip := by change |(x:ℂ).im| < 1/2; simp
  dsimp only
  rw [realJet ((h.tested Z).analytic w),realJet ha]
  change (iteratedDeriv j ((Z.z w:ℂ) • F w) (x:ℂ)).re = _
  rw [iteratedDeriv_const_smul (ha _ h₀).contDiffAt,smul_eq_mul,Complex.re_ofReal_mul]

theorem observed (h : StripMean μ F) (Z : Jet.Test Ω) (c : Flows) (r : ℕ) :
    Integrable (fun w => observation c r (F w)) μ ∧
    observation c r (averageLift μ Z F) = ∫ w, Z.z w * observation c r (F w) ∂μ := by
  let p := fun (j : ℕ) w => iteratedDeriv (j+r) (fun y : ℝ => (F w y).re) 0
  have hi (j : ℕ) : Integrable (p j) μ := (h.real_average 0 (j+r)).1
  refine ⟨integrable_finsetSum _ (fun j _ => (hi j).const_mul (c j)),?_⟩
  unfold observation
  simp_rw [Finset.mul_sum,mul_left_comm (Z.z _),h.tested_jet]
  rw [integral_finsetSum _ (fun j _ => (Z.integrable (hi j)).const_mul (c j))]
  simp_rw [integral_const_mul,p]

end StripMean

end Kpz.ThermalPressure
