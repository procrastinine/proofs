import Kpz.ThermalPressure.StripRegular

/-!
# Exact convolution at a thermal coupling and its derivative
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy
open ThermalState.Fusion (realPart)
variable {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {F M P : Family d} {D : ℝ → ℝ} {Z : ℝ → Family d} {a c : Flows} {t : ℝ} {J : ℂ}

namespace PoissonGreen

lemma tangent (h : PoissonGreen site M (priorWeight*M) D) (ha : OnStrip F)
    (hf : ∀ i (u : ℝ), defect F i u = ((P-priorWeight)*ThermalPressure.charge F M : Family d) i u) :
    PoissonGreen site (ThermalPressure.charge F M) (P * ThermalPressure.charge F M) D := by
  refine h.charge ha ?_
  intro i u
  apply correct_edge
  rw [hf,sub_mul]

lemma congr {X : Family d} (h : PoissonGreen site F (P*F) D)
    (he : ∀ i (x : ℝ), F i x = X i x) :
    PoissonGreen site X (P*X) D := by
  intro i
  convert h i using 1
  · funext x
    simp only [ThermalState.Fusion.realPart,he]
  · funext x
    simp only [ThermalState.Fusion.realPart,Pi.add_apply,hor,ver,Pi.mul_apply,Pi.sub_apply,he]

lemma scale (h : PoissonGreen site F (P*F) D) (s : ℝ) :
    PoissonGreen site ((s:ℂ) • F) (P*((s:ℂ) • F)) (s • D) := by
  rw [mul_smul_comm]
  exact h.smul _

end PoissonGreen

lemma stripProfile_smul {a : ℝ} (ha : a ≠ 0) (c : Flows) (r : ℕ) :
    stripProfile (a • c) r = a • stripProfile c r := by
  have hs : stripSource (a • c) = a • stripSource c := by
    rw [stripSource,stripSource,Finsupp.support_smul_eq ha,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_apply,smul_eq_mul,mul_assoc,smul_smul]
  rw [stripProfile,stripProfile,hs]
  funext x
  simp only [Pi.smul_apply,iteratedDeriv_const_smul_field]
  exact smul_comm _ _ _

variable (h : Regular Z) (hm : SourceModel site atoms edge)
    (he : ∀ s, Equation (Z s) (line (source (siteSource site atoms edge) a)
      (source (siteSource site atoms edge) c) s))
include h hm he

theorem tangent_poisson (hw : WidthExpansion (jets Z t 1) J) :
    let M := siteSource site atoms edge
    let F := tiltJet Z M a c t 1
    let P := mixedWeight (tiltJet Z M a c t 0)
    PoissonGreen site F (P*F) ((2*π) • stripSource c) := by
  have ha : OnStrip (first Z t) := hw.full_strip (fun i z hz => h.first.slice t i hz)
  have hr : RealAxis (first Z t) := real_jet h t 1
  apply (poisson_rational hm c).tangent ha
  intro i u
  rw [defect_axis ha.regular hr,first_error h he,Pi.mul_apply,Pi.mul_apply,Pi.sub_apply,Pi.sub_apply,
    priorWeight,tiltJet_probability h hm,source_line,charge_value hr (rational_axis hm _)]
  push_cast
  rfl

theorem rapid_poisson (hw : WidthExpansion (jets Z t 0) J) :
    let M := siteSource site atoms edge
    let F := species (tiltJet Z M a c t 0) 1
    let P := mixedWeight (tiltJet Z M a c t 0)
    PoissonGreen site F (P*F) ((-(2*π)) • stripProfile (a+t • c) 1) := by
  have hr := (prior_profile hm (a+t • c) 1).tangent (rapid_full_strip hw h)
    (rapidTilt_error h hm he t)
  rw [pow_one,neg_one_mul] at hr
  exact hr.congr (rapidTilt_axis h hm a c t)

end Kpz.ThermalPressure
