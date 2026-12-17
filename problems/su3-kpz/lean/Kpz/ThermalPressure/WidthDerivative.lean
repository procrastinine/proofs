import Kpz.ThermalPressure.GreenBounds

/-!
# Cauchy estimates with a simultaneous discrete derivative
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric

variable {F G : Family d} {p q : ℕ}

theorem Growth.jet (h : Growth p q F) (hh : Hol F) (j : ℕ) :
    Growth p (q+j) (species F j) := by
  obtain ⟨C,A,hC,hA,h⟩ := h.disk hh
  refine ⟨j.factorial*C*A^j,by positivity,h.mono ?_⟩
  intro i z he
  have hs := zero_lt_one.trans_le (scale_one i z)
  have ha : 0 < A := by linarith
  let r := (A/scale i z)⁻¹
  have hr : 0 < r := by unfold r;positivity
  have hd : DifferentiableOn ℂ (F i) (closedBall z r) := fun w hw =>
    (he.2 w (mem_closedBall_iff_norm.mp hw)).1.differentiableAt.differentiableWithinAt
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hd.diffContOnCl_ball (Set.Subset.refl _))
    (fun w hw => (he.2 w (mem_sphere_iff_norm.mp hw).le).2)).trans_eq ?_
  rw [show r = (A/scale i z)⁻¹ from rfl, inv_pow,div_inv_eq_mul,div_pow,pow_add]
  ring

lemma forward_touch (i : RowIndex d) : touching i (i.1,i.2+1) := by
  apply hor_touching
  simp only [H]
  split <;> simp_all

lemma Hol.forward (h : Hol F) : Hol (ThermalPressure.forward F) :=
  (Remote.around h).mono fun i _ he =>
    (he _ (forward_touch i)).fun_sub (he _ (self_touching i))

lemma WidthBounds.jet (h : WidthBounds q F) (hh : Hol F) (j : ℕ) :
    WidthBounds (q+j) (species F j) := by
  refine ⟨h.size.jet hh j,(h.step.jet hh.forward j).congr ?_⟩
  refine (Remote.around hh).mono fun i z he => ?_
  exact iteratedDeriv_sub (n:=j) (he _ (forward_touch i)).contDiffAt
    (he _ (self_touching i)).contDiffAt

lemma WidthBounds.congr (h : WidthBounds q F) (he : Remote fun i z => F i z = G i z) :
    WidthBounds q G := by
  refine ⟨h.size.congr he,h.step.congr ?_⟩
  exact he.around.mono fun i _ ht =>
    congrArg₂ (· - ·) (ht _ (forward_touch i)) (ht _ (self_touching i))

/-- Derivatives of any order preserve the leading coefficient and
gain the corresponding power both before and after the width shift. -/
lemma WidthBounds.differentiate {J : ℂ} (h : WidthBounds q (F-J • G))
    (hf : Hol F) (hg : Hol G) (j : ℕ) :
    WidthBounds (q+j) (species F j - J • species G j) := by
  refine (h.jet (hf.sub (hg.smul _)) j).congr ?_
  refine (Remote.and hf hg).mono fun i z he => ?_
  have hJ : AnalyticAt ℂ (J • G i) z := he.2.const_smul
  rw [species,Pi.sub_apply,Pi.smul_apply,iteratedDeriv_sub he.1.contDiffAt
    hJ.contDiffAt,iteratedDeriv_const_smul he.2.contDiffAt]
  rfl


end Kpz.ThermalPressure
