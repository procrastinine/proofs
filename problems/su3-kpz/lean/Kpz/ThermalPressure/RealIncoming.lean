import Kpz.ThermalPressure.PoissonGreen
import Kpz.ThermalPressure.GreenWeights

/-!
# Bounded and integrable real-axis kernels on a row and its neighbours
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalState.Fusion (realPart)
variable {F G : Family d} {p q : ℕ}

lemma SmoothAxis.real_continuous (h : SmoothAxis F) (i : RowIndex d) :
    Continuous (realPart F i) := Complex.continuous_re.comp (h.side i)

lemma SmoothAxis.real_deriv (h : SmoothAxis F) (i : RowIndex d) (u : ℝ) (j : ℕ) :
    HasDerivAt (realPart (species F j) i) (realPart (species F (j+1)) i u) u := by
  have hh := (h.jet j i u).differentiableAt.hasDerivAt.comp_ofReal
  simp only [ThermalState.Fusion.realPart,species,iteratedDeriv_succ]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hh

lemma SmoothAxis.incoming (h : SmoothAxis F) (g : SmoothAxis G) :
    SmoothAxis (hor (F-G)+ver G) := by
  intro i u
  exact (Finset.analyticAt_fun_sum (H i) fun j _ => (h j u).sub (g j u)).add
    (Finset.analyticAt_fun_sum (V i) fun j _ => g j u)

lemma SmoothAxis.prior (h : SmoothAxis F) : SmoothAxis (priorWeight*F) :=
  fun i x => analyticAt_const.mul (h i x)

lemma AxisBound.fixed (h : AxisBound p q F) (i : RowIndex d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖F i u‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := h
  have hw := width_pos i
  refine ⟨A * width i ^ p,by positivity,fun u =>
    (ha i u).trans (div_le_self (by positivity) (one_le_pow₀ (scale_one i u)))⟩

lemma AxisBound.integrable (h : AxisBound p q F) (g : SmoothAxis F) (hq : 2 ≤ q)
    (i : RowIndex d) : Integrable (fun u : ℝ => F i u) := by
  obtain ⟨A,hA,ha⟩ := h
  have hw := width_pos i
  have hi := (cauchy_kernel hw).1.const_mul (A * width i ^ p)
  refine hi.mono' (g.side i).aestronglyMeasurable (.of_forall fun u =>
    (ha i u).trans ?_)
  rw [←mul_div_assoc,mul_one,← show scale i u = width i + |u| by simp [scale]]
  exact div_le_div_of_nonneg_left (by positivity)
    (pow_pos (zero_lt_one.trans_le (scale_one i u)) _)
    (pow_le_pow_right₀ (scale_one i u) hq)

lemma bounded_incoming
    (hf : ∀ i, ∃ C : ℝ, ∀ u : ℝ, ‖F i u‖ ≤ C)
    (hg : ∀ i, ∃ C : ℝ, ∀ u : ℝ, ‖G i u‖ ≤ C)
    (i : RowIndex d) :
    ∃ A : ℝ, ∀ u, |realPart (hor (F-G)+ver G) i u| ≤ A := by
  choose C hC using hf
  choose B hB using hg
  refine ⟨(∑ j ∈ H i, (C j+B j)) + ∑ j ∈ V i, B j, fun u => ?_⟩
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans (add_le_add
    (norm_sum_le_of_le _ fun j _ => (norm_sub_le ..).trans (add_le_add (hC j u) (hB j u)))
    (norm_sum_le_of_le _ fun j _ => hB j u)))

lemma AxisBound.prior_incoming (h : AxisBound p q F) (i : RowIndex d) :
    ∃ A : ℝ, ∀ u, |realPart (hor (F-priorWeight*F)+ver (priorWeight*F)) i u| ≤ A := by
  refine bounded_incoming (fun j => ⟨_,(h.fixed j).choose_spec.2⟩) (fun j => ?_) i
  obtain ⟨B,_,hb⟩ := h.fixed j
  refine ⟨‖(base j:ℂ)‖*B, fun u => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _)

lemma integrable_incoming
    (hf : ∀ i, Integrable (fun u : ℝ => F i u))
    (hg : ∀ i, Integrable (fun u : ℝ => G i u))
    (i : RowIndex d) :
    Integrable (realPart (hor (F-G)+ver G) i) :=
  ((integrable_finsetSum (H i) fun j _ => (hf j).sub (hg j)).add
    (integrable_finsetSum (V i) fun j _ => hg j)).re

end Kpz.ThermalPressure
