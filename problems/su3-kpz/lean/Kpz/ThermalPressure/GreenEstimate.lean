import Kpz.ThermalPressure.GreenRegular

/-!
# Large-width estimates for the differentiated hierarchy weights
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G : Family d} {J : ℂ} {p q : ℕ}

lemma AtAxis.forward {P Q : Family d}
    (h : AtAxis fun i u => P i u = Q i u) :
    AtAxis fun i u => ThermalPressure.forward P i u = ThermalPressure.forward Q i u :=
  (Remote.around h).mono fun i _ he u hu =>
    congrArg₂ (· - ·) (he _ (forward_touch i) u hu) (he _ (self_touching i) u hu)

lemma WidthBounds.axis (h : WidthBounds q F) (g : SmoothAxis G)
    (he : AtAxis fun i u => F i u = G i u) :
    AxisBound 2 q G ∧ AxisBound 1 q (forward G) :=
  ⟨h.size.axis g he,h.step.axis g.forward he.forward⟩

lemma AxisBound.add (h : AxisBound p q F) (g : AxisBound p q G) :
    AxisBound p q (F+G) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C+D,add_nonneg hC hD,fun i u => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,add_mul,add_div]
  exact (norm_add_le ..).trans (add_le_add (h i u) (g i u))

lemma AxisBound.smul (h : AxisBound p q F) (c : ℂ) : AxisBound p q (c • F) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖c‖*C,by positivity,fun i u => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,norm_mul,
    mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h i u) (norm_nonneg _)

lemma AxisBound.exchange (h : AxisBound (p+1) (q+1) F) : AxisBound p q F := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun i u => (h i u).trans ?_⟩
  have hs := zero_lt_one.trans_le (scale_one i u)
  have hw := width_pos i
  rw [pow_succ,pow_succ,←mul_assoc]
  exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (width_scale i u) (by positivity)) (by positivity)).trans_eq
    (mul_div_mul_right _ _ hs.ne')

lemma green_estimate (d j : ℕ) :
    AxisBound 2 (4+j) (species (greenFamily (d:=d)) j) ∧
    AxisBound 1 (4+j) (forward (species (greenFamily (d:=d)) j)) :=
  (WidthBounds.from_tail (q:=4+j) (F:=species greenFamily j) (fun a => green_bound a j)).axis
    ((green_regular d).jet j) (Remote.all fun _ _ _ _ => rfl)

/-- The remainder is actually O(s²/U^(5+j)), with forward difference
O(s/U^(5+j)), also when the leading coefficients cancel. -/
theorem GreenExpansion.differentiated (h : GreenExpansion F J)
    (hf : SmoothAxis F) (j : ℕ) :
    AxisBound 2 (5+j) (species F j - J • species greenFamily j) ∧
    AxisBound 1 (5+j) (forward (species F j - J • species greenFamily j)) := by
  obtain ⟨Y,he,hY,hr⟩ := h
  refine (hr.differentiate hY (green_hol _) j).axis
    ((hf.jet j).sub (((green_regular _).jet j).smul _)) ?_
  exact (he.derivatives j).mono fun i u e =>
    congrArg (· - J * species greenFamily j i u) e

theorem GreenExpansion.asymptotic (h : GreenExpansion F J)
    (hf : SmoothAxis F) (j : ℕ) :
    AxisBound 1 (4+j) (species F j - J • species greenFamily j) ∧
    AxisBound 0 (4+j) (forward (species F j - J • species greenFamily j)) := by
  obtain ⟨h₁,h₂⟩ := h.differentiated hf j
  rw [show 5+j = 4+j+1 by omega] at h₁ h₂
  exact ⟨h₁.exchange,h₂.exchange⟩


end Kpz.ThermalPressure
