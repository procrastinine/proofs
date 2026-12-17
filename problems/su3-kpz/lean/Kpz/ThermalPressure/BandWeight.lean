import Kpz.ThermalPressure.EdgeWeight
import Kpz.ThermalPressure.WeightContact

/-!
# Comparison with the tracial boundary coefficient at every rapidity
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F P : Family d} {r : ℕ} {J : ℂ}

/-- Thermal coefficient before multiplication by the imaginary part of the row. -/
def bandWeight (P F : Family d) (r : ℕ) (C : Cutoff) (M : ℝ) (i : RowIndex d) (u : ℝ) : ℂ :=
  ((-1:ℂ)^r / ((2*π:ℝ):ℂ)) * edgeWeight C M ((1-P)*species F r) i u

lemma bandWeight_apply (P F : Family d) (r : ℕ) (C : Cutoff) (M : ℝ)
    (i : RowIndex d) (u : ℝ) :
    bandWeight P F r C M i u =
      ((C.atScale M (width i-1) - C.atScale M (width i) : ℝ):ℂ) *
        ((1-P (i.1,i.2-1) u)*signedWeight F r (i.1,i.2-1) u) +
      ((C.atScale M (width i+1) - C.atScale M (width i) : ℝ):ℂ) *
        ((1-P (i.1,i.2+1) u)*signedWeight F r (i.1,i.2+1) u) := by
  simp only [bandWeight,edgeWeight_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,signedWeight]
  ring

lemma bandWeight_zero (P F : Family d) (r : ℕ) (C : Cutoff) {M : ℝ} (hM : 0 < M)
    (hi : width i ∉ Set.Icc (M-1) (2*M+1)) (u : ℝ) :
    bandWeight P F r C M i u = 0 := by
  rw [bandWeight,edgeWeight_zero C hM hi,mul_zero]

lemma forward_additive (X Y : Family d) : forward (X+Y) = forward X + forward Y := by
  funext i z
  simp only [forward,Pi.add_apply]
  abel

namespace WeightLaw

variable (h : WeightLaw P F r J)
include h

lemma weighted :
    AxisBound 2 (4+r) ((1-P)*species F r) ∧
    AxisBound 1 (4+r) (forward ((1-P)*species F r)) := by
  obtain ⟨h₁,h₂⟩ := h.vacancy
  obtain ⟨g₁,g₂⟩ := green_estimate d r
  have he := h₁.raise.add (g₁.smul J)
  have hf := h₂.raise.add (g₂.smul J)
  rw [sub_add_cancel] at he
  rw [←forwards_smul, ←forward_additive, sub_add_cancel] at hf
  exact ⟨he,hf⟩

lemma weighted_error :
    let E := (1-P)*species F r - J • ((1-priorWeight)*species greenFamily r)
    AxisBound 1 (4+r) E ∧ AxisBound 0 (4+r) (forward E) := by
  have hp : ProbabilityBound (priorWeight (d:=d)) := ⟨_,sq_nonneg (d:ℝ),fun i u => prior_norm i u⟩
  have hu := (green_estimate d r).1.multiply hp
  obtain ⟨h₁,h₂⟩ := h.vacancy
  dsimp only
  rw [sub_mul (1 : Family d) priorWeight, one_mul, smul_sub,sub_sub_eq_add_sub,
    add_sub_right_comm,forward_additive,forwards_smul]
  exact ⟨h₁.add (hu.raise.smul J),h₂.add (hu.step.smul J)⟩

/-- Uniform decay of the coefficient and the gain of one full inverse width
upon subtracting its tracial multiple. Both conclusions are valid for every
order of the rapidity derivative and every real cutoff scale at least two. -/
theorem band (C : Cutoff) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, 2 ≤ M → ∀ i (u : ℝ),
      ‖bandWeight P F r C M i u‖ ≤ D / (M+|u|)^(4+r) ∧
      M * ‖bandWeight P F r C M i u - J * bandWeight priorWeight greenFamily r C M i u‖ ≤
        D / (M+|u|)^(4+r) := by
  obtain ⟨A,hA,ha⟩ := edgeWeight_decay C h.weighted.1 h.weighted.2
  obtain ⟨B,hB,hb⟩ := edgeWeight_decay C h.weighted_error.1 h.weighted_error.2
  let t := (-1:ℂ)^r / ((2*π:ℝ):ℂ)
  refine ⟨‖t‖ * max A B,by positivity,fun M hM i u => ?_⟩
  have hm : 0 < M := by linarith
  have h₁ := ha M hM i u
  have h₂ := hb M hM i u
  rw [pow_one,← mul_div_assoc,mul_comm A M,mul_div_assoc] at h₁
  rw [pow_zero,← mul_div_assoc,mul_one,map_sub,map_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul] at h₂
  rw [mul_div_assoc]
  constructor
  · rw [bandWeight,norm_mul]
    exact mul_le_mul_of_nonneg_left ((le_of_mul_le_mul_left h₁ hm).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _)
  · rw [bandWeight,bandWeight,mul_left_comm J,←mul_sub,norm_mul,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (h₂.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))) (norm_nonneg _)

end WeightLaw

end Kpz.ThermalPressure
