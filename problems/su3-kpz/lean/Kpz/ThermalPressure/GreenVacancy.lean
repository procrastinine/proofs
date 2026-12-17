import Kpz.ThermalPressure.GreenEstimate

/-!
# Dressing a Green weight by the vacancy probability
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {p q : ℕ} {F P : Family d} {J : ℂ}

def ProbabilityBound (P : Family d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i (u : ℝ), ‖P i u‖ ≤ C / width i ^ 2

lemma probability_bound {Z : Family d} {B : Field d} (h : TailControl (probability Z B))
    (he : ∀ i (u : ℝ), P i u = (probability Z B i u:ℂ)) : ProbabilityBound P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨D,hD⟩ := (Set.finite_range fun a : Jet.Plane d => amplitude a + 1/16).bddAbove
  refine ⟨max D (((N:ℝ)+1)^2),le_max_of_le_right (sq_nonneg ((N:ℝ)+1)),fun ⟨a,n⟩ u => ?_⟩
  have hp := probability_mem Z B (a,n) u
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp.1]
  by_cases hn : N ≤ n
  · apply (hN n hn a u).2.trans
    rw [inverseSquare,inv_pow,←div_eq_mul_inv,width]
    exact div_le_div_of_nonneg_right
      ((hD (Set.mem_range_self a)).trans (le_max_left _ _)) (by positivity)
  refine hp.2.le.trans ?_
  rw [width,le_div_iff₀ (by positivity),one_mul]
  exact le_max_of_le_right (by gcongr;omega)

lemma AxisBound.raise (h : AxisBound p q F) : AxisBound (p+1) q F := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun i u => (h i u).trans ?_⟩
  have hs := zero_lt_one.trans_le (scale_one i u)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (width_one i) (by omega)) hC) (by positivity)

lemma AxisBound.step (h : AxisBound 0 q F) : AxisBound 0 q (forward F) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+C,add_nonneg hC hC,fun i u => ?_⟩
  have hw := zero_lt_one.trans_le (scale_one i u)
  have hs : scale i u ≤ scale (i.1,i.2+1) u := by
    unfold scale width
    push_cast
    linarith
  rw [pow_zero,mul_one,add_div]
  refine (norm_sub_le ..).trans (add_le_add ((h _ _).trans ?_) (by simpa using h i u))
  rw [pow_zero,mul_one]
  gcongr

lemma AxisBound.multiply (h : AxisBound 2 q F) (hp : ProbabilityBound P) :
    AxisBound 0 q (P*F) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,hp⟩ := hp
  refine ⟨D*C,by positivity,fun i u => ?_⟩
  have hw := width_pos i
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,pow_zero,mul_one]
  exact (mul_le_mul (hp i u) (h i u) (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem GreenExpansion.jet_bound (h : GreenExpansion F J)
    (hf : SmoothAxis F) (j : ℕ) : AxisBound 2 (4+j) (species F j) := by
  have hu := (h.asymptotic hf j).1.raise.add ((green_estimate d j).1.smul J)
  rwa [sub_add_cancel] at hu

theorem GreenExpansion.vacancy (h : GreenExpansion F J)
    (hf : SmoothAxis F) (hp : ProbabilityBound P) (j : ℕ) :
    AxisBound 1 (4+j) ((1-P)*species F j - J • species greenFamily j) ∧
    AxisBound 0 (4+j) (forward ((1-P)*species F j - J • species greenFamily j)) := by
  obtain ⟨h₁,h₂⟩ := h.asymptotic hf j
  have hm := (h.jet_bound hf j).multiply hp
  have he : (1-P)*species F j - J • species greenFamily j =
      (species F j - J • species greenFamily j) + (-1:ℂ) • (P * species F j) := by
    rw [sub_mul,one_mul,neg_one_smul]; abel
  rw [he,show ∀ G H : Family d, forward (G+H) = forward G + forward H by
    intros; funext i z;simp [forward];abel,forwards_smul]
  exact ⟨h₁.add (hm.raise.smul _),h₂.add (hm.step.smul _)⟩


end Kpz.ThermalPressure
