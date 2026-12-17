import Kpz.ThermalPressure.Hol

/-!
# Uniform control of the reference weights
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


def odds (i : RowIndex d) (_ : ℂ) := (size d i.2:ℂ)⁻¹ * (amplitude i.1:ℂ)
def priorWeight (i : RowIndex d) (_ : ℂ) := (base i:ℂ)

lemma odds_eq (i : RowIndex d) (z : ℂ) :
    odds i z * (1 - priorWeight i z) = priorWeight i z := base_odds i.1 i.2

lemma odds_norm (i : RowIndex d) (z : ℂ) :
    ‖odds i z‖ ≤ (d:ℝ)^2 / width i ^ 2 := by
  have ha : 0 < amplitude i.1 := zero_lt_one.trans_le (amplitude_one _)
  have hb : (height i.1:ℝ) ≤ d := by exact_mod_cast (height_lt i.1).le
  have hc : amplitude i.1 ≤ (d:ℝ)^2 := by
    rw [amplitude,sq]
    exact mul_le_mul hb (sub_le_self _ (by positivity)) (by linarith) (by positivity)
  have hs := size_pos d i.2
  have hw := width_pos i
  have hd : width i^2 ≤ size d i.2 := by
    rw [sq,width,size]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [odds,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hs,abs_of_pos ha,←div_eq_inv_mul]
  exact div_le_div₀ (by positivity) hc (by positivity) hd

lemma prior_norm (i : RowIndex d) (z : ℂ) :
    ‖priorWeight i z‖ ≤ (d:ℝ)^2 / width i ^ 2 := by
  have hb := base_mem i
  rw [←odds_eq i z,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (odds_norm i z)
  rw [priorWeight,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hb.2)]
  linarith [hb.1]

variable {p q : ℕ} {F G : Family d}

lemma Growth.weighted (h : Growth (p+2) q F)
    (hg : ∀ i z, ‖G i z‖ ≤ (d:ℝ)^2 / width i ^ 2) : Growth p q (G*F) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨d^2*C,by positivity,h.mono fun i z he => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
  have hw := width_pos i
  exact (mul_le_mul (hg i z) he (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add]; field_simp)

lemma Growth.prior (h : Growth (p+2) q F) :
    Growth p q (priorWeight*F) := h.weighted prior_norm

lemma Growth.odds (h : Growth (p+2) q F) :
    Growth p q (odds*F) := h.weighted odds_norm

lemma Growth.denominator (h : Growth p q F) : Growth p q ((1+ThermalPressure.odds)*F) := by
  rw [add_mul,one_mul]
  exact h.add (h.relax (r:=p+2) le_rfl (by omega)).odds

end Kpz.ThermalPressure
