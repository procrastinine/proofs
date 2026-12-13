module

public import Mbl.Front.Scales

/-!
# Observation times and the interval resolved by them

A single interval must contain all the measured spins, fit inside the shortest
allowed chain and have enough time to resolve its energy differences. We select
one such interval simultaneously for all these tests.
-/

@[expose] public section
noncomputable section

namespace Mbl.Front

open Filter Real
open scoped Topology

variable {R : ℕ → ℝ} {r u p a c C : ℝ}

/-- Here u is the double logarithm of the time, and a is the lower growth exponent. -/
structure Window (r u p a c C : ℝ) : Prop where
  one_le : 1 ≤ r
  measured : u^a < r
  fits : 3 * r ≤ u^p
  entropy : 3 * u^a + 50 ≤ c * r
  resolved : C * r ^ (1 / p) + c * r + 50 ≤ u

theorem Scales.window (h : Scales R) (ha : 0 < a) (hap : a < p) (hp : p < 1)
    (hc : 0 < c) (hC : 0 ≤ C) {P : ℕ → Prop} (hP : ∀ᶠ j in atTop, P j) :
    ∀ᶠ u : ℝ in atTop, ∃ j, P j ∧ Window (R j) u p a c C := by
  obtain ⟨a',ha',ha''⟩ := exists_between hap
  obtain ⟨b,hb,hb'⟩ := exists_between ha''
  have hp₀ := ha.trans hap
  have hb₀ := (ha.trans ha').trans hb
  have hb₁ : b * (1 / p) < 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one hp₀).mpr hb'
  filter_upwards [h.select (hP.and (h.grows.eventually (eventually_ge_atTop 1)))
      (ha.trans ha') hb, eventually_ge_atTop (1:ℝ), power_margin hb' 3,
      power_margin ha' (53/c), power_margin hb₁ (C+c+50)] with u hj hu hfit hl hr
  obtain ⟨j,⟨pj,hj₁⟩,hle,hge,_⟩ := hj
  have hj₀ : 0 ≤ R j := by linarith
  have hu₀ : 0 ≤ u := by linarith
  have hv : 1 ≤ 1/p := (le_div_iff₀ hp₀).mpr (by simpa using hp.le)
  have hes : 53 * u ^ a / c ≤ R j := by
    rw [← div_mul_eq_mul_div]
    exact hl.trans hle.le
  have hvs : (R j) ^ (1/p) ≤ u ^ (b * (1/p)) := by
    rw [rpow_mul hu₀]
    exact rpow_le_rpow hj₀ hge (by linarith)
  refine ⟨j,pj,hj₁,(rpow_le_rpow_of_exponent_le hu ha'.le).trans_lt hle, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hge (by norm_num)).trans hfit
  · linarith [(div_le_iff₀ hc).mp hes, one_le_rpow hu ha.le]
  · have hrv : R j ≤ (R j) ^ (1 / p) := by
      simpa using rpow_le_rpow_of_exponent_le hj₁ hv
    have hsum := mul_le_mul_of_nonneg_left hvs (show 0 ≤ C+c+50 by linarith)
    rw [rpow_one] at hr
    nlinarith [mul_le_mul_of_nonneg_left hrv hc.le]

/-- All sufficiently large times admit this choice, even if a finite number of
initial intervals have failed any of the other estimates. -/
theorem Scales.at_time (h : Scales R) (ha : 0 < a) (hap : a < p) (hp : p < 1)
    (hc : 0 < c) (hC : 0 ≤ C) {P : ℕ → Prop} (hP : ∀ᶠ j in atTop, P j) :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧
      ∃ j, P j ∧ Window (R j) (log (log T)) p a c C := by
  exact (eventually_gt_atTop 1).and ((tendsto_log_atTop.comp tendsto_log_atTop).eventually
    (h.window ha hap hp hc hC hP))

end Mbl.Front
