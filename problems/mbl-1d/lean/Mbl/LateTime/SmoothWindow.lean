module

public import Mbl.LateTime.FrequencyRows
public import Mbl.LateTime.Window

/-!
# Suppression of nonzero frequencies by a short average

Averaging over both a time window and its offsets gives two inverse
powers of the frequency. The resulting error is summable without
any factor depending on the dimension.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace Mbl.LateTime

variable {δ ω : ℝ}

lemma phase_time_add (ω s t : ℝ) : phase ω (s+t) = phase ω s * phase ω t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma integral_phase_bound (hω : ω ≠ 0) (T : ℝ) :
    ‖∫ t in (0:ℝ)..T, phase ω t‖ ≤ 2 / |ω| := by
  rw [integral_phase hω, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq (by simp; norm_num))
    (abs_nonneg _)

lemma smoothed_weight (hδ : 0 < δ) (ω : ℝ) (z : ℂ) (T a : ℝ) :
    ‖smoothed (fun t => phase ω t * z) T a δ⁻¹ - T • (if ω = 0 then z else 0)‖ ≤
      4 / δ * (δ / |ω|)^2 * ‖z‖ := by
  have hr := inv_pos.mpr hδ
  by_cases hz : ω = 0
  · subst ω
    simp [smoothed, timeWindow, mean_const hr]
  have he (s : ℝ) : timeWindow (fun t => phase ω t * z) T (a+s) =
      phase ω s * (phase ω a * ((∫ t in (0:ℝ)..T, phase ω t) * z)) := by
    unfold timeWindow
    simp_rw [phase_time_add]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  simp_rw [smoothed, he, mean, intervalIntegral.integral_mul_const, ite_eq_right hz,
    smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, inv_inv, abs_of_pos hδ,
    norm_mul, norm_phase, one_mul]
  have h₁ := integral_phase_bound hz δ⁻¹
  have h₂ := integral_phase_bound hz T
  calc
    _ ≤ δ * (2 / |ω| * (2 / |ω| * ‖z‖)) := by gcongr
    _ = _ := by field_simp; ring

variable {α : Type*} [Fintype α] {e d : α → ℝ} {c : α → α → ℂ}
    {F : ℝ → ℂ} {m : ℕ}

lemma continuous_pairs (hf : ∀ t, F t = ∑ a, ∑ b, phase (e a - e b) t * c a b) :
    Continuous F := by
  rw [show F = _ from funext hf]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_phase _).mul continuous_const

theorem smoothed_dephasing (hδ : 0 < δ)
    (he : ∀ a b, e a ≠ e b → δ ≤ |e a - e b|)
    (hm : ∀ a, (univ.filter (fun b => e b = e a)).card ≤ m)
    (hn : ∀ a, 0 ≤ d a) (hc : ∀ a b, e a ≠ e b → ‖c a b‖ ≤ (d a + d b)/2)
    (hf : ∀ t, F t = ∑ a, ∑ b, phase (e a - e b) t * c a b) (T s : ℝ) :
    ‖smoothed F T s δ⁻¹ - T • (∑ a, ∑ b, if e a = e b then c a b else 0)‖ ≤
      (16 * (m:ℝ) / δ) * ∑ a, d a := by
  let f := fun a b t => phase (e a - e b) t * c a b
  have hcont (a b) : Continuous (f a b) := (continuous_phase _).mul continuous_const
  have heq (t) : F t = ∑ a, ∑ b, f a b t := hf t
  have hsum (a) : Continuous (fun t => ∑ b, f a b t) :=
    continuous_finsetSum _ fun b _ => hcont a b
  rw [show F = _ from funext heq, smoothed_finsetSum univ hsum]
  simp_rw [fun a => smoothed_finsetSum univ (hcont a), Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  rw [show 16 * (m:ℝ) / δ = 4 / δ * (4 * m) by ring]
  refine le_trans ?_ (weighted_frequency_sum hδ he hm hn (by positivity))
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun b _ => ?_
  have hh := smoothed_weight hδ (e a - e b) (c a b) T s
  simp only [sub_eq_zero] at hh
  apply hh.trans
  by_cases hab : e a = e b
  · simp [hab]
  exact mul_le_mul_of_nonneg_left (hc a b hab) (by positivity)

end Mbl.LateTime
