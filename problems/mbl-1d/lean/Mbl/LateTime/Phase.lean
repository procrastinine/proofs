module

public import Mbl.LateTime.Mean

/-!
# Isolating zero frequencies

An explicit bound by twice the inverse frequency divided by T controls
the approach to the Cesàro limit. Division by zero in the bound gives
zero for constant terms, whose average is already exact.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Mbl.LateTime

def phase (ω t : ℝ) := Complex.exp ((t * ω : ℝ) * Complex.I)

@[simp] lemma phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

@[simp] lemma norm_phase (ω t : ℝ) : ‖phase ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_add (ω ν t : ℝ) : phase (ω+ν) t = phase ω t * phase ν t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem continuous_phase (ω : ℝ) : Continuous (phase ω) := by unfold phase; fun_prop

theorem integral_phase {ω : ℝ} (h : ω ≠ 0) (T : ℝ) :
    (∫ t in (0:ℝ)..T, phase ω t) = (phase ω T - 1) / ((ω:ℂ) * Complex.I) := by
  have hz : (ω:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
  have hd (t : ℝ) :
      HasDerivAt (fun u => phase ω u / ((ω:ℂ) * Complex.I)) (phase ω t) t := by
    have hx := ((((hasDerivAt_id' t).mul_const ω).ofReal_comp.mul_const Complex.I).cexp).div_const
      ((ω:ℂ) * Complex.I)
    simpa only [phase, one_mul, mul_div_cancel_right₀ _ hz] using hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_phase ω).intervalIntegrable _ _), ← sub_div]
  simp [phase]

theorem phase_error (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    ‖mean (phase ω) T - (if ω = 0 then 1 else 0)‖ ≤ (2 / |ω|) / T := by
  by_cases hz : ω = 0
  · subst ω
    simp [mean, hT.ne']
  rw [ite_eq_right hz, sub_zero, mean, integral_phase hz T, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hT, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, div_eq_inv_mul (2 / |ω|)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (abs_nonneg _)) (by positivity)
  exact (norm_sub_le _ _).trans_eq (by simp; norm_num)

theorem phase_mean (ω : ℝ) : HasMean (phase ω) (if ω = 0 then 1 else 0) := by
  refine ⟨continuous_phase _, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 2 / |ω|)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact phase_error ω hT

theorem phase_weight (ω : ℝ) (z : ℂ) :
    HasMean (fun t => phase ω t * z) (if ω = 0 then z else 0) := by
  simpa only [ite_mul, one_mul, zero_mul] using (phase_mean ω).mul_const z

end Mbl.LateTime
