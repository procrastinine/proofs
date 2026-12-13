import Kpz.Headline.TraceWindowControl
import Kpz.Profile.WaveUniformObservation

/-!
# The logarithm of the selected resolution
-/

noncomputable section

open Real Filter Set Matrix MeasureTheory ProbabilityTheory

namespace Kpz.Headline.Static.Comparison

open Kpz.Profile Kpz.Profile.Cut Kpz.Transport Kpz.LaxFamily
open JointRows.Continuation

variable {Y : Type*} [MeasurableSpace Y] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {Q q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}
  {N M e c h : ℝ}
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate


private lemma log_growth {a : ℝ} (ha : 1 ≤ a) : (1+log a/100)^6 ≤ a^(1/4:ℝ) := by
  have ha' := zero_lt_one.trans_le ha
  have h := Real.log_nonneg ha
  calc
    _ ≤ (exp (log a/100))^6 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (log a/100)]
    _ = exp (6*(log a/100)) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos ha',Real.exp_le_exp]
      linarith

omit [NeZero d] in
lemma comparison_resolution {r : ℝ} (hd : Large r) (he : 0 < e) (he' : e ≤ fineStep r) :
    15*channelCost r ((2*r/e)^80000) ≤ Clock.testCost r * (fineStep r/e)^(1/4:ℝ) := by
  let L := log r
  let a := fineStep r/e
  let y := 1+log a/100
  have ha : 1 ≤ a := (one_le_div he).mpr he'
  have hy : 1 ≤ y := by unfold y; linarith only [log_nonneg ha]
  have hl : 575 ≤ L := hd.log_bound
  have hl₀ : 0 < L := by linarith
  have hr := hd.positive
  have hm : log (2*r) ≤ 1.01*L := by
    rw [Real.log_mul (by norm_num) hr.ne']
    unfold L; linarith only [hd.log_bound,Real.log_two_lt_d9]
  have hj : log (2*r/e) ≤ 2.25*L*y := by
    have hv : log a = -(1243/1000)*L - log e := by
      rw [show a = fineStep r/e from rfl,Real.log_div hd.fine.1.ne' he.ne',fineStep,Real.log_rpow hr]
    rw [log_div (by positivity) he.ne',log_mul (by norm_num) hr.ne']
    change log 2 + L - log e ≤ _
    unfold y
    linarith only [hv,Real.log_two_lt_d9,hl,log_nonneg ha,
      mul_le_mul_of_nonneg_right hl (log_nonneg ha)]
  have he₁ := he'.trans hd.fine.2.2.2.2
  have hp : 1 ≤ 2*r/e := (one_le_div he).mpr (by linarith only [hd.one,he₁])
  let N := (2*r/e)^80000
  have h₀ : 0 ≤ log N := log_nonneg (one_le_pow₀ hp)
  have hN : log N ≤ 180000*L*y := by
    unfold N
    rw [log_pow]
    push_cast
    linarith only [hj]
  have hu : 1+log N/10^11 ≤ (1/500)*L*y := by
    linarith only [hN,hl,le_mul_of_one_le_right hl₀.le hy]
  have hl₂ : 0 ≤ log (2*r) := Real.log_nonneg (by linarith only [hd.one])
  have ha' : 0 < y := by linarith
  calc
    _ ≤ 15*(3*10^18*(1.01*L)*(180000*L*y)^2*((1/500)*L*y)) := by
      change 15*(3*10^18*log (2*r)*log N^2*(1+log N/10^11)) ≤ _
      gcongr
    _ = (294516*10^22)*L^4*y^3 := by ring
    _ ≤ 10^28 * L^4 * y^6 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (pow_le_pow_right₀ hy (by decide)) (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_growth ha) (by positivity)

omit [NeZero d] in
lemma window_size {r : ℝ} (hd : Large r) (he : 0 < e) (he' : e ≤ fineStep r) :
    Clock.testBand r * (fineStep r/e)^(1/4:ℝ) ≤ 1/e := by
  have hh := hd.fine.1
  have hv : 1 ≤ fineStep r/e := (one_le_div he).mpr he'
  refine (mul_le_mul (Clock.test_range hd).2.1 (Real.rpow_le_self_of_one_le hv
    (by norm_num : (1/4:ℝ) ≤ 1)) (by positivity) (by positivity)).trans_eq ?_
  field_simp


end Kpz.Headline.Static.Comparison
