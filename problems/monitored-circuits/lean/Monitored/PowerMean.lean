module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith

/-!
# Reciprocals from a bounded interval of noise levels
-/

@[expose] public section
noncomputable section

open Finset intervalIntegral

namespace Monitored.Exclusion

def meanPow (a : ℝ) (k : ℕ) := ∫ x in (0:ℝ)..1, (1-a*x)^k

theorem meanPow_identity (a : ℝ) (k : ℕ) :
    (k+1:ℝ) * (a * meanPow a k) = 1 - (1-a)^(k+1) := by
  rw [meanPow,mul_integral_comp_sub_mul (f := fun x => x^k), integral_pow]
  simp only [one_pow,mul_zero,mul_one,sub_zero]
  field_simp

theorem meanPow_range {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (k : ℕ) :
    (1-a)^k ≤ meanPow a k ∧ meanPow a k ≤ 1 := by
  have hi : IntervalIntegrable (fun x => (1-a*x)^k) MeasureTheory.volume 0 1 :=
    (continuous_const.sub (continuous_const.mul continuous_id')).pow k |>.intervalIntegrable _ _
  constructor
  · have h := integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
      (continuous_const (y := (1-a)^k) |>.intervalIntegrable _ _) hi
      (fun x hx => pow_le_pow_left₀ (sub_nonneg.mpr hb)
        (sub_le_sub_left (mul_le_of_le_one_right ha hx.2) 1) _)
    simpa [meanPow] using h
  · have h := integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
      hi (continuous_const (y := (1:ℝ)) |>.intervalIntegrable _ _)
      (fun x hx => pow_le_one₀ (sub_nonneg.mpr ((mul_le_of_le_one_right ha hx.2).trans hb))
        (sub_le_self 1 (mul_nonneg ha hx.1)))
    simpa [meanPow] using h

theorem meanPow_bounds {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (k : ℕ) :
    1 / (1+a*k) ≤ meanPow a k ∧ meanPow a k ≤ 2 / (1+a*k) := by
  have he := meanPow_identity a k
  have hu := sub_nonneg.mpr hb
  have ⟨hl,hr⟩ := meanPow_range ha hb k
  have hn := (pow_nonneg hu k).trans hl
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 1 + a*k)).mpr
    rw [pow_succ] at he
    linarith only [he,mul_le_mul_of_nonneg_right hl hu]
  · apply (le_div_iff₀ (by positivity : 0 < 1 + a*k)).mpr
    linarith only [he,pow_nonneg hu (k+1),hr,mul_nonneg ha hn]

variable {X Y : Type*} [Fintype X] [Fintype Y]

def mix (f : X → ℝ) (k : X → ℕ) (a x : ℝ) := ∑ i, f i ^ 2 * (1-a*x)^(k i)

theorem integral_mix (f : X → ℝ) (k : X → ℕ) (a : ℝ) :
    (∫ x in (0:ℝ)..1, mix f k a x) = ∑ i, f i ^ 2 * meanPow a (k i) := by
  unfold mix
  rw [integral_finsetSum]
  · simp only [integral_const_mul,meanPow]
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

theorem compare_mix (f : X → ℝ) (g : Y → ℝ) (k : X → ℕ) (l : Y → ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, mix f k a x ≤ mix g l b x) :
    (∑ i, f i ^ 2 / (1+a*k i)) ≤ 2 * ∑ j, g j ^ 2 / (1+b*l j) := by
  have hf : Continuous (mix f k a) := by unfold mix; fun_prop
  have hg : Continuous (mix g l b) := by unfold mix; fun_prop
  have hm := integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h
  rw [integral_mix,integral_mix] at hm
  refine le_trans ?_ (hm.trans ?_)
  · exact sum_le_sum fun i _ => by
      simpa only [← mul_div_assoc,mul_one] using
        mul_le_mul_of_nonneg_left (meanPow_bounds ha ha' (k i)).1 (sq_nonneg (f i))
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_div_assoc,mul_comm 2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (meanPow_bounds hb hb' _).2 (sq_nonneg _)

end Monitored.Exclusion
