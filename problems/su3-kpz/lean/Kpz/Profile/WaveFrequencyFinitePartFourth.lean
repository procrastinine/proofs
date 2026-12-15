module

public import Kpz.Profile.WaveUniformShape
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Candidate spatial laws with a fourth moment

A finite fourth moment controls the cosine remainder at every dilation.
If the candidate response is written as `1 - k^2 * G k` and `G` is
continuous at zero, the quadratic coefficient must then be `G 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Asymptotics
open scoped Topology

namespace Kpz.Profile.Frequency.FinitePart

variable {G f : ℝ → ℝ} {ν : Measure ℝ}

private theorem cosine_fourth (x : ℝ) : |1 - cos x - x^2/2| ≤ x^4 := by
  rw [abs_of_nonpos (by linarith only [Real.one_sub_sq_div_two_le_cos (x := x)])]
  rcases le_or_gt |x| 1 with hx|hx
  · have he := (le_abs_self _).trans (Real.cos_bound hx)
    rw [show |x|^4 = x^4 by rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,pow_mul]] at he
    linarith only [he,show 0 ≤ x^4 by positivity]
  · have hx₂ : 1 ≤ x^2 := by nlinarith [sq_abs x]
    nlinarith only [Real.cos_le_one x,hx₂]

private theorem weighted_fourth (a : ℝ) (hg : ContinuousAt G 0)
    (hi : Integrable f ν) (hm : (∫ x, f x ∂ν) = 1)
    (h₄ : Integrable (fun x => x^4 * f x) ν)
    (hF : ∀ k, 1 - k^2 * G k = ∫ x, cos (a*k*x) * f x ∂ν) :
    G 0 = a^2 / 2 * (∫ x, x^2 * f x ∂ν) ∧
    (fun k => 1 - (1 - k^2 * G k) - G 0 * k^2) =O[𝓝 0]
      (fun k => |k|^((3:ℝ)+1)) := by
  have h₂ : Integrable (fun x => x^2 * f x) ν := by
    apply (hi.norm.add h₄.norm).mono'
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable.mul
        hi.aestronglyMeasurable)
    filter_upwards with x
    simp only [Pi.add_apply,Pi.mul_apply,norm_mul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ x^4 by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show x^2 ≤ 1+x^4 by nlinarith [sq_nonneg (x^2-1)]) (norm_nonneg (f x))]
  let A := a^2 / 2 * (∫ x, x^2 * f x ∂ν)
  let C := a^4 * (∫ x, ‖x^4 * f x‖ ∂ν)
  have hb (k : ℝ) : |1 - (1 - k^2 * G k) - A * k^2| ≤ C * k^4 := by
    have hc : Integrable (fun x => cos (a*k*x) * f x) ν :=
      hi.bdd_mul (c:=1) (by fun_prop) (.of_forall fun _ => by
        rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
    have hid : 1 - (1 - k^2 * G k) - A * k^2 =
        ∫ x, (1 - cos (a*k*x) - (a*k*x)^2 / 2) * f x ∂ν := by
      have ht (x : ℝ) : (1 - cos (a*k*x) - (a*k*x)^2 / 2) * f x =
          f x - cos (a*k*x) * f x - (a^2 / 2 * k^2) * (x^2 * f x) := by ring
      simp only [ht]
      have hd : Integrable (fun x => f x - cos (a*k*x) * f x) ν := hi.sub hc
      rw [integral_sub hd (h₂.const_mul _),integral_sub hi hc,integral_const_mul,
        hm,← hF]
      unfold A
      ring
    rw [hid,← Real.norm_eq_abs]
    unfold C
    rw [← integral_const_mul,← integral_mul_const]
    apply norm_integral_le_of_norm_le ((h₄.norm.const_mul (a^4)).mul_const (k^4))
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (cosine_fourth _) (norm_nonneg (f x))).trans_eq
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ x^4 by positivity)]
    ring
  have ha : G 0 = A := by
    apply tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto G (𝓝[≠] 0) (𝓝 (G 0)))
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hc : Tendsto (fun k : ℝ => C*k^2) (𝓝[≠] 0) (𝓝 0) := by
      have h : Continuous (fun k : ℝ => C*k^2) := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hc
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk' : k ≠ 0 := hk
    rw [Real.dist_eq]
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hk')
    rw [← abs_of_pos (sq_pos_of_ne_zero hk'),← abs_mul]
    convert hb k using 1
    · congr 1
      ring
    · rw [abs_of_pos (sq_pos_of_ne_zero hk')]
      ring
  refine ⟨ha,isBigO_iff.mpr ⟨C,.of_forall fun k => ?_⟩⟩
  rw [ha,Real.norm_eq_abs,show (3:ℝ)+1 = (4:ℕ) by norm_num,Real.rpow_natCast,
    show |k|^4 = k^4 by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul],
    Real.norm_of_nonneg (show 0 ≤ k^4 by positivity)]
  exact hb k

/-- Any dilation of a spatial profile with an integrable fourth moment
has a response expansion with one full power to spare. -/
theorem shape_fourth (a : ℝ) (hg : ContinuousAt G 0) (hf : UniformColour.Shape f)
    (h₄ : Integrable (fun x => x^4 * f x))
    (hF : ∀ k, 1 - k^2 * G k = UniformColour.cosine f (a*k)) :
    G 0 = a^2 / 2 * (∫ x, x^2 * f x) ∧
    (fun k => 1 - (1 - k^2 * G k) - G 0 * k^2) =O[𝓝 0]
      (fun k => |k|^((3:ℝ)+1)) :=
  weighted_fourth a hg hf.integrable hf.mass h₄ hF

/-- The fourth moment argument also applies when the candidate
spatial law need not have a density. -/
theorem law_fourth [IsProbabilityMeasure ν] (a : ℝ) (hg : ContinuousAt G 0)
    (h₄ : Integrable (fun x => x^4) ν)
    (hF : ∀ k, 1 - k^2 * G k = ∫ x, cos (a*k*x) ∂ν) :
    G 0 = a^2 / 2 * (∫ x, x^2 ∂ν) ∧
    (fun k => 1 - (1 - k^2 * G k) - G 0 * k^2) =O[𝓝 0]
      (fun k => |k|^((3:ℝ)+1)) := by
  simpa only [mul_one] using weighted_fourth (ν := ν) (f := fun _ => 1) a hg
    (integrable_const _) (by simp) (by simpa only [mul_one] using h₄)
    (by simpa only [mul_one] using hF)

end Kpz.Profile.Frequency.FinitePart
