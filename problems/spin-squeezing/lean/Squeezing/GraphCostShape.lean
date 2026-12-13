module

public import Squeezing.GraphCostLaw

@[expose] public section

/-!
# The optimum of the scaled cost
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

def shape (x : ℝ) := 1/x^2+x^4/6

theorem shape_target (n : ℕ) (s : ℝ) :
    scale n^2 * target n s 0 = shape (s/scale n) := by
  have hn := scale_positive n
  by_cases hs : s = 0
  · simp [hs,target,shape]
  rw [target,prediction,bending_eq,shape]
  field_simp
  ring

theorem peak : Optimal.angle 1 = (3:ℝ)^(1/6:ℝ) := by simp [Optimal.angle]

theorem value : Optimal.minimum 1 = (3:ℝ)^(2/3:ℝ)/2 := by
  have hv := Optimal.minimum_eq (show 0 < (1:ℝ) by norm_num)
  rw [one_pow,mul_one,one_pow,one_mul,peak,←Real.rpow_mul_natCast (by norm_num)] at hv
  norm_num at hv
  exact hv

theorem shape_optimum : shape (Optimal.angle 1) = Optimal.minimum 1 := by
  have hp := Optimal.angle_pos (show 0 < (1:ℝ) by norm_num)
  rw [shape,Optimal.minimum,coefficient]
  field_simp

/-- The exact cubic tangent remainder bounds the distance to the unique
optimal squared time, without any a priori bound on the scaled time. -/
theorem shape_gap {x : ℝ} (hx : x ≠ 0) :
    Optimal.minimum 1 + (x^2-Optimal.angle 1^2)^2/6 ≤ shape x := by
  have ha := Optimal.angle_six (show 0 < (1:ℝ) by norm_num)
  have hv := Optimal.minimum_eq (show 0 < (1:ℝ) by norm_num)
  simp only [one_pow,one_mul,mul_one] at ha hv
  rw [shape,hv,←sub_le_iff_le_add,le_div_iff₀ (sq_pos_of_ne_zero hx)]
  nlinarith only [ha,sq_nonneg ((x^2-Optimal.angle 1^2)*Optimal.angle 1)]

theorem shape_min {x : ℝ} (hx : x ≠ 0) : Optimal.minimum 1 ≤ shape x :=
  (le_add_of_nonneg_right (by positivity)).trans (shape_gap hx)

theorem shape_even (x : ℝ) : shape (-x) = shape x := by
  unfold shape
  ring

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ} {x : ℝ}

theorem shape_limit (hx : x ≠ 0) (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun k => shape (s k)) atTop (𝓝 (shape x)) :=
  ((tendsto_const_nhds (x:=(1:ℝ))).div (hs.pow 2) (pow_ne_zero _ hx)).add
    ((hs.pow 4).div_const 6)

theorem shape_rigidity (hs : ∀ᶠ k in atTop, s k ≠ 0)
    (ht : Tendsto (fun k => shape (s k)) atTop (𝓝 (Optimal.minimum 1))) :
    Tendsto (fun k => |s k|) atTop (𝓝 (Optimal.angle 1)) := by
  have hu := ((ht.sub_const (Optimal.minimum 1)).const_mul 6).sqrt
  rw [sub_self,mul_zero,Real.sqrt_zero] at hu
  have hv : Tendsto (fun k => s k^2) atTop (𝓝 (Optimal.angle 1^2)) := by
    apply close_limit tendsto_const_nhds hu
    filter_upwards [hs] with k hk
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [shape_gap hk])
  simpa only [Real.sqrt_sq_eq_abs,abs_of_pos (Optimal.angle_pos zero_lt_one)] using hv.sqrt

theorem cubic_early (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k/scale (n k)) atTop (𝓝 x)) :
    Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  apply (ht.div_atTop (Real.tendsto_sqrt_atTop.comp (scale_top hn))).congr'
  filter_upwards with k
  rw [Function.comp_apply,div_div,root_scale]

theorem cubic_grows (hn : Tendsto n atTop atTop) (hx : x ≠ 0)
    (ht : Tendsto (fun k => s k/scale (n k)) atTop (𝓝 x)) :
    Tendsto (fun k => s k^2) atTop atTop := by
  have hh := (ht.pow 2).pos_mul_atTop (sq_pos_of_ne_zero hx)
    ((scale_top hn).atTop_mul_atTop₀ (scale_top hn))
  apply hh.congr'
  filter_upwards with k
  rw [div_pow,←sq,div_mul_cancel₀ _ (pow_ne_zero _ (scale_positive _).ne')]

theorem cubic_fixed (n : ℕ → ℕ) (x : ℝ) :
    Tendsto (fun k => x*scale (n k)/scale (n k)) atTop (𝓝 x) := by
  simp only [mul_div_cancel_right₀ _ (scale_positive _).ne']
  exact tendsto_const_nhds

theorem Sequence.cubic {κ : ℝ} (h : Sequence ρ s R κ) (hR : Sharp n R) (hx : x ≠ 0)
    (ht : Tendsto (fun k => s k/scale (n k)) atTop (𝓝 x)) :
    Tendsto (fun k => scale (n k)^2 * cost (ρ k)) atTop (𝓝 (shape x)) ∧
    Tendsto (fun k => scale (n k)^2 * trialCost (ρ k)) atTop (𝓝 (shape x)) := by
  have hg := cubic_grows h.size hx ht
  obtain ⟨_,hc,hw⟩ := h.law (cubic_early h.size ht) hg hR
  have ha := (shape_limit hx ht).mul hc
  have hb := (shape_limit hx ht).mul hw
  rw [mul_one] at ha hb
  constructor
  · apply ha.congr'
    filter_upwards [target_positive hg] with k hk
    rw [←shape_target,mul_assoc,mul_div_cancel₀ _ hk.ne']
  apply hb.congr'
  filter_upwards [target_positive hg] with k hk
  rw [←shape_target,mul_assoc,mul_div_cancel₀ _ hk.ne']

end Squeezing.GraphCost
