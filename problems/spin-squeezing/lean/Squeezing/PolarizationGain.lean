module

public import Squeezing.PolarizationScales

@[expose] public section

/-!
# The inverse cost and the maximizing shear
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


theorem gain_zero : gain 0 = 0 := by simp [gain]

theorem gain_continuous : Continuous gain := by
  exact (continuous_id.pow 2).div (by unfold weight; fun_prop) (fun x => (weight_pos x).ne')

theorem gain_inv {x : ℝ} (hx : x ≠ 0) : (gain x)⁻¹ = coefficient 1 x := by
  rw [gain,weight,inv_div,coefficient]
  field_simp

theorem gain_pos {x : ℝ} (hx : x ≠ 0) : 0 < gain x := div_pos (sq_pos_of_ne_zero hx) (weight_pos x)

theorem peak : gain (Optimal.angle 1) = (Optimal.minimum 1)⁻¹ := by
  rw [Optimal.minimum,←gain_inv (Optimal.angle_pos zero_lt_one).ne',inv_inv]

theorem gain_bound (x : ℝ) : gain x ≤ (Optimal.minimum 1)⁻¹ := by
  have hn := Optimal.minimum_pos zero_lt_one
  have hh := Optimal.tangent zero_lt_one (sq_nonneg x)
  rw [gain,div_le_iff₀ (weight_pos _),inv_mul_eq_div,le_div_iff₀ hn,weight,mul_comm]
  simpa only [one_pow,mul_one,one_mul,←pow_mul] using hh

theorem reciprocal (x : ℝ) : gain x = 6*(x⁻¹)^4/(6*(x⁻¹)^6+1) := by
  by_cases hx : x = 0
  · simp [hx,gain_zero]
  rw [gain,weight]
  field_simp

theorem far {x : ℕ → ℝ} (h : Tendsto (fun k => (x k)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun k => gain (x k)) atTop (𝓝 0) := by
  have he := ((h.pow 4).const_mul 6).div (((h.pow 6).const_mul 6).add_const 1) (by norm_num)
  simp only [zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 6 ≠ 0),mul_zero,zero_div] at he
  exact he.congr fun k => (reciprocal _).symm

theorem times_small {x y : ℕ → ℝ} {C : ℝ}
    (h : Tendsto x atTop (𝓝 0)) (hb : ∀ᶠ k in atTop, |y k| ≤ C) :
    Tendsto (fun k => x k*y k) atTop (𝓝 0) := by
  have hz := h.abs.mul_const C
  rw [abs_zero,zero_mul] at hz
  apply close_limit tendsto_const_nhds hz
  filter_upwards [hb] with k hk
  rw [sub_zero,abs_mul]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

end Squeezing.Polarization
