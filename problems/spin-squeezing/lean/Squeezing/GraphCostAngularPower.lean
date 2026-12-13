module

public import Squeezing.GraphCostAngularLaw

@[expose] public section

/-!
# The error exponent for measurements at times of order N^β
-/

noncomputable section
namespace Squeezing.GraphCost
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k + 2)} {t s R : ℕ → ℝ} {a κ C : ℝ}

variable {β b : ℝ} {E : ℕ → ℝ}

def outerExponent (β : ℝ) := max (1/2-β) (2*β-1/2)

theorem outer_range (hβ : 0 < β) (hu : β < 1/2) :
    0 < outerExponent β ∧ outerExponent β < 1/2 := by
  exact ⟨(sub_pos.mpr hu).trans_le (le_max_left _ _),max_lt (by linarith) (by linarith)⟩

theorem power_times (hn : Tendsto n atTop atTop) (hβ : 0 < β) (hu : β < 1/2)
    (hb : 0 < b) (ht : Tendsto (fun k => t k/particles (n k)^β) atTop (𝓝 b)) :
    Tendsto t atTop atTop ∧
    Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  constructor
  · have hh := ht.pos_mul_atTop hb ((tendsto_rpow_atTop hβ).comp (particles_top hn))
    exact hh.congr fun k => div_mul_cancel₀ _ (Real.rpow_pos_of_pos (size_pos _) β).ne'
  have hh := ht.div_atTop ((tendsto_rpow_atTop (sub_pos.mpr hu)).comp (particles_top hn))
  apply hh.congr'
  filter_upwards with k
  rw [Function.comp_apply,Real.rpow_sub (size_pos _),Real.sqrt_eq_rpow]
  have := size_pos (n k)
  field_simp

theorem Outer.power (hn : Tendsto n atTop atTop)
    (hβ : 0 < β) (hu : β < 1/2) (hb : 0 < b)
    (ht : Tendsto (fun k => t k/particles (n k)^β) atTop (𝓝 b))
    (he : ∀ᶠ k in atTop, 0 ≤ E k)
    (hE : Tendsto (fun k => E k/particles (n k)^outerExponent β) atTop (𝓝 0)) :
    Outer n t E := by
  have hg := (power_times hn hβ hu hb ht).1
  have hp : ∀ᶠ k in atTop, 0 ≤ min (t k*E k/Real.sqrt (particles (n k)))
      (Real.sqrt (particles (n k))*E k/t k^2) := by
    filter_upwards [hg.eventually_gt_atTop 0,he] with k hk hl
    exact le_min (by positivity) (by positivity)
  rcases le_total (2*β-1/2) (1/2-β) with h|h
  · simp only [outerExponent,max_eq_left h] at hE
    have hh := ht.mul hE
    rw [mul_zero] at hh
    refine squeeze_zero' hp ?_ hh
    filter_upwards with k
    refine (min_le_left _ _).trans_eq ?_
    rw [Real.sqrt_eq_rpow,Real.rpow_sub (size_pos _)]
    have := size_pos (n k)
    field_simp
  simp only [outerExponent,max_eq_right h] at hE
  have hh := hE.div (ht.pow 2) (pow_ne_zero _ hb.ne')
  rw [zero_div] at hh
  refine squeeze_zero' hp ?_ hh
  filter_upwards [hg.eventually_gt_atTop 0] with k hk
  refine (min_le_right _ _).trans_eq ?_
  rw [Pi.div_apply,Real.sqrt_eq_rpow,Real.rpow_sub (size_pos _),div_pow,
    ←Real.rpow_mul_natCast (size_pos _).le,show β*↑(2:ℕ) = 2*β by push_cast; ring]
  have := size_pos (n k)
  field_simp

end Squeezing.GraphCost
