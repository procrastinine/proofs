module

public import Squeezing.DiffuseBounds

@[expose] public section

/-!
# A relative law even when the input polarization tends to zero
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}

/-- The comparison error is small relative to the initial magnetization. -/
structure Tracking {n : ℕ → ℕ} (ρ : ∀ i, Op (n i)) (r s e : ℕ → ℝ) : Prop where
  finite : ∀ᶠ i in atTop, Estimate (ρ i) (r i) (s i) (e i)
  positive : ∀ᶠ i in atTop, 0 < r i
  upper : ∀ᶠ i in atTop, r i ≤ 1
  relative : Tendsto (fun i => e i / r i) atTop (𝓝 0)

def factor (p s : ℝ) := p / root s

theorem factor_eq (p s : ℝ) : factor p s = p * |s| + p * root s := by
  rw [factor,div_eq_iff (root_pos _).ne']
  linear_combination -p * root_identity s

theorem root_le_one (s : ℝ) : root s ≤ 1 := by
  nlinarith only [root_identity s,mul_nonneg (abs_nonneg s) (root_pos s).le,
    sq_nonneg (root s - 1)]

namespace Tracking
variable (h : Tracking ρ r s e)
include h

theorem small : Tendsto e atTop (𝓝 0) := by
  refine squeeze_zero' (h.finite.mono (fun i hi => hi.nonneg)) ?_ h.relative
  filter_upwards [h.finite,h.positive,h.upper] with i hi hp hu
  exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hi.nonneg hu)

theorem contrast : Tendsto (fun i => magnetization (ρ i)/r i) atTop (𝓝 1) := by
  rw [←tendsto_sub_nhds_zero_iff,tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h.relative
  filter_upwards [h.finite,h.positive] with i hi hp
  rw [Function.comp_apply,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hi.contrast hp.le

theorem signal : ∀ᶠ i in atTop, 0 < magnetization (ρ i) := by
  filter_upwards [h.contrast.eventually (lt_mem_nhds zero_lt_one),h.positive] with i hi hp
  exact (div_pos_iff_of_pos_right hp).mp hi

theorem contrast_limit (hr : Tendsto r atTop (𝓝 p)) :
    Tendsto (fun i => magnetization (ρ i)) atTop (𝓝 p) := by
  have he := h.contrast.mul hr
  rw [one_mul] at he
  exact he.congr' (h.positive.mono fun i hi => div_mul_cancel₀ _ hi.ne')

def upperCost (ρ : Op N) (s e : ℝ) := ((1+e)*root s)^2 / magnetization ρ ^2
def lowerCost (ρ : Op N) (s e : ℝ) := ((1-e)*root s)^2 / magnetization ρ ^2

theorem witness : ∀ᶠ i in atTop, Witness (ρ i) (upperCost (ρ i) (s i) (e i)) :=
  (h.finite.and h.signal).mono fun _ hi => hi.1.witness hi.2.ne'

theorem upper_limit : Tendsto (fun i => upperCost (ρ i) (s i) (e i) * factor (r i) (s i)^2)
    atTop (𝓝 1) := by
  have he := ((h.small.const_add 1).div h.contrast one_ne_zero).pow 2
  norm_num at he
  apply he.congr'
  filter_upwards [h.positive,h.signal] with i hi hs
  have hr := root_pos (s i)
  simp only [upperCost,factor]
  field_simp

theorem lower_limit : Tendsto (fun i => lowerCost (ρ i) (s i) (e i) * factor (r i) (s i)^2)
    atTop (𝓝 1) := by
  have he := (((tendsto_const_nhds (x:=(1:ℝ))).sub h.small).div h.contrast one_ne_zero).pow 2
  norm_num at he
  apply he.congr'
  filter_upwards [h.positive,h.signal] with i hi hs
  have hr := root_pos (s i)
  simp only [lowerCost,factor]
  field_simp

theorem law : Tendsto (fun i => Mixed.cost (ρ i) * factor (r i) (s i)^2)
    atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h.lower_limit h.upper_limit <;>
    filter_upwards [h.finite,h.signal,h.small.eventually_le_const zero_lt_one] with i hi hs he
  · exact mul_le_mul_of_nonneg_right (hi.sandwich hs.ne' he).1 (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (hi.sandwich hs.ne' he).2 (sq_nonneg _)

end Tracking

end Squeezing.DiffuseSpin
