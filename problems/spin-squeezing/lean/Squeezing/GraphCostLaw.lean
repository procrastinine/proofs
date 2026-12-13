module

public import Squeezing.GraphCostSequence

@[expose] public section

/-!
# The relative squeezing law between bounded and square-root times

The residual error need only be small in units of the predicted
standard deviation. In particular, the error in the normalized spin
action may diverge beyond the cube-root time scale.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ}

def Relative (n : ℕ → ℕ) (s R : ℕ → ℝ) :=
  Tendsto (fun k => |s k| * R k/Real.sqrt (particles (n k))/
    Real.sqrt (prediction (n k) (s k) 0)) atTop (𝓝 0)

theorem nonzero (hg : Tendsto (fun k => s k^2) atTop atTop) :
    ∀ᶠ k in atTop, s k ≠ 0 :=
  (hg.eventually_gt_atTop 0).mono fun _ hk => sq_pos_iff.mp hk

theorem target_small (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k)))
      atTop (𝓝 0)) (hg : Tendsto (fun k => s k^2) atTop atTop) :
    Tendsto (fun k => target (n k) (s k) 0) atTop (𝓝 0) := by
  have hh := hg.inv_tendsto_atTop.add ((ht.pow 4).div_const 6)
  norm_num at hh
  apply hh.congr'
  filter_upwards [nonzero hg] with k hk
  rw [target_split _ hk,add_zero,one_div]

theorem target_positive (hg : Tendsto (fun k => s k^2) atTop atTop) :
    ∀ᶠ k in atTop, 0 < target (n k) (s k) 0 := by
  filter_upwards [nonzero hg] with k hk
  exact div_pos (prediction_pos _ _ (le_refl 0)) (sq_pos_of_ne_zero hk)

namespace Sequence

variable {κ : ℝ} (h : Sequence ρ s R κ)
include h

theorem relative (hR : Sharp n R) : Relative n s R := by
  have hh := (show Tendsto _ _ _ from hR).abs.const_mul 3
  rw [abs_zero,mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [h.finite] with k hk
    exact div_nonneg hk.comparison.err_nonneg (Real.sqrt_nonneg _)
  filter_upwards with k
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact perturbation_bound _ _ _

theorem late (hR : Critical n R)
    (hx : Tendsto (fun k => (s k/scale (n k))^2) atTop atTop) : Relative n s R := by
  obtain ⟨C,hC,hb⟩ := hR
  apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=3*C)).div_atTop hx)
  · filter_upwards [h.finite] with k hk
    exact div_nonneg hk.comparison.err_nonneg (Real.sqrt_nonneg _)
  filter_upwards [hb,nonzero hx] with k hk hs
  apply (perturbation_late _ (div_ne_zero_iff.mp hs).1 _).trans
  exact div_le_div_of_nonneg_right (by gcongr) (sq_nonneg _)

variable (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0))
include ht

theorem polarized : Tendsto (fun k => magnetization (ρ k)) atTop (𝓝 1) := by
  simpa using h.contrast ht

theorem necessary (hc : Tendsto (fun k => cost (ρ k)) atTop (𝓝 0)) :
    Tendsto (fun k => s k^2) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  have hu := hc.mul ((((show Tendsto _ _ _ from h.strength).const_add 1).pow 2).const_mul C
    |>.const_add 2)
  rw [zero_mul] at hu
  filter_upwards [h.finite,h.signal ht,hu.eventually_lt_const zero_lt_one] with k hk hp hl
  by_contra! hs
  exact hl.not_ge ((hk.cost_lower hp).trans (mul_le_mul_of_nonneg_left
    (by rw [mul_pow]; gcongr) (hk.centered.cost_positive hp).le))

variable (he : Relative n s R)
include he

theorem variance :
    Tendsto (fun k => spinDet (ρ k)/prediction (n k) (s k) 0) atTop (𝓝 1) := by
  apply h.det_limit zero_le_one (Eventually.of_forall fun _ => prediction_pos _ _ (le_refl 0)) _ he
  simpa only [one_pow,one_mul,prediction,bending,add_zero] using
    Diffusive.early_determinant h.size ht 1

variable (hg : Tendsto (fun k => s k^2) atTop atTop)
include hg

theorem trial : Tendsto (fun k => trialCost (ρ k)/target (n k) (s k) 0)
    atTop (𝓝 1) := by
  have hu := (h.variance ht he).div (((h.polarized ht).pow 2).mul
    (hg.inv_tendsto_atTop.add ((h.response ht (nonzero hg)).pow 2))) (by norm_num)
  norm_num at hu
  apply hu.congr'
  filter_upwards [nonzero hg,h.signal ht] with k hk hp
  have := prediction_pos (n k) (s k) (le_refl 0)
  rw [Pi.div_apply,trialCost,target]
  field_simp

theorem relative_law :
    Tendsto (fun k => trialCost (ρ k)) atTop (𝓝 0) ∧
    Tendsto (fun k => cost (ρ k)/target (n k) (s k) 0) atTop (𝓝 1) :=
  cost_of_trial h.centered (h.signal ht) (target_positive hg) (target_small ht hg)
    (h.trial ht he hg)

omit he in
/-- Both the true optimum and one physical axis have the leading
cost s⁻²+s⁴/(6N²), for either sign of the shear. -/
theorem law (hR : Sharp n R) :
    Vanishing ρ ∧
    Tendsto (fun k => cost (ρ k)/target (n k) (s k) 0) atTop (𝓝 1) ∧
    Tendsto (fun k => trialCost (ρ k)/target (n k) (s k) 0) atTop (𝓝 1) := by
  have h₁ := h.relative hR
  obtain ⟨ht',hc⟩ := h.relative_law ht h₁ hg
  exact ⟨(vanishing_iff h.centered).mpr ⟨h.signal ht,ht'⟩,hc,h.trial ht h₁ hg⟩

end Sequence
end Squeezing.GraphCost
