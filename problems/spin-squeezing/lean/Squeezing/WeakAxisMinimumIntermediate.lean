module

public import Squeezing.WeakAxisMinimumOptimum
public import Squeezing.GraphCostAngularWindow

@[expose] public section

/-!
# Relative squeezing throughout the intermediate range

Divide the comparison error by the shear itself to see why it suffices
even far before the first minimum. After the minimum the growth of the
ideal determinant absorbs the growth of that error.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


variable {ρ : ∀ k, Op (n k+2)} {m : ℕ} {s e : ℝ}

def adjusted (m : ℕ) (s e : ℝ) := slope m (s/scale m) e

theorem adjusted_eq (hs : 0 < s) (m : ℕ) (e : ℝ) :
    adjusted m s e /Real.sqrt (particles m) = 2*e*(s⁻¹+(scale m)⁻¹) := by
  have hn := scale_positive m
  rw [adjusted,slope,root_scale]
  field_simp
  ring

theorem adjusted_small (hn : Tendsto n atTop atTop) (hz : Tendsto z atTop atTop)
    (he : Tendsto δ atTop (𝓝 0)) :
    Small n (fun k => adjusted (n k) (z k) (δ k)) := by
  have hu := (he.const_mul 2).mul (hz.inv_tendsto_atTop.add (scale_top hn).inv_tendsto_atTop)
  rw [mul_zero,zero_mul] at hu
  exact hu.congr' ((hz.eventually_gt_atTop 0).mono fun _ hk => (adjusted_eq hk _ _).symm)

theorem adjusted_bound (hs : 0 < s) (he : 0 ≤ e) (m : ℕ) :
    0 ≤ |s| *adjusted m s e /Real.sqrt (particles m) / Real.sqrt (prediction m s 0) ∧
    |s| *adjusted m s e /Real.sqrt (particles m) / Real.sqrt (prediction m s 0) ≤ 8*e := by
  have h := scale_positive m
  have hu := (bending_dominates m s).1
  rw [abs_of_pos hs] at hu
  have hm : 1 ≤ Real.sqrt (prediction m s 0) := by
    rw [←Real.sqrt_one,Real.sqrt_le_sqrt_iff (prediction_pos _ _ (le_refl 0)).le]
    simpa only [add_zero] using prediction_lower m s 0
  have hx : |s| *adjusted m s e /Real.sqrt (particles m) = tolerance m s e := by
    rw [mul_div_assoc,adjusted_eq hs,abs_of_pos hs,tolerance]
    field_simp
  rw [hx,tolerance]
  refine ⟨by positivity, (div_le_iff₀ (zero_lt_one.trans_le hm)).mpr ?_⟩
  linear_combination 2*e*hu + 2*e*hm

theorem adjusted_relative (hz : Tendsto z atTop atTop)
    (he : Tendsto δ atTop (𝓝 0)) (hd : ∀ᶠ k in atTop, 0 ≤ δ k) (n : ℕ → ℕ) :
    Relative n z (fun k => adjusted (n k) (z k) (δ k)) := by
  have hu := he.const_mul 8
  rw [mul_zero] at hu
  have hb := ((hz.eventually_gt_atTop 0).and hd).mono fun k hk =>
    adjusted_bound hk.1 hk.2 (n k)
  exact squeeze_zero' (hb.mono fun _ hk => hk.1) (hb.mono fun _ hk => hk.2) hu

theorem comparison (hn : Tendsto n atTop atTop) (hz : Tendsto z atTop atTop)
    (he : Tendsto δ atTop (𝓝 0)) (hd : ∀ᶠ k in atTop, 0 ≤ δ k)
    (h : ∀ᶠ k in atTop, Readout (ρ k) (z k) (δ k)) :
    GraphCost.Sequence ρ z (fun k => adjusted (n k) (z k) (δ k)) := by
  refine ⟨hn,?_,adjusted_small hn hz he⟩
  filter_upwards [h,hz.eventually_gt_atTop 0,hd] with k hk hs he'
  exact hk.transfer (div_pos hs (scale_positive _)) he'
    (div_mul_cancel₀ _ (scale_positive _).ne').le

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem intermediate (hz : Tendsto (fun k => a k*t k/2) atTop atTop)
    (ht : Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Vanishing (fun k => quench (H k) (t k)) ∧
    Tendsto (fun k => magnetization (quench (H k) (t k))) atTop (𝓝 1) ∧
    Tendsto (fun k => cost (quench (H k) (t k))/target (n k) (a k*t k/2) 0) atTop (𝓝 1) ∧
    Tendsto (fun k => trialCost (quench (H k) (t k))/target (n k) (a k*t k/2) 0) atTop (𝓝 1) := by
  have hg : Tendsto (fun k => (a k*t k/2)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hz
  have h := comparison p.size hz p.error p.nn
    (p.sample (p.positive_time (hz.eventually (eventually_ge_atTop 0))))
  have he := adjusted_relative hz p.error p.nn n
  obtain ⟨hu,hc⟩ := h.relative_law ht he hg
  exact ⟨(vanishing_iff h.centered).mpr ⟨h.signal ht,hu⟩,h.polarized ht,hc,h.trial ht he hg⟩

end Protocol

end Minimum
end Squeezing.WeakAxis
