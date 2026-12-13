module

public import Squeezing.PolarizationProfile

@[expose] public section

/-!
# Attaining the optimal coefficient and identifying all optimal shears
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


theorem gain_abs (x : ℝ) : gain |x| = gain x := by
  rw [gain,gain,weight,weight,sq_abs,Even.pow_abs (by decide : Even (6:ℕ))]

theorem gain_maximum {x : ℕ → ℝ}
    (hg : Tendsto (fun k => gain (x k)) atTop (𝓝 (Optimal.minimum 1)⁻¹)) :
    Tendsto (fun k => |x k|) atTop (𝓝 (Optimal.angle 1)) := by
  have hm := Optimal.minimum_pos zero_lt_one
  have hc := ProductCost.curvature_pos zero_lt_one
  have hw := hg.inv₀ (inv_pos.mpr hm).ne'
  rw [inv_inv] at hw
  have hs := ((hw.sub_const (Optimal.minimum 1)).div_const (ProductCost.curvature 1)).sqrt
  rw [sub_self,zero_div,Real.sqrt_zero] at hs
  apply close_limit tendsto_const_nhds hs
  filter_upwards [hg.eventually_ne (inv_pos.mpr hm).ne'] with k hk
  have hv : x k ≠ 0 := fun he => hk (by rw [he,gain_zero])
  rw [gain_inv hv,←Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ hc]
  have hh := ProductCost.gap zero_lt_one hv
  unfold ProductCost.barrier at hh
  linarith only [hh]

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K C a : ℝ}

namespace Reading

variable (h : Reading ρ p s R) (hr : Regime n p R)
include h hr

theorem early {b : ℝ} (hx : Tendsto (fun k => |coordinate (n k) (p k) (s k)|) atTop (𝓝 b)) :
    Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  have hu := hx.div_atTop hr.growth
  apply close_limit tendsto_const_nhds hu
  filter_upwards [h.positive] with k hk
  rw [sub_zero,coordinate,abs_mul,abs_of_pos (rad_pos _ hk),mul_div_cancel_right₀ _
    (rad_pos _ hk).ne']

theorem scaled {b : ℝ} (hb : 0 < b)
    (hx : Tendsto (fun k => |coordinate (n k) (p k) (s k)|) atTop (𝓝 b)) :
    Tendsto (fun k => factor (n k) (p k)*cost (ρ k)) atTop (𝓝 (coefficient 1 b)) ∧
    Tendsto (fun k => factor (n k) (p k)*trialCost (ρ k)) atTop (𝓝 (coefficient 1 b)) := by
  have ht := h.early hr hx
  have hg : Tendsto (fun k => gain (coordinate (n k) (p k) (s k))) atTop (𝓝 (gain b)) :=
    (gain_continuous.continuousAt.tendsto.comp hx).congr fun _ => gain_abs _
  have hh {c : ℕ → ℝ} (hc : Tendsto (fun k => (c k)⁻¹ -
      gain (coordinate (n k) (p k) (s k))) atTop (𝓝 0)) :
      Tendsto c atTop (𝓝 (coefficient 1 b)) := by
    have hv := hc.add hg
    simp only [sub_add_cancel,zero_add] at hv
    simpa only [Pi.inv_apply,inv_inv,gain_inv hb.ne'] using! hv.inv₀ (gain_pos hb.ne').ne'
  exact ⟨hh (h.profile hr ht),hh (h.trial_profile hr ht)⟩

theorem location (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C)
    (hc : Tendsto (fun k => factor (n k) (p k)*cost (ρ k)) atTop (𝓝 (Optimal.minimum 1))) :
    Tendsto (fun k => |coordinate (n k) (p k) (s k)|) atTop (𝓝 (Optimal.angle 1)) := by
  have hi := (hc.inv₀ (Optimal.minimum_pos zero_lt_one).ne').sub (h.uniform_law hr hb).1
  rw [sub_zero] at hi
  apply gain_maximum
  exact hi.congr fun k => by simp

theorem lower {b : ℝ} (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C)
    (hq : 0 < b) (hu : b < Optimal.minimum 1) :
    ∀ᶠ k in atTop, b < factor (n k) (p k)*cost (ρ k) := by
  have hv := sub_pos.mpr (one_div_lt_one_div_of_lt hq hu)
  simp only [one_div] at hv
  filter_upwards [h.centered,h.positive,h.uniform_signal hr hb,
    (h.uniform_law hr hb).1.eventually_lt_const hv] with k hk hp hs he
  have hl := hk.cost_positive hs
  have hf := factor_pos (n k) hp
  apply lt_of_one_div_lt_one_div (by positivity)
  rw [one_div,one_div]
  linarith only [he,gain_bound (coordinate (n k) (p k) (s k))]

end Reading

end Squeezing.Polarization
