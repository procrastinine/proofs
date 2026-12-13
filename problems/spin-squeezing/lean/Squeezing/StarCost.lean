module

public import Squeezing.StarLimit

@[expose] public section

/-!
# The optimum over all physical readout axes for two variance scales
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace

variable {N : ℕ → ℕ} {σ : ∀ k, Op (N k)} {s H F ε m : ℕ → ℝ} {L M : ℕ → ℂ}

variable {v : ℕ → ℝ} {a b f r d : ℝ} {l p : ℂ}

/-- A large response with a smaller transverse error. No power law
or differentiability is required of the two scales. -/
theorem strong_response (hc : ∀ᶠ k in atTop, Centered (σ k))
    (hp : Tendsto (fun k => magnetization (σ k)) atTop (𝓝 1))
    (hm : Tendsto m atTop atTop) (ha : a ≠ 0)
    (hb : Tendsto (fun k => cross (σ k)/m k) atTop (𝓝 a))
    (hd : Tendsto (fun k => spinDet (σ k)/v k^2) atTop (𝓝 d))
    (hv : ∀ᶠ k in atTop, v k ≠ 0)
    (hn : Tendsto (fun k => v k/m k) atTop (𝓝 0)) :
    Vanishing σ ∧
    Tendsto (fun k => (m k/v k)^2 * cost (σ k)) atTop (𝓝 (d/a^2)) := by
  have hm₀ := hm.eventually (eventually_gt_atTop 0)
  have hp₀ := hp.eventually_ne one_ne_zero
  have ht : Tendsto (fun k => (m k/v k)^2 * trialCost (σ k)) atTop (𝓝 (d/a^2)) := by
    have hu := hd.div ((hp.pow 2).mul ((hm.inv_tendsto_atTop.pow 2).add (hb.pow 2)))
      (by positivity)
    norm_num at hu
    apply hu.congr'
    filter_upwards [hm₀,hv,hp₀] with k hk hvk hpk
    rw [Pi.div_apply,trialCost]
    field_simp
  have hl : Tendsto (fun k => trialCost (σ k)) atTop (𝓝 0) := by
    have hg := (hn.pow 2).mul ht
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hg
    apply hg.congr'
    filter_upwards [hm₀,hv] with k hk hvk
    field_simp
  refine ⟨(vanishing_iff hc).mpr ⟨hp₀,hl⟩,?_⟩
  have hh := ht.div (((hp.pow 2).mul hl).const_add 1) (by norm_num)
  rw [mul_zero,add_zero,div_one] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh ht
  · filter_upwards [hc,hp₀] with k hk hpk
    rw [Pi.div_apply,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hk.cost_bounds hpk).1 (sq_nonneg _)
  filter_upwards [hc,hp₀] with k hk hpk
  exact mul_le_mul_of_nonneg_left (hk.cost_bounds hpk).2 (sq_nonneg _)

namespace Path

variable (h : Path σ s H F L M ε)
include h

theorem resolved_cost
    (hm : Tendsto m atTop atTop) (ha : a ≠ 0)
    (hs : Tendsto (fun k => s k/m k) atTop (𝓝 a))
    (hv : ∀ᶠ k in atTop, v k ≠ 0)
    (hn : Tendsto (fun k => v k/m k) atTop (𝓝 0))
    (hr : Tendsto (fun k => (v k)⁻¹) atTop (𝓝 r))
    (hb : Tendsto (fun k => H k/v k) atTop (𝓝 b))
    (hf : Tendsto (fun k => F k/v k) atTop (𝓝 f))
    (hl : Tendsto (fun k => L k/(v k:ℂ)) atTop (𝓝 l))
    (hq : Tendsto (fun k => M k/(v k:ℂ)) atTop (𝓝 p)) :
    Vanishing σ ∧
    Tendsto (fun k => (m k/v k)^2 * cost (σ k)) atTop (𝓝 (profile r b f l p/a^2)) := by
  have hs' : Tendsto (fun k => cross (σ k)/m k) atTop (𝓝 a) := by
    have hu (Y : ℕ → ℝ) (y : ℝ) (hy : Tendsto (fun k => Y k/v k) atTop (𝓝 y)) :
        Tendsto (fun k => Y k/m k) atTop (𝓝 0) := by
      have hu' := hy.mul hn
      rw [mul_zero] at hu'
      apply hu'.congr'
      filter_upwards [hv] with k hk
      exact div_mul_div_cancel₀ hk
    simpa using h.scaled_cross hm hs (hu _ _ hb) (hu _ _ hf)
  exact strong_response h.centered h.contrast hm ha hs' (h.scaled_variance hr hb hf hl hq) hv hn

theorem sharp (hm : Tendsto m atTop atTop) (ha : a ≠ 0)
    (hs : Tendsto (fun k => s k/m k) atTop (𝓝 a))
    (hb : Tendsto H atTop (𝓝 b)) (hf : Tendsto F atTop (𝓝 f))
    (hl : Tendsto L atTop (𝓝 l)) (hp : Tendsto M atTop (𝓝 p)) :
    Vanishing σ ∧ Tendsto (fun k => m k^2 * cost (σ k)) atTop (𝓝 (profile 1 b f l p/a^2)) := by
  have hu := h.resolved_cost (v:=fun _ => 1) (r:=1) (b:=b) (f:=f) (l:=l) (p:=p)
    hm ha hs (by simp) (by simpa only [one_div] using! hm.inv_tendsto_atTop)
    (by simp) (by simpa) (by simpa) (by simpa) (by simpa)
  simpa using hu

end Path

end Squeezing.Star
