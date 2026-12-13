module

public import Squeezing.PairCost

@[expose] public section

/-!
# A detector for finite response and diverging variance
-/

noncomputable section
namespace Squeezing.PairNoise
open Filter
open scoped Topology

open ChainOperators Conjecture Mixed MixedNoise OAT
open scoped InnerProductSpace
open CollectiveTraces

variable {N : ℕ} {ρ : Op N}

theorem divided_bounds (h : Centered ρ) (hp : magnetization ρ ≠ 0) :
    spinDet ρ / (magnetization ρ^2 * (1+secondY ρ)) ≤ cost ρ ∧
    cost ρ ≤ spinDet ρ / (magnetization ρ^2 * secondY ρ) := by
  have hd : 0 < spinDet ρ := lt_of_lt_of_le (sq_pos_of_ne_zero hp) h.det_lower
  have hy : 0 < secondY ρ := by unfold spinDet at hd; nlinarith
  constructor
  · refine le_trans ?_ (h.cost_bounds hp).1
    have ht := h.trial_nonnegative
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hi := Centered.trial_identity hp
    unfold spinDet at hi ⊢
    exact le_of_eq (by linear_combination -hi)
  let g := cross ρ / secondY ρ
  let w := unitScale g
  have hw : w^2 ≤ 1 := by nlinarith only [scale_unit g,sq_nonneg (-g*unitScale g)]
  have hv : Witness ρ (spinDet ρ / (magnetization ρ^2 * secondY ρ)) := by
    rw [h.plane]
    refine ⟨hp, -g*w,w,by rw [add_comm]; exact scale_unit g,?_⟩
    calc
      _ = spinDet ρ / secondY ρ * w^2 := by
        unfold g spinDet
        field_simp
        ring
      _ ≤ spinDet ρ / secondY ρ := mul_le_of_le_one_right (by positivity) hw
      _ = _ := by field_simp
  exact csInf_le ⟨0,fun _ hq => h.witness_nonnegative hq⟩ hv

/-- For a large transverse covariance, regressing the conserved
spin on the other spin is accurate even when the response is weak. -/
theorem cost_from_moments {M : ℕ → ℕ} {σ : ∀ k, Op (M k)} {T : ℕ → ℝ}
    {p v d : ℝ} (hp : p ≠ 0) (hv : 0 < v) (hc : ∀ᶠ k in atTop, Centered (σ k))
    (hT : Tendsto T atTop atTop)
    (hp' : Tendsto (fun k => magnetization (σ k)) atTop (𝓝 p))
    (hy : Tendsto (fun k => secondY (σ k)/T k) atTop (𝓝 v))
    (hd : Tendsto (fun k => spinDet (σ k)/T k) atTop (𝓝 d)) :
    Tendsto (fun k => cost (σ k)) atTop (𝓝 (d/(p^2*v))) := by
  have hb := hT.eventually (eventually_gt_atTop 0)
  have hm := hp'.eventually_ne hp
  have hu := hd.div ((hp'.pow 2).mul hy) (by positivity)
  have hh := hT.inv_tendsto_atTop.add hy
  rw [zero_add] at hh
  have hl := hd.div ((hp'.pow 2).mul hh) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hc,hb,hm] with k h₁ h₂ h₃
    refine le_trans (le_of_eq ?_) (divided_bounds h₁ h₃).1
    rw [Pi.div_apply,Pi.inv_apply,←one_div,←add_div,←mul_div_assoc,div_div_div_cancel_right₀ h₂.ne']
  filter_upwards [hc,hb,hm] with k h₁ h₂ h₃
  refine le_trans (divided_bounds h₁ h₃).2 (le_of_eq ?_)
  rw [Pi.div_apply,←mul_div_assoc,div_div_div_cancel_right₀ h₂.ne']

end Squeezing.PairNoise
