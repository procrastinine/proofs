module

public import Squeezing.PairNecessary

@[expose] public section

/-!
# Relative error for the optimal Wineland cost
-/

noncomputable section
namespace Squeezing.PairNoise
open Filter
open scoped Topology

open ChainOperators Conjecture Mixed MixedNoise OAT
open scoped InnerProductSpace
open CubicTime

def target (n : ℕ) (s D : ℝ) := prediction n s D / s^2

theorem target_split (n : ℕ) {s : ℝ} (hs : s ≠ 0) (D : ℝ) :
    target n s D = (1+D)/s^2 + (s/Real.sqrt (particles n))^4/6 := by
  have hn := size_pos n
  rw [target,prediction,bending,div_pow,show Real.sqrt (particles n)^4 =
    particles n^2 from by rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt hn.le]]
  field_simp
  ring

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s D e : ℕ → ℝ}

theorem shear_grows (hd : ∀ᶠ k in atTop, 0 ≤ D k)
    (hg : Tendsto (fun k => s k^2/(1+D k)) atTop atTop) :
    Tendsto (fun k => s k^2) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ hg
  filter_upwards [hd] with k hk
  exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right hk)

theorem cost_of_trial {N : ℕ → ℕ} {σ : (k : ℕ) → Op (N k)} {v : ℕ → ℝ}
    (hc : ∀ᶠ k in atTop, Centered (σ k)) (hp : ∀ᶠ k in atTop, magnetization (σ k) ≠ 0)
    (hv : ∀ᶠ k in atTop, 0 < v k) (hl : Tendsto v atTop (𝓝 0))
    (ht : Tendsto (fun k => trialCost (σ k)/v k) atTop (𝓝 1)) :
    Tendsto (fun k => trialCost (σ k)) atTop (𝓝 0) ∧
    Tendsto (fun k => cost (σ k)/v k) atTop (𝓝 1) := by
  have hu : Tendsto (fun k => trialCost (σ k)) atTop (𝓝 0) := by
    have hh := ht.mul hl
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hv] with k hk
    exact div_mul_cancel₀ _ hk.ne'
  refine ⟨hu,?_⟩
  have hb := ht.div (hu.const_add 1) (by norm_num)
  rw [add_zero,div_one] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht
  · filter_upwards [hc,hp,hv] with k h₁ h₂ h₃
    have := h₁.trial_nonnegative
    rw [Pi.div_apply,div_le_iff₀ (by positivity),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by simpa only [mul_comm] using h₁.trial_le h₂) h₃.le
  filter_upwards [hc,hp,hv] with k h₁ h₂ h₃
  exact div_le_div_of_nonneg_right (h₁.cost_bounds h₂).2 h₃.le

namespace Approx

variable (h : Approx ρ s D e) (hg : Tendsto (fun k => s k^2/(1+D k)) atTop atTop)
include h hg

theorem nonzero : ∀ᶠ k in atTop, s k ≠ 0 :=
  ((shear_grows h.positive hg).eventually (eventually_gt_atTop 0)).mono
    (fun _ hk => sq_pos_iff.mp hk)

theorem small : Tendsto (fun k => target (n k) (s k) (D k)) atTop (𝓝 0) := by
  have hh := hg.inv_tendsto_atTop.add ((h.early.pow 4).div_const 6)
  norm_num at hh
  apply hh.congr'
  filter_upwards [h.nonzero hg] with k hk
  rw [target_split _ hk]

theorem response : Tendsto (fun k => cross (ρ k)/s k) atTop (𝓝 1) := by
  have hs := (Mixed.Diffusive.early h.size (h.nonzero hg) h.early 1).2.1
  have hh : Tendsto (fun k => Real.sqrt (1+D k)/s k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hu := hg.inv_tendsto_atTop.sqrt
    rw [Real.sqrt_zero] at hu
    apply hu.congr'
    filter_upwards [h.positive] with k hk
    simp only [Pi.inv_apply,Function.comp_apply,inv_div,Real.sqrt_div (by positivity : 0 ≤ 1+D k),
      Real.sqrt_sq_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hu := hs.add (h.relative_shear.mul hh)
  rw [zero_mul,add_zero] at hu
  apply hu.congr'
  filter_upwards [h.positive,h.nonzero hg] with k hd hk
  field_simp
  ring

theorem trial : Tendsto (fun k => trialCost (ρ k) / target (n k) (s k) (D k))
    atTop (𝓝 1) := by
  have hi := (shear_grows h.positive hg).inv_tendsto_atTop
  have hu := h.variance.div ((h.contrast.pow 2).mul (hi.add ((h.response hg).pow 2)))
    (by norm_num)
  norm_num at hu
  apply hu.congr'
  filter_upwards [h.positive,h.nonzero hg,h.signal] with k hd hk hp
  have := prediction_pos (n k) (s k) hd
  rw [Pi.div_apply,trialCost,target]
  field_simp

/-- On every sequence with a diverging squared response to noise ratio,
a single realizable direction is asymptotic to the best physical cost. -/
theorem asymptotic : Tendsto (fun k => trialCost (ρ k)) atTop (𝓝 0) ∧
    Tendsto (fun k => cost (ρ k) / target (n k) (s k) (D k)) atTop (𝓝 1) := by
  refine cost_of_trial h.centered h.signal ?_ (h.small hg) (h.trial hg)
  filter_upwards [h.positive,h.nonzero hg] with k hd hk
  exact div_pos (prediction_pos _ _ hd) (sq_pos_of_ne_zero hk)

omit hg in
theorem gain_iff :
    Vanishing ρ ↔ Tendsto (fun k => s k^2/(1+D k)) atTop atTop :=
  ⟨h.necessary,fun hf => (vanishing_iff h.centered).mpr ⟨h.signal,(h.asymptotic hf).1⟩⟩

end Approx

end Squeezing.PairNoise
