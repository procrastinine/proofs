module

public import Squeezing.PolarizationDecision

@[expose] public section

/-!
# The full critical crossover in physical time
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

open GraphCost (times best clock uniform window_bound)
variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p t R : ℕ → ℝ} {a b C : ℝ}

variable {x : ℝ}

theorem coefficient_rescale (hb : 0 < b) (hx : 0 < x) :
    coefficient 1 (x*b^(1/3:ℝ))/b^(10/3:ℝ) = coefficient b x := by
  let w := b^(1/3:ℝ)
  have hw : 0 < w := by unfold w; positivity
  have h₁ : w^3 = b := by
    rw [show w=b^(1/3:ℝ) by rfl,←Real.rpow_mul_natCast hb.le]
    norm_num
  have h₂ : b^(10/3:ℝ) = w^10 := by
    unfold w
    rw [←Real.rpow_mul_natCast hb.le]
    norm_num
  change coefficient 1 (x*w)/_ = _
  rw [h₂,←h₁,coefficient,coefficient]
  field_simp

theorem minimum_rescale (hb : 0 < b) :
    Optimal.minimum 1/b^(10/3:ℝ) = Optimal.minimum b := by
  rw [ProductCost.minimum_value hb,ProductCost.minimum_value zero_lt_one,Real.one_rpow]
  ring

theorem recover {q : ℕ → ℝ} {c : ℝ} (hp : ∀ᶠ k in atTop, 0 < p k)
    (hs : Tendsto (fun k => scaledInput (n k) (p k)) atTop (𝓝 b)) (hb : 0 < b)
    (hq : Tendsto (fun k => factor (n k) (p k)*q k) atTop (𝓝 c)) :
    Tendsto q atTop (𝓝 (c/b^(10/3:ℝ))) := by
  have hv : Tendsto (fun k => factor (n k) (p k)) atTop (𝓝 (b^(10/3:ℝ))) := by
    apply (((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤10/3)).tendsto _).comp hs).congr'
    exact hp.mono fun _ hk => (factor_eq _ hk.le).symm
  apply (hq.div hv (by positivity)).congr'
  filter_upwards [hp] with k hk
  rw [Pi.div_apply,mul_div_cancel_left₀ _ (factor_pos _ hk).ne']

namespace Protocol

variable (h : Protocol ρ p a R) (hr : Regime n p R)
    (hs : Tendsto (fun k => scaledInput (n k) (p k)) atTop (𝓝 b)) (hb : 0 < b)
include h hr hs hb

theorem critical_minimum (hC : 0 < C) :
    Tendsto (fun k => best (ρ k) C) atTop (𝓝 (Optimal.minimum b)) := by
  rw [←minimum_rescale hb]
  exact recover h.positive hs hb (h.minimum hr hC)

theorem crossover (ht : ∀ᶠ k in atTop, 0 ≤ t k) (hx : 0 < x)
    (hu : Tendsto (fun k => |a*t k/2|/boundaryTime (n k)) atTop (𝓝 x)) :
    Tendsto (fun k => cost (ρ k (t k))) atTop (𝓝 (coefficient b x)) ∧
    Tendsto (fun k => trialCost (ρ k (t k))) atTop (𝓝 (coefficient b x)) ∧
    (∀ᶠ k in atTop, Witness (ρ k (t k)) (trialCost (ρ k (t k)))) := by
  have hh := h.reading ht
  have hv := ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/3)).tendsto _).comp hs
  have he : Tendsto (fun k => |coordinate (n k) (p k) (a*t k/2)|)
      atTop (𝓝 (x*b^(1/3:ℝ))) := by
    apply (hu.mul hv).congr'
    filter_upwards [h.positive] with k hk
    rw [coordinate_boundary _ hk.le,abs_mul,abs_div _ (boundaryTime (n k)),abs_of_pos (boundary_pos _),
      abs_of_pos (Real.rpow_pos_of_pos (input_pos _ hk) _)]
    rfl
  obtain ⟨h₁,h₂⟩ := hh.scaled hr (by positivity) he
  rw [←coefficient_rescale hb hx]
  refine ⟨recover h.positive hs hb h₁,recover h.positive hs hb h₂,?_⟩
  filter_upwards [hh.centered,hh.signal hr (hh.early hr he)] with k hk hs'
  exact hk.trial hs'

end Protocol

end Squeezing.Polarization
