module

public import Squeezing.PolarizationOptimum

@[expose] public section

/-!
# Mixed-product protocols with variable polarization
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


structure Protocol {n : ℕ → ℕ} (ρ : ∀ k, ℝ → Op (n k+2)) (p : ℕ → ℝ)
    (a : ℝ) (R : ℕ → ℝ) : Prop where
  size : Tendsto n atTop atTop
  range : ∀ᶠ k in atTop, 0 < p k ∧ p k ≤ 1
  coupling : a ≠ 0
  continuous : ∀ k, Continuous (ρ k)
  finite : ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t →
    ProductCost.Transfer (ρ k t) (p k) (a*t/2) (R k)

def duration (m : ℕ) (b : ℝ) := Real.sqrt (particles m)/radius m b

theorem duration_pos (m : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < duration m b := div_pos (Real.sqrt_pos.mpr (size_pos _)) (rad_pos _ hb)

theorem duration_cube (m : ℕ) {b : ℝ} (hb : 0 < b) :
    duration m b ^ 3 = particles m / b := by
  have hn := size_pos m
  rw [duration,div_pow,rad_cube _ hb.le,pow_succ,Real.sq_sqrt hn.le]
  field_simp

open GraphCost (times best clock uniform window_bound)
variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p t R : ℕ → ℝ} {a b C : ℝ}

theorem clock_coordinate (m : ℕ) (ha : a ≠ 0) (hb : 0 < b) :
    |coordinate m b (a*(clock a*duration m b)/2)| = Optimal.angle 1 := by
  have hv := rad_pos m hb
  have hn := size_pos m
  have ht := duration_pos m hb
  have hc := GraphCost.clock_pos ha
  rw [coordinate,abs_mul,abs_of_pos hv,abs_div,abs_of_pos (Real.sqrt_pos.mpr hn),
    abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_of_pos (mul_pos hc ht),clock,duration]
  field_simp

namespace Protocol

variable (h : Protocol ρ p a R)
include h

theorem positive : ∀ᶠ k in atTop, 0 < p k := h.range.mono fun _ hk => hk.1

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Protocol (n:=n ∘ φ) (fun k => ρ (φ k)) (p ∘ φ) a (R ∘ φ) :=
  ⟨h.size.comp hφ,hφ.eventually h.range,h.coupling,fun _ => h.continuous _,hφ.eventually h.finite⟩

theorem reading (ht : ∀ᶠ k in atTop, 0 ≤ t k) :
    Reading (n:=n) (fun k => ρ k (t k)) p (fun k => a*t k/2) R :=
  ⟨h.size,h.range,(h.finite.and ht).mono fun _ hk => hk.1 _ hk.2⟩

theorem at_clock (hr : Regime n p R) :
    let t₀ := fun k => clock a*duration (n k) (p k)
    Tendsto (fun k => factor (n k) (p k)*cost (ρ k (t₀ k))) atTop (𝓝 (Optimal.minimum 1)) ∧
    Tendsto (fun k => factor (n k) (p k)*trialCost (ρ k (t₀ k))) atTop (𝓝 (Optimal.minimum 1)) ∧
    ∀ᶠ k in atTop, Witness (ρ k (t₀ k)) (trialCost (ρ k (t₀ k))) := by
  let t₀ := fun k => clock a*duration (n k) (p k)
  have hh := h.reading (t:=t₀) (h.positive.mono fun _ hk => (mul_pos (GraphCost.clock_pos h.coupling)
    (duration_pos _ hk)).le)
  have hx : Tendsto (fun k => |coordinate (n k) (p k) (a*t₀ k/2)|)
      atTop (𝓝 (Optimal.angle 1)) :=
    tendsto_const_nhds.congr' (h.positive.mono fun _ hk => (clock_coordinate _ h.coupling hk).symm)
  have hs := hh.scaled hr (Optimal.angle_pos zero_lt_one) hx
  refine ⟨hs.1,hs.2,?_⟩
  filter_upwards [hh.centered,hh.signal hr (hh.early hr hx)] with k hk hp
  exact hk.trial hp

theorem in_window (hg : Tendsto (fun k => radius (n k) (p k)) atTop atTop) (hC : 0 < C) :
    ∀ᶠ k in atTop, clock a*duration (n k) (p k) ∈ times (n k) C := by
  have hh := (tendsto_const_nhds (x:=clock a)).div_atTop hg
  filter_upwards [h.positive,hh.eventually_lt_const hC] with k hk ht
  refine ⟨(mul_pos (GraphCost.clock_pos h.coupling) (duration_pos _ hk)).le,?_⟩
  exact le_trans (le_of_eq (by rw [duration]; ring))
    (mul_le_mul_of_nonneg_right ht.le (Real.sqrt_nonneg _))

end Protocol

end Squeezing.Polarization
