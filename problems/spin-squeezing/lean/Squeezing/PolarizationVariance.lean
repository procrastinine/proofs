module

public import Squeezing.PolarizationReading

@[expose] public section

/-!
# Transferring the determinant through the first collapse
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


theorem weighted_error {m : ℕ} {b : ℝ} (hb : 0 < b) (r t : ℝ) :
    |t| *r/Real.sqrt (particles m)/Real.sqrt (weight (coordinate m b t)) ≤
      3 * |r/radius m b| := by
  have hn := size_pos m
  have hr := rad_pos m hb
  have hw := weight_pos (coordinate m b t)
  calc
    _ = (|coordinate m b t| /Real.sqrt (weight (coordinate m b t))) * (r/radius m b) := by
      rw [show |coordinate m b t| = |t| /Real.sqrt (particles m)*radius m b by
        rw [coordinate,abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos hr]]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (bound _) (abs_nonneg _))

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K C a : ℝ}

namespace Reading

variable (h : Reading ρ p s R) (hr : Regime n p R)
include h hr
variable (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K))
include ht

theorem signal : ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0 :=
  ((h.contrast (hr.precision h.nonnegative) ht).eventually_ne (Real.exp_pos _).ne').mono
    fun _ hk => (div_ne_zero_iff.mp hk).1

theorem det_reference :
    ∃ d : ℝ, 0 < d ∧ (K = 0 → d = 1) ∧
      Tendsto (fun k => determinant (n k) (p k) (s k/particles (n k)) /
        weight (coordinate (n k) (p k) (s k))) atTop (𝓝 d) := by
  by_cases hk : K = 0
  · subst K
    refine ⟨1,zero_lt_one,fun _ => rfl,?_⟩
    apply (ideal_early h.size (h.range.mono fun _ u => ⟨u.1.le,u.2⟩) ht).congr'
    filter_upwards [h.nonnegative] with k hp
    rw [weight_eq _ hp]
  obtain ⟨d,hd,hd'⟩ := ideal_collapse h.size h.positive hr.growth ht hk
  exact ⟨d,hd,fun h₀ => (hk h₀).elim,hd'⟩

theorem variance :
    ∃ d : ℝ, 0 < d ∧ (K = 0 → d = 1) ∧
      Tendsto (fun k => spinDet (ρ k)/weight (coordinate (n k) (p k) (s k))) atTop (𝓝 d) := by
  obtain ⟨d,hd,hz,hi⟩ := h.det_reference hr ht
  refine ⟨d,hd,hz,?_⟩
  have he := hr.small.abs.const_mul 3
  rw [abs_zero,mul_zero] at he
  have hh : Tendsto (fun k => Real.sqrt (spinDet (ρ k)/weight
      (coordinate (n k) (p k) (s k)))) atTop (𝓝 (Real.sqrt d)) := by
    apply close_limit hi.sqrt he
    filter_upwards [h.finite,h.positive] with k hk hp
    have hw := weight_pos (coordinate (n k) (p k) (s k))
    rw [Real.sqrt_div' _ hw.le,Real.sqrt_div' _ hw.le,←sub_div,abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right hk.residual (Real.sqrt_nonneg _)).trans
      (weighted_error hp _ _)
  have hu := hh.pow 2
  rw [Real.sq_sqrt hd.le] at hu
  apply hu.congr'
  filter_upwards [h.centered] with k hk
  exact Real.sq_sqrt (div_nonneg hk.det_nonnegative (weight_pos _).le)

end Reading

end Squeezing.Polarization
