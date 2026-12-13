module

public import Squeezing.PairComparison

@[expose] public section

/-!
# The variance law on every sequence before collapse
-/

noncomputable section
namespace Squeezing.PairNoise
open Filter
open scoped Topology

open ChainOperators Conjecture Mixed MixedNoise OAT
open scoped InnerProductSpace

/-- This is a statement about vectors after normalization by √N/2.
The perturbation may grow with the number of spins, provided it
is small on the scale of the independently computed noise. -/
structure Approx {n : ℕ → ℕ} (ρ : ∀ k, Op (n k+2)) (s D e : ℕ → ℝ) : Prop where
  size : Tendsto n atTop atTop
  early : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 0)
  finite : ∀ᶠ k in atTop, Comparison (ρ k) (s k) (D k) (e k)
  error : Tendsto (fun k => e k/Real.sqrt (1+D k)) atTop (𝓝 0)
  contrast : Tendsto (fun k => magnetization (ρ k)) atTop (𝓝 1)

theorem close_limit {x y z : ℕ → ℝ} {a : ℝ}
    (hy : Tendsto y atTop (𝓝 a)) (hz : Tendsto z atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, |x k-y k| ≤ z k) : Tendsto x atTop (𝓝 a) := by
  have hl := hy.sub hz
  have hu := hy.add hz
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [h] with k hk
    linarith only [(abs_le.mp hk).1]
  filter_upwards [h] with k hk
  linarith only [(abs_le.mp hk).2]

theorem relative_limit {x y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 1))
    (h : ∀ᶠ k in atTop, |x k-1| ≤ |y k-1|) : Tendsto x atTop (𝓝 1) := by
  have ht := (hy.sub_const 1).abs
  rw [sub_self,abs_zero] at ht
  exact close_limit tendsto_const_nhds ht h

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s D e : ℕ → ℝ}

namespace Approx

variable (h : Approx ρ s D e)
include h

theorem centered : ∀ᶠ k in atTop, Centered (ρ k) :=
  h.finite.mono (fun _ hk => hk.centered)

theorem positive : ∀ᶠ k in atTop, 0 ≤ D k :=
  h.finite.mono (fun _ hk => hk.positive)

theorem signal : ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0 :=
  (h.contrast.eventually_const_lt zero_lt_one).mono (fun _ hh => hh.ne')

theorem reference : Tendsto (fun k =>
    (Mixed.determinant (n k) 1 (s k/particles (n k))+D k) /
    prediction (n k) (s k) (D k)) atTop (𝓝 1) := by
  have ht := Mixed.Diffusive.early_determinant h.size h.early 1
  simp only [one_pow,one_mul] at ht
  apply relative_limit ht
  filter_upwards [h.positive] with k hk
  exact add_noise (show 0 < 1 + bending (n k) (s k) from by linarith [bending_nonneg (n k) (s k)]) hk

/-- The normalized residual variance has a relative error tending to zero,
even when the individual covariance entries diverge faster than it does. -/
theorem variance : Tendsto (fun k => spinDet (ρ k)/prediction (n k) (s k) (D k))
    atTop (𝓝 1) := by
  have hr := h.reference.sqrt
  rw [Real.sqrt_one] at hr
  have hh : Tendsto (fun k => Real.sqrt (spinDet (ρ k)/prediction (n k) (s k) (D k)))
      atTop (𝓝 1) := by
    apply close_limit hr h.error
    filter_upwards [h.finite] with k hk
    exact normalized_root hk.positive (prediction_lower _ _ _) hk.residual
  have ht := hh.pow 2
  rw [one_pow] at ht
  apply ht.congr'
  filter_upwards [h.finite] with k hk
  exact Real.sq_sqrt (div_nonneg hk.centered.det_nonnegative
    (prediction_pos _ _ hk.positive).le)

theorem relative_shear : Tendsto (fun k =>
    (cross (ρ k)-Mixed.shear (n k) 1 (s k/particles (n k))) / Real.sqrt (1+D k))
    atTop (𝓝 0) := by
  apply close_limit tendsto_const_nhds h.error
  filter_upwards [h.finite] with k hk
  rw [sub_zero,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hk.shear (Real.sqrt_nonneg _)

end Approx

end Squeezing.PairNoise
