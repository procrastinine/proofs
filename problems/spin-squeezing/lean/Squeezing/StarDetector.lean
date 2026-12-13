module

public import Squeezing.StarRegression

@[expose] public section

/-!
# From a spin-vector expansion to a covariance estimate
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace

/-- In a charge representation, the measured vector has a small
absolute error in norm. The two scalar identities are the normalization
by √N/2 of a vector measured in the physical spin density. -/
structure Expansion {N : ℕ} (σ : Op N) (s H F : ℝ) (L M : ℂ) (ε : ℝ) : Prop where
  centered : Centered σ
  action : ∃ y : Components N, ‖y‖^2 = secondY σ ∧ fit (main N 0) y = cross σ ∧
    ‖y-(symmetric N s H F+excited N L M)‖ ≤ ε

namespace Expansion

variable {N : ℕ} {σ : Op N} {s H F ε : ℝ} {L M : ℂ}

theorem covariance (h : Expansion σ s H F L M ε) :
    |cross σ - (s + shift N H F)| ≤ ε ∧
    |Real.sqrt (spinDet σ) - Real.sqrt (predicted N H F L M)| ≤ ε := by
  obtain ⟨y,hy,hb,he⟩ := h.action
  have hn := h.centered.size
  obtain ⟨h₁,h₂⟩ := perpendicular N s H F L M
  obtain ⟨h₃,h₄⟩ := regression (unit hn) h₁ h₂ y
  rw [hb,projection hn] at h₃
  rw [main_noise hn,excited_norm hn,PairNoise.noise,hy,hb] at h₄
  exact ⟨h₃.trans he,h₄.trans he⟩

end Expansion

structure Path {N : ℕ → ℕ} (σ : ∀ k, Op (N k)) (s H F : ℕ → ℝ) (L M : ℕ → ℂ)
    (ε : ℕ → ℝ) : Prop where
  size : Tendsto N atTop atTop
  finite : ∀ᶠ k in atTop, Expansion (σ k) (s k) (H k) (F k) (L k) (M k) (ε k)
  error : Tendsto ε atTop (𝓝 0)
  contrast : Tendsto (fun k => magnetization (σ k)) atTop (𝓝 1)

variable {N : ℕ → ℕ} {σ : ∀ k, Op (N k)} {s H F ε m : ℕ → ℝ} {L M : ℕ → ℂ}

namespace Path

variable (h : Path σ s H F L M ε)
include h

theorem centered : ∀ᶠ k in atTop, Centered (σ k) :=
  h.finite.mono fun _ hk => hk.centered

theorem signal : ∀ᶠ k in atTop, magnetization (σ k) ≠ 0 :=
  h.contrast.eventually_ne one_ne_zero

theorem variance : Tendsto (fun k =>
    spinDet (σ k) / predicted (N k) (H k) (F k) (L k) (M k)) atTop (𝓝 1) := by
  have hh : Tendsto (fun k =>
      Real.sqrt (spinDet (σ k) / predicted (N k) (H k) (F k) (L k) (M k)))
      atTop (𝓝 1) := by
    apply close_limit tendsto_const_nhds h.error
    filter_upwards [h.finite] with k hk
    have ht := normalized_root (d:=0) le_rfl
      (show 1+0 ≤ predicted (N k) (H k) (F k) (L k) (M k) by
        rw [add_zero]; exact predicted_ge hk.centered.size _ _ _ _) hk.covariance.2
    have hw : 0 < predicted (N k) (H k) (F k) (L k) (M k) :=
      zero_lt_one.trans_le (predicted_ge hk.centered.size _ _ _ _)
    simpa only [div_self hw.ne',add_zero,Real.sqrt_one,div_one] using ht
  have hu := hh.pow 2
  rw [one_pow] at hu
  apply hu.congr'
  filter_upwards [h.centered] with k hk
  exact Real.sq_sqrt (div_nonneg hk.det_nonnegative
    (zero_le_one.trans (predicted_ge hk.size _ _ _ _)))

theorem offset : Tendsto (fun k => cross (σ k) -
    (s k+shift (N k) (H k) (F k))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (h.finite.mono
    fun _ hk => hk.covariance.1) h.error

end Path

end Squeezing.Star
