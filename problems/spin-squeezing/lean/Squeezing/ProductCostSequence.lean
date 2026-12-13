module

public import Squeezing.ProductCostTransfer

@[expose] public section

/-!
# Polarization and spin covariance through the first collapse
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (Sharp particles_top compactness)
open Filter
open scoped Topology

/-- The error R may grow with N provided it is small compared with N^(1/6). -/
structure Sequence {n : ℕ → ℕ} (ρ : ∀ k, Op (n k+2)) (p : ℝ) (s R : ℕ → ℝ) : Prop where
  size : Tendsto n atTop atTop
  positive : 0 < p
  finite : ∀ᶠ k in atTop, Transfer (ρ k) p (s k) (R k)
  strength : Sharp n R

namespace Sequence

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ} {p K : ℝ}
variable (h : Sequence ρ p s R)
include h

theorem centered : ∀ᶠ k in atTop, Centered (ρ k) :=
  h.finite.mono fun _ hk => hk.centered

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Sequence (n:=n ∘ φ) (fun k => ρ (φ k)) p (s ∘ φ) (R ∘ φ) :=
  ⟨h.size.comp hφ,h.positive,hφ.eventually h.finite,h.strength.comp hφ⟩

theorem small : Tendsto (fun k => R k/Real.sqrt (particles (n k))) atTop (𝓝 0) :=
  h.strength.critical.small h.size

theorem det_limit {T : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hT : ∀ᶠ k in atTop, 0 < T k)
    (h₀ : Tendsto (fun k => determinant (n k) p (s k/particles (n k))/T k) atTop (𝓝 d))
    (he : Tendsto (fun k => |s k| *R k/Real.sqrt (particles (n k))/Real.sqrt (T k))
      atTop (𝓝 0)) :
    Tendsto (fun k => spinDet (ρ k)/T k) atTop (𝓝 d) := by
  have hh : Tendsto (fun k => Real.sqrt (spinDet (ρ k)/T k)) atTop (𝓝 (Real.sqrt d)) := by
    apply close_limit h₀.sqrt he
    filter_upwards [h.finite,hT] with k hk ht
    rw [Real.sqrt_div' _ ht.le,Real.sqrt_div' _ ht.le,←sub_div,abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hk.residual (Real.sqrt_nonneg _)
  have hu := hh.pow 2
  rw [Real.sq_sqrt hd] at hu
  apply hu.congr'
  filter_upwards [h.finite,hT] with k hk ht
  exact Real.sq_sqrt (div_nonneg hk.centered.det_nonnegative ht.le)

variable (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K))
include ht

theorem contrast_error : Tendsto (fun k => |s k| *R k/particles (n k)) atTop (𝓝 0) := by
  have hu := ht.abs.mul h.small
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards with k
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_mul_div_comm,←sq,
    Real.sq_sqrt (size_pos _).le]

theorem contrast :
    Tendsto (fun k => magnetization (ρ k)) atTop (𝓝 (p*Real.exp (-K^2/2))) :=
  close_limit (Diffusive.polarization_limit h.size ht p) (h.contrast_error ht)
    (h.finite.mono fun _ hk => hk.contrast)

theorem signal : ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0 :=
  (h.contrast ht).eventually_ne (mul_pos h.positive (Real.exp_pos _)).ne'

theorem response (hs : ∀ᶠ k in atTop, s k ≠ 0) :
    Tendsto (fun k => cross (ρ k)/s k) atTop (𝓝 (p*Real.exp (-K^2/2))) := by
  apply close_limit (Diffusive.shear_limit h.size hs ht p) h.small
  filter_upwards [h.finite,hs] with k hk hs'
  rw [←sub_div,abs_div,div_le_iff₀ (abs_pos.mpr hs')]
  exact hk.response.trans_eq (by ring)

theorem collapse (hK : K ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ Tendsto (fun k => cost (ρ k)) atTop (𝓝 q) := by
  have hs : ∀ᶠ k in atTop, s k ≠ 0 := by
    filter_upwards [ht.eventually_ne hK] with k hk
    exact (div_ne_zero_iff.mp hk).1
  have hp := h.positive
  have hd := Diffusive.finite_positive hp.ne' hK
  have he : Tendsto (fun k => |s k| *R k/Real.sqrt (particles (n k))/
      Real.sqrt (particles (n k))) atTop (𝓝 0) := by
    apply (h.contrast_error ht).congr'
    filter_upwards with k
    rw [div_div,←sq,Real.sq_sqrt (size_pos _).le]
  have hv := h.det_limit hd.le (Eventually.of_forall fun _ => size_pos _)
    (Diffusive.determinant_limit h.size hs ht p) he
  have hb : Tendsto (fun k => cross (ρ k)/Real.sqrt (particles (n k))) atTop
      (𝓝 (p*Real.exp (-K^2/2)*K)) := by
    apply ((h.response ht hs).mul ht).congr'
    filter_upwards [hs] with k hk
    rw [div_mul_div_cancel₀ hk]
  have hy := add_regression (Eventually.of_forall fun _ => (size_pos _).le) hv hb
  have hc := cost_from_moments (mul_pos hp (Real.exp_pos _)).ne' (by positivity) h.centered
    (particles_top h.size) (h.contrast ht) hy hv
  exact ⟨_,by positivity,hc⟩

omit ht in
theorem signal_bounded {C : ℝ} (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C) :
    ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0 := by
  apply compactness hb
  intro φ hφ K hK
  exact (h.comp hφ).signal hK

end Sequence
end Squeezing.ProductCost
