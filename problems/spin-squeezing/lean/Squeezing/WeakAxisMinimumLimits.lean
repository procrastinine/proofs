module

public import Squeezing.WeakAxisMinimumWindow

@[expose] public section

/-!
# Macroscopic covariance and the vanishing contrast

The direct comparison of square roots preserves the normalized
determinant. Together with the regression coefficient this determines
both entries of the transverse covariance matrix.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


variable {ρ : ∀ k, Op (n k+2)} {d m y : ℝ}

theorem transfer_limits
    (h : ∀ᶠ k in atTop, Readout (ρ k) (z k) (δ k))
    (he : Tendsto (fun k => tolerance (n k) (z k) (δ k)/Real.sqrt (particles (n k)))
      atTop (𝓝 0)) (hd : 0 ≤ d)
    (hm : Tendsto (fun k => polarization (n k) 1 (z k/particles (n k))) atTop (𝓝 m))
    (hb : Tendsto (fun k => Mixed.shear (n k) 1 (z k/particles (n k))/Real.sqrt (particles (n k)))
      atTop (𝓝 y))
    (hv : Tendsto (fun k => Mixed.determinant (n k) 1 (z k/particles (n k))/particles (n k))
      atTop (𝓝 d)) :
    Tendsto (fun k => magnetization (ρ k)) atTop (𝓝 m) ∧
    Tendsto (fun k => cross (ρ k)/Real.sqrt (particles (n k))) atTop (𝓝 y) ∧
    Tendsto (fun k => spinDet (ρ k)/particles (n k)) atTop (𝓝 d) ∧
    Tendsto (fun k => secondY (ρ k)/particles (n k)) atTop (𝓝 (d+y^2)) := by
  have hc := close_limit (x:=fun k => magnetization (ρ k)) hm he
    (h.mono fun _ hk => hk.contrast)
  have hx : Tendsto (fun k => cross (ρ k)/Real.sqrt (particles (n k))) atTop (𝓝 y) := by
    apply close_limit hb he
    filter_upwards [h] with k hk
    rw [←sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hk.compare.shear (Real.sqrt_nonneg _)
  have hr : Tendsto (fun k => Real.sqrt (spinDet (ρ k)/particles (n k)))
      atTop (𝓝 (Real.sqrt d)) := by
    apply close_limit hv.sqrt he
    filter_upwards [h] with k hk
    have hp := size_pos (n k)
    rw [Real.sqrt_div' _ hp.le,Real.sqrt_div' _ hp.le,←sub_div,abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh := hk.compare.residual
    rw [add_zero] at hh
    exact div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)
  have hs : Tendsto (fun k => spinDet (ρ k)/particles (n k)) atTop (𝓝 d) := by
    have hh := hr.pow 2
    rw [Real.sq_sqrt hd] at hh
    apply hh.congr'
    filter_upwards [h] with k hk
    exact Real.sq_sqrt (div_nonneg hk.compare.centered.det_nonnegative (size_pos _).le)
  exact ⟨hc,hx,hs,add_regression (Eventually.of_forall fun k => (size_pos _).le) hs hx⟩

theorem bounded_window (hn : Tendsto n atTop atTop) {M : ℝ}
    (hz : ∀ᶠ k in atTop, z k/Real.sqrt (particles (n k)) ≤ M) :
    ∀ᶠ k in atTop, z k ≤ horizon (n k) := by
  filter_upwards [hz,(scale_top hn).eventually (eventually_ge_atTop M)] with k hk hl
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (size_pos _))).mp (hk.trans hl)

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem positive_time (hz : ∀ᶠ k in atTop, 0 ≤ a k*t k/2) :
    ∀ᶠ k in atTop, 0 ≤ t k := by
  filter_upwards [p.coupling,hz] with k ha hk
  exact nonneg_of_mul_nonneg_right (by linarith only [hk]) ha

theorem sample (ht : ∀ᶠ k in atTop, 0 ≤ t k) :
    ∀ᶠ k in atTop, Readout (quench (H k) (t k)) (a k*t k/2) (δ k) :=
  (p.readout.and ht).mono fun _ hk => hk.1 _ hk.2

theorem dephase (hz : Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop atTop)
    (h₁ : ∀ᶠ k in atTop, a k*t k/2 ≤ horizon (n k)) :
    Tendsto (fun k => magnetization (quench (H k) (t k))) atTop (𝓝 0) ∧
    Tendsto (fun k => cross (quench (H k) (t k))/Real.sqrt (particles (n k))) atTop (𝓝 0) ∧
    Tendsto (fun k => spinDet (quench (H k) (t k))/particles (n k)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun k => secondY (quench (H k) (t k))/particles (n k)) atTop (𝓝 (1/2)) := by
  have h₀ : ∀ᶠ k in atTop, 0 ≤ a k*t k/2 := by
    filter_upwards [hz.eventually (eventually_ge_atTop (0:ℝ))] with k hk
    simpa only [zero_mul] using (le_div_iff₀ (Real.sqrt_pos.mpr (size_pos _))).mp hk
  obtain ⟨hm,hb,hv⟩ := ideal_late p.size hz (phase_small p.size h₀ h₁)
  simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
    transfer_limits (p.sample (p.positive_time h₀)) (error_small p.size p.error p.nn h₀ h₁)
      (by norm_num : (0:ℝ) ≤ 1/2) hm hb hv
end Protocol

end Minimum
end Squeezing.WeakAxis
