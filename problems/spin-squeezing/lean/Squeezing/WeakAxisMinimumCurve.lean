module

public import Squeezing.WeakAxisMinimumTransfer

@[expose] public section

/-!
# The first minimum curve

The time may depend on the sample as well as on its size. The
convergence of the measured cost and the trial axis is simultaneous,
even when the effective twisting coupling tends to zero.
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


def time (m : ℕ) (a κ : ℝ) := 2*(κ*scale m)/a

theorem time_shear (m : ℕ) {a : ℝ} (ha : 0 < a) (κ : ℝ) :
    a*time m a κ/2 = κ*scale m := by
  rw [time]
  field_simp

theorem time_scale (m : ℕ) {a : ℝ} (ha : 0 < a) (κ : ℝ) :
    (a*time m a κ/2)/scale m = κ := by
  rw [time_shear m ha,mul_div_cancel_right₀ _ (scale_positive m).ne']

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem curve (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => scale (n k)^2 * cost (quench (H k) (t k))) atTop (𝓝 (shape κ)) ∧
    Tendsto (fun k => scale (n k)^2 * trialCost (quench (H k) (t k))) atTop (𝓝 (shape κ)) ∧
    Tendsto (fun k => magnetization (quench (H k) (t k))) atTop (𝓝 1) := by
  have hu : ∀ᶠ k in atTop, κ/2*scale (n k) ≤ a k*t k/2 := by
    filter_upwards [ht.eventually_const_lt (half_lt_self hx)] with k hk
    exact ((lt_div_iff₀ (scale_positive _)).mp hk).le
  have hv : ∀ᶠ k in atTop, 0 ≤ t k := by
    filter_upwards [hu,p.coupling] with k hk ha
    have hs := scale_positive (n k)
    have he : 0 < κ/2*scale (n k) := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith only [hk,he]) ha
  have h := p.sequence (half_pos hx) hv hu
  obtain ⟨h₁,h₂⟩ := h.cubic (sharp_slope n _ p.error) hx.ne' ht
  exact ⟨h₁,h₂,h.polarized (cubic_early p.size ht)⟩

theorem at_scale (hx : 0 < κ) :
    Tendsto (fun k => scale (n k)^2 *
      cost (quench (H k) (time (n k) (a k) κ))) atTop (𝓝 (shape κ)) ∧
    Tendsto (fun k => scale (n k)^2 *
      trialCost (quench (H k) (time (n k) (a k) κ))) atTop (𝓝 (shape κ)) ∧
    Tendsto (fun k => magnetization (quench (H k) (time (n k) (a k) κ))) atTop (𝓝 1) := by
  apply p.curve hx
  exact tendsto_const_nhds.congr' (p.coupling.mono fun k hk => (time_scale (n k) hk κ).symm)

theorem at_optimum :
    Tendsto (fun k => scale (n k)^2 *
      cost (quench (H k) (time (n k) (a k) (Optimal.angle 1)))) atTop
        (𝓝 (Optimal.minimum 1)) := by
  rw [←shape_optimum]
  exact (p.at_scale (Optimal.angle_pos zero_lt_one)).1

theorem uniform_curve (hb : 0 < b) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ κ ∈ Set.Icc b c,
      |scale (n k)^2 * cost (quench (H k) (time (n k) (a k) κ)) - shape κ| < ε ∧
      |scale (n k)^2 * trialCost (quench (H k) (time (n k) (a k) κ)) - shape κ| < ε ∧
      |magnetization (quench (H k) (time (n k) (a k) κ))-1| < ε := by
  apply GraphCost.uniform
  intro φ hφ y hy
  apply compactness (s:=y) (C:=c)
    (Eventually.of_forall fun k => by rw [abs_of_pos (hb.trans_le (hy k).1)]; exact (hy k).2)
  intro ψ hψ x hx
  have hp := p.comp (hφ.comp hψ)
  have hx' : 0 < x := hb.trans_le (ge_of_tendsto hx
    (Eventually.of_forall fun k => (hy (ψ k)).1))
  have ht := hp.curve (t:=fun k => time (n (φ (ψ k))) (a (φ (ψ k))) (y (ψ k))) hx'
    (hx.congr' (hp.coupling.mono fun k hk => (time_scale _ hk _).symm))
  have hu := shape_limit hx'.ne' hx
  have h₁ := (ht.1.sub hu).abs
  have h₂ := (ht.2.1.sub hu).abs
  have h₃ := (ht.2.2.sub_const 1).abs
  rw [sub_self,abs_zero] at h₁ h₂ h₃
  exact (h₁.eventually_lt_const hε).and
    ((h₂.eventually_lt_const hε).and (h₃.eventually_lt_const hε))

end Protocol

end Minimum
end Squeezing.WeakAxis
