module

public import Quench.Three.Spin.Dilation
public import Quench.Three.Response.Limit

/-!
# Regular variation of the susceptibility and the quench at different temperatures
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Quench.Potts.Three.Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {κ T : ℝ} {L : ℕ → ℕ} {β p U : ℕ → ℝ}

variable {b : ℕ → ℝ} {ρ : ℝ}

theorem colder (hβ : Tendsto β atTop atTop) (hρ : 0 < ρ)
    (hr : Tendsto (fun i => b i / β i) atTop (𝓝 ρ)) :
    Tendsto b atTop atTop := by
  refine (hr.pos_mul_atTop hρ hβ).congr' ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem length_ratio (hβ : Tendsto β atTop atTop) (hρ : 0 < ρ)
    (hr : Tendsto (fun i => b i / β i) atTop (𝓝 ρ)) :
    Tendsto (fun i => (thermalRing (b i):ℝ) / thermalRing (β i)) atTop (𝓝 ρ) := by
  have hb := colder hβ hρ hr
  have h := ((thermal_ratio hb).div (thermal_ratio hβ) one_ne_zero).mul hr
  rw [div_one,one_mul] at h
  refine h.congr' ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_gt_atTop 0)] with i h₁ h₂
  have := speed_pos
  have := NeZero.pos (thermalRing (β i))
  simp only [Pi.div_apply]
  field_simp

theorem scale_regular (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop) (hρ : 0 < ρ)
    (hr : Tendsto (fun i => b i / β i) atTop (𝓝 ρ)) :
    Tendsto (fun i => susceptibilityScale (b i) f / susceptibilityScale (β i) f)
      atTop (𝓝 (ρ ^ (26/15:ℝ))) := by
  have hl := length_ratio hβ hρ hr
  have hd := doublet_regular hf hv (ring_length hβ) hl hρ
    (fun i => reference_orthonormal (β i)) (fun i => reference_orthonormal (b i))
  have h := hr.mul (hl.mul hd)
  rw [show ρ * (ρ * ρ ^ (-(4/15):ℝ)) = ρ ^ (26/15:ℝ) by
    rw [show (26/15:ℝ) = 1+(1+(-(4/15))) by norm_num,rpow_add hρ,rpow_add hρ,rpow_one]] at h
  refine h.congr fun i => ?_
  simp only [susceptibilityScale,units,div_mul_div_comm,← mul_assoc]
  exact (mul_div_mul_right _ _ calibration_pos.ne').symm

/-- Temperature and size may change independently in the two experiments.
The numerator can be a moving, nonzero momentum measurement. -/
theorem different_scales (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop) (hρ : 0 < ρ)
    (hr : Tendsto (fun i => b i / β i) atTop (𝓝 ρ))
    {s t : ℕ → ℝ} {x : ℝ}
    (hs : Tendsto (fun i => s i / susceptibilityScale (b i) f) atTop (𝓝 x))
    (ht : Tendsto (fun i => t i / susceptibilityScale (β i) f) atTop (𝓝 1)) :
    Tendsto (fun i => s i / t i) atTop (𝓝 (ρ ^ (26/15:ℝ) * x)) := by
  refine normalized_limit (scale_pos hf hv hβ) ?_ ht
  rw [mul_comm]
  refine (hs.mul (scale_regular hf hv hβ hρ hr)).congr' ?_
  filter_upwards [scale_pos hf hv (colder hβ hρ hr)] with i hi
  exact div_mul_div_cancel₀ hi.ne'

theorem susceptibility_regular (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop) (hρ : 0 < ρ)
    (hr : Tendsto (fun i => b i / β i) atTop (𝓝 ρ)) :
    Tendsto (fun i => susceptibility (b i) f / susceptibility (β i) f)
      atTop (𝓝 (ρ ^ (26/15:ℝ))) := by
  simpa only [mul_one] using different_scales hf hv hβ hρ hr
    (susceptibility_limit hf hv (colder hβ hρ hr)) (susceptibility_limit hf hv hβ)

end Quench.Potts.Three.Magnetic
end
