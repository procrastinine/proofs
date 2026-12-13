module

public import Quench.Three.Vacuum.Measure
public import Quench.Three.Spin.Strip

/-!
# Uniform suppression of the excited exterior, including complex displacements
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Complex Thermal

def mode (v : Weights) (j : ℕ) (θ : ℝ) (z : ℂ) (p : Label × Label) :=
  (v p:ℂ) * kernel (↑(2*π*period j)-z) z θ p

def base (v : Weights) (j : ℕ) (θ : ℝ) (z : ℂ) :=
  {p : Label × Label | p.1 = origin}.indicator (mode v j θ z)

namespace Rotatable

variable {v : Weights} (h : Rotatable v w u)
include h

theorem summable_mode (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) :
    Summable (mode v j θ z) := by
  refine h.direct.kernel_sum ?_ ?_
  · rw [ofReal_im,abs_zero,sub_re,ofReal_re,sub_pos]
    nlinarith [hz.2,period_one j,Real.pi_gt_three]
  simpa using hz.1

theorem base_sum (hu : 0 ≤ u) (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) :
    ∑' p, base v j θ z p = spatial (spinLaw v) θ z := by
  have hb : Summable (base v j θ z) := (h.summable_mode j θ hz).indicator _
  rw [hb.tsum_prod,tsum_eq_single origin,h.spatial_sum hu θ hz.1 (↑(2*π*period j)-z)]
  · exact tsum_congr fun i => by simp [base,mode]
  intro i hi
  simp [base,hi]

theorem exterior_term (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) (p : Label × Label) :
    ‖mode v j θ z p - base v j θ z p‖ ≤
      damping v z.re p * Real.exp (-(4*π/15)*j) := by
  by_cases hp : p.1 = origin
  · have hv := h.nonneg p
    simp only [base,Set.indicator_of_mem (show p ∈ {p : Label × Label | p.1 = origin} from hp),
      sub_self,norm_zero,damping]
    positivity
  rw [base,Set.indicator_of_notMem (show p ∉ {p : Label × Label | p.1 = origin} from hp),sub_zero,
    mode,norm_term (h.nonneg),damping,mul_assoc (v p),← Real.exp_add,sub_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg _)
  rw [Real.exp_le_exp,period]
  have he : 0 ≤ (2*π-2*z.re)*energy p.1 :=
    mul_nonneg (by linarith [Real.pi_gt_three,hz.2]) (energy_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (energy_gap hp)
    (show (0:ℝ) ≤ 2*π*j by positivity)
  linarith

theorem exterior_estimate (hu : 0 ≤ u) (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) :
    ‖along v j θ z - spatial (spinLaw v) θ z‖ ≤
      (∑' p, damping v z.re p) * Real.exp (-(4*π/15)*j) := by
  have hf := h.summable_mode j θ hz
  have hb : Summable (base v j θ z) := hf.indicator _
  have hs := (hf.sub hb).norm
  change ‖(∑' p, mode v j θ z p) - _‖ ≤ _
  rw [← h.base_sum hu j θ hz,← hf.tsum_sub hb,← (h.damped _ hz.1).tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (h.exterior_term j θ hz) ((h.damped _ hz.1).mul_right _))

end Rotatable

namespace Control

variable (h : Control w u)
include h

theorem summable_mode (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) :
    Summable (mode (w 0) j θ z) :=
  h.rotatable.summable_mode j θ hz

theorem base_sum (hu : 0 ≤ u) (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) :
    ∑' p, base (w 0) j θ z p = spatial (spinLaw (w 0)) θ z :=
  h.rotatable.base_sum hu j θ hz

theorem exterior_term (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) (p : Label × Label) :
    ‖mode (w 0) j θ z p - base (w 0) j θ z p‖ ≤
      damping (w 0) z.re p * Real.exp (-(4*π/15)*j) :=
  h.rotatable.exterior_term j θ hz p

theorem exterior_estimate (hu : 0 ≤ u) (j : ℕ) (θ : ℝ) (hz : z.re ∈ Set.Ioc 0 1) :
    ‖along (w 0) j θ z - spatial (spinLaw (w 0)) θ z‖ ≤
      (∑' p, damping (w 0) z.re p) * Real.exp (-(4*π/15)*j) :=
  h.rotatable.exterior_estimate hu j θ hz

end Control

end Quench.Potts.Three.Magnetic
end
