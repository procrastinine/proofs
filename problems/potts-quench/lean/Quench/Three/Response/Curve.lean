module

public import Quench.Three.Response.Limit
public import Quench.Thermal.Ages

/-!
# Locally uniform relaxation and its initial and final powers
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {κ T : ℝ} {L : ℕ → ℕ} {β p U : ℕ → ℝ}

open Thermal

/-- A joint scaling limit that is uniform on any compact set of
wave numbers and ages. The line response is the thermodynamic limit
of the derivative of the preparation in Kubo.thermodynamic. -/
theorem line_compact (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop) :
    LocallyUniform (fun i y => Kubo.lineResponse (β i)
      (2*π*y.1/(velocity ell * β i)) y.2 f / susceptibility (β i) f) (profile x₀) := by
  rw [locallyUniform_iff (profile_continuous (by norm_num) (by norm_num))]
  intro y a hy
  rw [nhds_prod_eq] at hy
  refine line_quench hf hv hβ ?_ hy.snd
  refine (hy.fst.const_mul (2*π)).congr' ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
  exact (div_mul_cancel₀ _ (mul_pos speed_pos hi).ne').symm

/-- On rings, the momentum can vary along any sequence of allowed
modes with the given limiting wave number. -/
theorem joint_compact (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hp : Tendsto (fun i => p i * (velocity ell * β i)) atTop (𝓝 (2*π*κ)))
    (hP : ∀ᶠ i in atTop, ∃ j : ℤ, p i * L i = 2*π*j) :
    LocallyUniform (fun i t => deriv (Kubo.release (β i) (p i) (β i*t/(2*π)) f (L i)) 0 /
      deriv (Kubo.release (β i) 0 0 f (L i)) 0) (fun t => profile x₀ (κ,t)) := by
  refine (locallyUniform_iff (profile_trace (by norm_num : 0 < x₀)
    (by norm_num) κ).continuous).mpr ?_
  exact fun _ _ ht => joint_quench hf hv hβ hl hp hP ht

/-- A fixed momentum in the scaling variables has the same initial
coefficient as the spatially uniform quench. -/
theorem initial_loss (κ : ℝ) :
    0 < onset x₀ 0 ∧
    Tendsto (fun t => (profile x₀ (κ,0) - profile x₀ (κ,t))/t^(26/15:ℝ))
      (𝓝[>] 0) (𝓝 (onset x₀ 0)) := by
  refine ⟨onset_positive (by norm_num) (by norm_num), ?_⟩
  rw [show (26/15:ℝ) = 2-2*x₀ by norm_num, onset_zero (by norm_num)]
  exact profile_early (by norm_num) (by norm_num) κ

theorem uniform_tail :
    0 < 4 / (x₀ * mass x₀^2) ∧
    Tendsto (fun t => profile x₀ (0,t) / (t * exp (-x₀*t))) atTop
      (𝓝 (4 / (x₀ * mass x₀^2))) := by
  have := Thermal.mass_pos (by norm_num : 0 < x₀) (by norm_num)
  exact ⟨by positivity, profile_late (by norm_num) (by norm_num)⟩

end Quench.Potts.Three.Magnetic
end
