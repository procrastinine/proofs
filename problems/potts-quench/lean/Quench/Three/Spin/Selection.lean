module

public import Quench.Three.Spin.Glue
public import Quench.Three.Spin.Exterior
public import Quench.Thermal.Crossing.Selection

/-!
# Selection of the three-state spin from the two lattice orientations
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Complex Thermal

namespace Rotatable

variable {v : Weights} (h : Rotatable v w u)
include h

theorem rotation (hu : 0 ≤ u) : RotatedTraces (across w) (spatial (spinLaw v)) := by
  refine ⟨fun j _ _ hz _ => (h.across_analytic j hz).differentiableAt,
    fun j θ t _ => h.across_positive j θ t,?_,4*π/15,by positivity,?_⟩
  · intro a ha
    obtain ⟨B,hB,hb⟩ := h.across_bound ha
    exact ⟨B,hB,fun j θ z hz _ => hb j θ z hz⟩
  intro r hr
  let D := ∑' p, damping v r p
  refine ⟨max 1 D,lt_max_of_lt_left one_pos,?_⟩
  intro j θ z hz hx
  have he : (if 0 < z.re then z else -z).re = r := by
    split_ifs with h₁
    · rwa [abs_of_pos h₁] at hx
    rwa [neg_re,← abs_of_nonpos (le_of_not_gt h₁)]
  rw [h.exchange_complex j hz (hx ▸ hr)]
  refine le_trans (h.exterior_estimate hu j θ (he.symm ▸ hr)) ?_
  rw [he]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Rotatable

namespace Control

variable (h : Control w u)
include h

theorem rotation (hu : 0 ≤ u) : RotatedTraces (across w) (spatial (spinLaw (w 0))) :=
  h.rotatable.rotation hu

theorem law (hu : 0 ≤ u) (hu' : u < 8/3) :
    ∃ A : ℝ, 0 ≤ A ∧ spinLaw (w 0) = ENNReal.ofReal A • exactTransfer (2/15) :=
  (h.rotation hu).magnetic h.offsets (h.transfer hu) hu'

theorem pair (hu : 0 ≤ u) (hu' : u < 8/3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∀ θ : ℝ,
      spatial (spinLaw (w 0)) θ r = ↑(A * (2*(Real.cosh r-Real.cos θ))^(-(2/15:ℝ))) := by
  have h₁ : u < 4*Tower.magnetic.β := by unfold Tower.magnetic; dsimp; linarith
  simpa only [show 2*Tower.magnetic.α = 2/15 by norm_num [Tower.magnetic]]
    using (h.rotation hu).pair h.offsets (h.transfer hu) h₁

end Control

end Quench.Potts.Three.Magnetic
end
