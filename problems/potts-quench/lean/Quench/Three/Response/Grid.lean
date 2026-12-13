module

public import Quench.Three.Response.Curve

/-!
# Uniform convergence on a momentum grid of the actual finite preparations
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

/-- Choose the allowed mode immediately below the desired scaled momentum. -/
def momentumGrid (β : ℝ) (L : ℕ) (κ : ℝ) :=
  2*π*⌊κ*(L/(velocity ell * β))⌋ / (L:ℝ)

theorem ring_nonzero (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop) :
    ∀ᶠ i in atTop, 0 < L i := by
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop 0)] with i hi hL
  exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (mul_pos speed_pos hi)).mp hL)

theorem momentumGrid_limit {K : ℕ → ℝ}
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hk : Tendsto K atTop (𝓝 κ)) :
    Tendsto (fun i => momentumGrid (β i) (L i) (K i) * (velocity ell * β i))
      atTop (𝓝 (2*π*κ)) := by
  let a (i : ℕ) := L i / (velocity ell * β i)
  have ht : Tendsto (fun i => 1/a i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have h : Tendsto (fun i => (⌊K i*a i⌋:ℝ) / a i) atTop (𝓝 κ) := by
    have hs := hk.sub ht
    rw [sub_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hk ?_ ?_
    · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
      have ha : 0 < a i := hi
      rw [le_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
      exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).le
    · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
      exact (div_le_iff₀ (show 0 < a i from hi)).mpr (Int.floor_le _)
  exact (h.const_mul (2*π)).congr fun i => by
    simp only [momentumGrid,a,div_div_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_assoc]

/-- This assertion involves only finite Gibbs preparations and the
explicit density of the two independent delays. It is uniform on every
compact subset of the two-dimensional space of momentum and age. -/
theorem grid_curve (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop) :
    LocallyUniform (fun i y => deriv (Kubo.release (β i)
      (momentumGrid (β i) (L i) y.1) (β i*y.2/(2*π)) f (L i)) 0 /
      deriv (Kubo.release (β i) 0 0 f (L i)) 0) (profile x₀) := by
  rw [locallyUniform_iff (profile_continuous (by norm_num) (by norm_num))]
  intro y a hy
  rw [nhds_prod_eq] at hy
  refine joint_quench hf hv hβ hl (momentumGrid_limit hl hy.fst) ?_ hy.snd
  filter_upwards [ring_nonzero hβ hl] with i hi
  exact ⟨_, div_mul_cancel₀ _ (by positivity)⟩

end Quench.Potts.Three.Magnetic
end
