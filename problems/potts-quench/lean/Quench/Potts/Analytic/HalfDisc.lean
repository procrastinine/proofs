module

public import Quench.Potts.Analytic.HalfPlanePick

/-!
# A bound for a logarithm with one-sided control of its real part
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pick

open Metric Set
open scoped ComplexConjugate

variable {c z : ℂ}

theorem half_disc {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball c (1/2)))
    (hb : ∀ w ∈ ball c (1/2), f w ∈ right) (hc : ‖f c‖ ≤ 3)
    (hz : z ∈ ball c (1/2)) :
    (1-2*dist z c)*‖f z‖ ≤ 6 := by
  have ha := hb c (mem_ball_self (by norm_num))
  have h := hb z hz
  let F := fun w => disk (f c) (f w)
  have he : F c = 0 := by simp [F,disk]
  have hf : DifferentiableOn ℂ F (ball c (1/2)) :=
    (hd.sub_const _).div (hd.add_const _) (fun w hw => add_ne_zero ha (hb w hw))
  have hm : MapsTo F (ball c (1/2)) (closedBall (F c) 1) := by
    rw [he]
    exact fun w hw => mem_closedBall_zero_iff.mpr (disk_lt ha (hb w hw)).le
  have hu := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hm hz
  rw [he,dist_zero_right] at hu
  change ‖disk (f c) (f z)‖ ≤ _ at hu
  rw [disk,norm_div,div_le_iff₀ (norm_pos_iff.mpr (add_ne_zero ha h))] at hu
  have hv := norm_add_le (f z) (conj (f c))
  rw [Complex.norm_conj] at hv
  have hh := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/(1/2) * dist z c)
  have hi := mul_le_of_le_one_left (norm_nonneg (f c))
    (show 2 * dist z c ≤ 1 by linarith [mem_ball.mp hz])
  linarith [norm_sub_norm_le (f z) (f c)]

end Quench.Potts.Pick
end
