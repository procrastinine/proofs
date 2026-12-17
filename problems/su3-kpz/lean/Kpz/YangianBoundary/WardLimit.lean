import Kpz.YangianBoundary.WardDecay
import Kpz.YangianEnergy.OpenMoment

/-!
# From the open interval to the thermodynamic moment

The finite-volume sum rule can be evaluated along exactly the same
factorial sequence as the periodic first spatial moment. The
derivative has a limit along all interval lengths, so this
subsequence fixes it uniquely.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

theorem sum_rule (x : Flows) :
    HasDerivAt (edge Q v x (V.act v)) (-(G.Cadj/2) * Q.moment v x) 0 := by
  obtain ⟨C,ρ,hp,hr,h₁⟩ := ward_error Q v x
  obtain ⟨D,σ,hs,ht,h₂⟩ := center_error Q v x
  have hz : Tendsto (fun n : ℕ => C*((n:ℝ)*ρ^n) + |-(G.Cadj/2)| * (D*((n:ℝ)^2*σ^n)))
      atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hp.le hr).const_mul C).add
        (((tendsto_pow_const_mul_const_pow_of_lt_one 2 hs.le ht).const_mul D).const_mul
          |-(G.Cadj/2)|)
  have ha : Tendsto (fun n : ℕ => n.factorial) atTop atTop :=
    tendsto_atTop_mono (fun n => n.self_le_factorial) tendsto_id
  have hb : Tendsto (fun n : ℕ => n.factorial*32) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n.factorial (by norm_num : 0 < 32)) ha
  have hd := (edge_derivative_limit Q v 0 x (V.act v)).comp hb
  have hm := (Q.open_moment_limit v x).const_mul (-(G.Cadj/2))
  apply (edge_hasDerivAt Q v 0 x (V.act v)).congr_deriv
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto (hd.sub hm).abs (hz.comp ha) ?_
  filter_upwards [ha.eventually (eventually_ge_atTop (width x+2))] with n hn
  let _ : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  let H := interaction Q (plain (n.factorial*32)) x
  let M := (gibbs H 1 (crossing (V.act v) 0 (n.factorial*16) (n.factorial*32))).re
  refine (abs_sub_le _ (-(G.Cadj/2)*M) _).trans (add_le_add (h₁ n.factorial hn) ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h₂ n.factorial) (abs_nonneg _)

end Kpz.Yangian.BoundaryRow
