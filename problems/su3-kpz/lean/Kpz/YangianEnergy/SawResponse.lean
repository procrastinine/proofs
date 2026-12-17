import Kpz.YangianEnergy.ResponseLinear
import Kpz.YangianEnergy.BoostDerivative
import Kpz.YangianEnergy.ProbeCost

/-!
# The boost recurrence on one ring

At a distant cut the exact current identity leaves just one thermal
correction, the canonical covariance of the seam flux with the local
test. The derivative in the uniform spin field is estimated by a
finite difference.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Cells
open scoped Matrix.Norms.L2Operator

namespace RationalSquare

variable {N d L m : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {p : Probe} {x y : Flows}

lemma ringResponse_deriv (hp : p.width ≤ L) (hx : width x ≤ L) (hy : width y ≤ L)
    (j : Fin L) :
    deriv (fun s : ℝ => Q.ringResponse v p (x+s • y) L) 0 =
      -(connected (Q.flow L x) 1 (Q.flow L y) (charge (V.act v) * Q.read v p j)).re := by
  have he : (fun s : ℝ => Q.ringResponse v p (x+s • y) L) =
      (fun s : ℝ => (gibbs (tilt (Q.flow L x) 1 (Q.flow L y) s) 1
        (charge (V.act v) * Q.read v p j)).re) := by
    funext s
    have ht : Q.flow L (x+s • y) = tilt (Q.flow L x) 1 (Q.flow L y) s := by
      rw [map_add, map_smul, tilt, one_smul]
    rw [ringResponse_eq, ht, Q.read_product v p hp
      ((Q.translation_flow hx).tilt (Q.translation_flow hy) 1 s) (translation_charge _) 1 j,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))
  rw [he, (tilt_real_deriv 1 (Q.flow_herm x) (Q.flow_herm y) (Q.flow_commute hx hy)
    (charge (V.act v) * Q.read v p j) 0).deriv]
  simp only [tilt, one_smul, zero_smul, add_zero]

theorem saw_pair (hL : 4 ≤ L) (hx : width x+1 ≤ L) (j : Fin L) (b : ℝ) (A : Obs d L) :
    let H := tilt (Q.flow L x) 1 (charge (V.act v)) b
    connected H 1 (Q.flow L (shift x)) A + gibbs H 1 (spinDeriv (saw hL Q.h8 j) A) =
      (L:ℂ) * canonical H A (Q.seamFlux x) := by
  intro H
  have hw := Q.flow_commute (show width x ≤ L by omega) ((width_shift x).trans hx)
  have hc : Commute H (Q.flow L (shift x)) :=
    (hw.smul_left (1:ℝ)).add_left ((Q.flow_direction (shift x) v).symm.smul_left b)
  have hb : spinDeriv H (saw hL Q.h8 j) =
      Q.flow L (shift x) - (L:ℂ) • Q.seamFlux x := by
    rw [spinDeriv_swap, spinDeriv, ← ad_apply, ← neg_smul]
    unfold H
    rw [tilt, one_smul, map_add, ← Complex.coe_smul, map_smul,
      ad_eq_zero (saw_spin hL (Q.invariant.act v) j).eq, smul_zero, add_zero, Q.saw_flow hL hx j]
  exact canonical_boost hc hb A

theorem saw_response (hL : 4 ≤ L) (hx : width x+1 ≤ L)
    (hp : p.width ≤ L) (hp' : (Probe.current p.successor).width ≤ L)
    (i j : Fin L) (hj : spinDeriv (saw hL Q.h8 j) (Q.read v p j) =
      -Q.read v (.current p.successor) i)
    {δ t : ℝ} (he : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      (L:ℝ) * ‖canonical (tilt (Q.flow L x) 1 (charge (V.act v)) b)
        (Q.read v p j) (Q.seamFlux x)‖ ≤ δ)
    (ht : 0 < t) (ht' : t ≤ 1) :
    t * |deriv (fun s : ℝ => Q.ringResponse v p (x+s • shift x) L) 0 +
        Q.ringResponse v (.current p.successor) x L| ≤
      2*δ + ‖charge (L := L) (V.act v)‖^2 *
        (16 * ‖Q.flow L (shift x)‖ * ‖Q.read v p j‖ + 6 * ‖Q.read v (.current p.successor) i‖) *
          t^2 := by
  have hl : width x ≤ L := by omega
  rw [Q.ringResponse_deriv v hp hl ((width_shift x).trans hx) j, Q.ringResponse_local v _ x hp' hl i]
  refine derivative_error (Q.flow_herm x) (charge_star (V.act_herm v)) (Q.flow_direction x v)
    (Q.read_zero v p x hp hl j) (gibbs_charge (Q.flow_spin x) v 1)
    (Q.flow_direction (shift x) v) ?_ ht ht'
  intro b hb hb'
  have ha := Q.saw_pair v hL hx j b (Q.read v p j)
  dsimp only at ha
  rw [hj, gibbs_neg, ← sub_eq_add_neg] at ha
  rw [ha, norm_mul, Complex.norm_natCast]
  exact he b hb hb'

end RationalSquare
end Kpz.Yangian
