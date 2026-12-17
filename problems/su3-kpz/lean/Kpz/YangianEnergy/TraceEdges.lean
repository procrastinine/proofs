import Kpz.YangianEnergy.TraceCharge
import Kpz.YangianEnergy.MomentRegular

/-!
# The exchange row of the physical trace Hessian

The susceptibility derivatives at zero are the exact ring sum rules
for all orders. The exchange identity then determines the whole first
row of the moment Hessian, with arbitrary positive normalization.
-/


noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Cells Periodic Filter Topology SpinTrace
open scoped Matrix.Norms.L2Operator

namespace RationalSquare

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

lemma trace_ring_derivative [NeZero L] {n : ℕ} (hn : n+2 ≤ L) :
    deriv (fun s : ℝ => Q.ringResponse v .spin (0+s • axis n) L) 0 =
      -2 * Q.rowMoment v n := by
  let Y := charge (L := L) (V.act v) * charge (V.act v)
  let X := Q.flow L (axis n)
  have hX : Xᴴ = X := Q.flow_herm _
  have h : (fun s : ℝ => Q.ringResponse v .spin (0+s • axis n) L) =
      (fun s : ℝ => (gibbs (tilt 0 1 X s) 1 Y).re / L) := by
    funext s
    rw [ringResponse_eq, map_add, map_zero, map_smul, tilt, one_smul]
    rfl
  have hc : Commute 0 X := Commute.zero_left _
  rw [h, ((tilt_real_deriv 1 (conjTranspose_zero) hX hc Y 0).div_const _).deriv,
    tilt, one_smul, zero_smul, add_zero]
  have hg (A : ChainOp d L) : gibbs 0 1 A = ntr A := by
    simp [gibbs,partition,weight,ntr,div_eq_inv_mul]
  have e : connected 0 1 X Y = (L:ℂ) * (2 * Q.rowMoment v n) := by
    rw [connected,hg,hg,hg,ntr_mul_comm X Y,mul_comm (ntr X),← Q.charge_trace v hn,
      square_apply]
    unfold X Y
    rw [Q.flow_axis]
  rw [e, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re, neg_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L)), neg_mul]

theorem trace_susceptibility (n : ℕ) :
    direction (Q.susceptibility v) 0 (axis n) = -2 * Q.rowMoment v n := by
  let m := width 0 + width (axis n) + n + 2
  have hm : n+2 ≤ m := by unfold m; omega
  let _ : NeZero m := ⟨by omega⟩
  have hp : Probe.spin.width ≤ m := NeZero.pos m
  have hx : width 0 ≤ m := by unfold m; omega
  have hy : width (axis n) ≤ m := by unfold m; omega
  refine tendsto_nhds_unique (Q.response_derivative_limit v hp hx hy)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  let _ : NeZero k := ⟨by omega⟩
  exact (Q.trace_ring_derivative v (hm.trans (Nat.le_mul_of_pos_right m hk))).symm

variable {C : ℝ} (hex : ∀ x, direction (Q.moment v) x (axis 0) =
    -2/C * Q.susceptibility v x)

include hex in
theorem trace_hessian (n : ℕ) :
    (Q.momentTrace v).H (axis n) (axis 0) = 4/C * Q.rowMoment v n := by
  have h := ((Q.momentTrace v).variation (axis n) (axis 0)).deriv.symm
  have hs := Q.trace_susceptibility v n
  simp only [direction,zero_add] at hs
  rw [h]
  simp_rw [hex]
  rw [deriv_const_mul_field, hs]
  ring

def momentEdges (hv : V.act v ≠ 0) (hC : 0 < C)
    (he : ∀ x, direction (Q.moment v) x (axis 0) = -2/C * Q.susceptibility v x) :
    (Q.momentTrace v).Edges where
  ι := Fin Q.size × Fin Q.size
  weight e := 4/C * Q.pairWeight v e
  inverseGap := Q.pairFrequency
  nonneg e := mul_nonneg (by positivity) (Q.pairWeight_nonneg v e)
  nonzero := by
    obtain ⟨e,h⟩ := Q.pairWeight_pos v hv
    exact ⟨e,mul_pos (by positivity) h⟩
  positive := Q.pairFrequency_pos
  row n := by
    rw [Q.trace_hessian v he, rowMoment, mul_left_comm, Finset.mul_sum]
    simp only [mul_assoc]

end RationalSquare
end Kpz.Yangian
