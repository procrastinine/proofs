import Kpz.YangianEnergy.RingCoercive

/-!
# Positivity and normalization of the physical susceptibility

Summing the spin within each cell makes its response accessible to
the periodic coercivity bound. At the origin of the hierarchy the
cell size drops out and the response equals the single-site variance.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Cells Periodic Filter Topology

namespace RationalSquare

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

theorem susceptibility_pos (hv : V.act v ≠ 0) (x : Flows) : 0 < Q.susceptibility v x := by
  let m := width x + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  have hx : width x ≤ m := Nat.le_succ _
  have hp : Probe.spin.width ≤ m := NeZero.pos m
  let Y := cellSpin (V.act v) m
  have hy : Yᴴ = Y := cellSpin_star (V.act_herm v)
  have hq : trace Y = 0 := cellSpin_trace (V.ntr_act v)
  have hne : Y ≠ 0 := cellSpin_ne_zero (V.ntr_act v) hv
  obtain ⟨c,hc,he⟩ := ring_coercive (Q.localTerm hx).bond_herm 1 hq hne
  refine lt_of_lt_of_le (show 0 < c / m by positivity) (ge_of_tendsto (Q.response_limit v hp hx) ?_)
  filter_upwards [eventually_ge_atTop 4] with n hn
  let _ : NeZero n := ⟨by omega⟩
  have h : c * n ≤ (gibbs (hamiltonian hn (Q.localTerm hx).bond) 1 (charge Y * charge Y)).re := by
    simpa only [charge_star hy] using he hn
  rw [Q.ringResponse_eq]
  change c / m ≤ (gibbs (Q.flow (m*n) x) 1
    (charge (V.act v) * charge (V.act v))).re / (m*n:ℕ)
  rw [← gibbs_change (pack d m n), Q.flow_grouped hx hn, product_change, charge_grouped,
    Nat.cast_mul, le_div_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact h

theorem susceptibility_zero : Q.susceptibility v 0 = ms (V.act v) := by
  refine tendsto_nhds_unique (Q.response_factorial v .spin 0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  let _ : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  dsimp only
  rw [Q.ringResponse_eq]
  change ms (V.act v) = (gibbs (Q.flow n.factorial 0) 1
    (charge (V.act v) * charge (V.act v))).re / n.factorial
  have gz (A : ChainOp d n.factorial) : gibbs 0 1 A = ntr A := by
    simp [gibbs, partition, weight, ntr, div_eq_inv_mul]
  have he := charge_square (L := n.factorial) (V.ntr_act v)
  rw [charge_star (V.act_herm v)] at he
  rw [map_zero, gz, he, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, mul_div_cancel_left₀ _ (by positivity)]
  rfl

end RationalSquare
end Kpz.Yangian
