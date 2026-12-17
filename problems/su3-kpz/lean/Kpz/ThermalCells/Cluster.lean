import Kpz.ThermalCells.Comparison

/-!
# Exponential decay outside the dynamical cone

Truncate the second observable first. Exponential static clustering
then applies in each of the two possible spatial orders. The estimates
are uniform in the length of the open chain, so they pass to the
infinite-volume time correlation.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalTransport
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d n m o r : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β t : ℝ}

namespace Comparison

variable (D : Comparison hh β)

lemma distant_probe (X W : Two d) (a b : Fin n) (r : ℕ)
    (hd : 3*r+5 ≤ ((b.val:ℤ)-a.val).natAbs) (t : ℝ) :
    ‖connected (bondEnergy (openBond hh) (univ : Finset (Fin n))) β (place a X)
      (probeAt (openBond hh) W b r t)‖ ≤ D.B.coeff * ‖toCfg X‖ * ‖toCfg W‖ * D.ρ^r := by
  let η := openBond hh
  let S := (univ : Finset (Fin n))
  let Y := probeAt η W b r t
  have hp := supported_place X a
  have hy := probeAt_support η W b r t
  have he : ‖connected (bondEnergy η S) β (place a X) Y‖ * D.B.q^r ≤
      D.B.coeff * ‖place a X‖ * ‖Y‖ := by
    by_cases ha : a.val ≤ b.val
    · exact finite_decay η S D.B D.half hp.before hy.after
        (by simp only [Fin.val_castSucc]; omega)
        (Or.inr (by simp only [Fin.val_castSucc]; omega))
    have hs : Commute Y (place a X) :=
      commute_separate hy.before (hp.after.weaken (by simp only [Fin.val_castSucc]; omega))
    have hz : connected (bondEnergy η S) β (place a X) Y =
        connected (bondEnergy η S) β Y (place a X) := by
      rw [connected,connected,hs.eq,mul_comm (gibbs _ _ Y)]
    rw [hz, mul_right_comm D.B.coeff]
    exact finite_decay η S D.B D.half hy.before hp.after
      (by simp only [Fin.val_castSucc]; omega)
      (Or.inr (by simp only [Fin.val_castSucc]; omega))
  have hc := D.B.coeff_pos
  have hq := D.B.qpos
  have hr := D.buffer
  have ht : ‖connected (bondEnergy η S) β (place a X) Y‖ ≤
      D.B.coeff * ‖place a X‖ * ‖Y‖ * (D.B.q⁻¹)^r := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hq _)]
    exact he
  refine ht.trans ?_
  have hx := norm_place X a
  have hy' : ‖Y‖ ≤ ‖toCfg W‖ := probeAt_norm ..
  have := D.rate_pos
  gcongr

lemma distant_open (X W : Two d) (a b : Fin n)
    (hd : 3*r+5 ≤ ((b.val:ℤ)-a.val).natAbs) (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ r) :
    ‖connected (bondEnergy (openBond hh) (univ : Finset (Fin n))) β (place a X)
      (evo (bondEnergy (openBond hh) (univ : Finset (Fin n))) t (place b W))‖ ≤
      (2+D.B.coeff)*‖toCfg X‖*‖toCfg W‖ * D.ρ^r := by
  let η := openBond hh
  let H := bondEnergy η (univ : Finset (Fin n))
  let Y := probeAt η W b r t
  have hr := D.lower
  have hc := D.rate_pos
  have he : ‖evo H t (place b W) - Y‖ ≤ ‖toCfg W‖ * D.ρ^r := by
    refine ((supported_place W b).truncate D.pos D.chain_cost (by omega : 1+r ≤ n) ht).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (norm_place ..) ((cone_decay hv).trans
      (pow_le_pow_left₀ (by norm_num) hr r)) (by positivity) (norm_nonneg _)
  have hz : ‖connected H β (place a X) (evo H t (place b W)) -
      connected H β (place a X) Y‖ ≤ 2*‖toCfg X‖*(‖toCfg W‖*D.ρ^r) := by
    rw [← connected_sub_second]
    exact (norm_connected _ _ (bondEnergy_herm _ _) _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_place X a) (by norm_num)) he (norm_nonneg _) (by positivity))
  exact (norm_le_norm_sub_add _ (connected H β (place a X) Y)).trans
    ((add_le_add hz (D.distant_probe X W a b r hd t)).trans_eq (by ring))

theorem distant (G : GibbsLimit (openBond hh) β) (X W : Two d) (hx : Xᴴ = X) (x : ℤ)
    (hd : 3*r+5 ≤ x.natAbs) (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ r) :
    ‖G.bondPair X W t x‖ ≤ (2+D.B.coeff)*‖toCfg X‖*‖toCfg W‖ * D.ρ^r := by
  refine le_of_tendsto (G.tendsto_bondPair X W t x).norm ?_
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  let b : Fin (edges n) := ⟨((n:ℤ)+1+x).toNat,by unfold edges; omega⟩
  have hb : (b.val:ℤ) = (n:ℤ)+1+x := by simp only [b]; omega
  rw [openPair_eq _ _ _ _ _ hx x b hb]
  exact D.distant_open X W _ _ (by simp only [middle]; omega) ht hv

end Comparison
end Kpz.Yangian.Periodic
