import Kpz.ThermalCells.FlowComparison
import Kpz.ThermalCells.FluxMatrix
import Kpz.YangianEnergy.Susceptibility

/-!
# Spin susceptibility and response in the microscopic representation

A probe may measure the spin itself or the current of any other flow.
Its static correlation with the spin is the derivative computed from
periodic charges. Both limits use the same normalization per site.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.RationalSquare

open Cells Periodic
open scoped Kronecker

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {p : Probe} (hp : p.width ≤ m)

lemma spin_probe :
    (Q.probeTerm v .spin (show Probe.spin.width ≤ m from NeZero.pos m)).bond =
      (∑ i : Fin m, inside i (V.act v)) ⊗ₖ (1 : One (d^m)) := by
  change (spinTerm (V.act v) (V.act_herm v) m).bond = _
  rw [LocalTerm.bond,map_sum,sum_kron]
  exact Finset.sum_congr rfl fun i _ => twoMap_left i _

lemma spin_mean [NeZero n] (hn : 4 ≤ n) :
    gibbs (Periodic.hamiltonian hn (Q.localTerm (Nat.le_of_succ_le hc)).bond) β
      (Periodic.hamiltonian hn
        (Q.probeTerm v .spin (show Probe.spin.width ≤ m from NeZero.pos m)).bond) = 0 := by
  rw [← Q.flow_grouped _ hn,← Q.probe_grouped v .spin _ hn,gibbs_change]
  exact gibbs_charge (Q.flow_spin c) v β

lemma response_volume [NeZero n] (hn : 4 ≤ n) :
    Q.ringResponse v p (β • c) (m*n) =
      (Periodic.extensive hn (Q.localTerm (Nat.le_of_succ_le hc)).bond
        (Q.probeTerm v .spin (show Probe.spin.width ≤ m from NeZero.pos m)).bond
        (Q.probeTerm v p hp).bond β 0).re / m := by
  rw [Periodic.extensive,connected,Q.spin_mean hc v β hn,zero_mul,sub_zero,evo_zero_time,
    Q.ringResponse_eq,map_smul]
  have ht : ∀ A : ChainOp d (m*n), gibbs (β • Q.flow (m*n) c) 1 A =
      gibbs (Q.flow (m*n) c) β A := by
    intro A
    simp only [gibbs,partition,ThermalState.weight,one_smul,smul_neg]
  rw [ht,← gibbs_change (pack d m n),product_change,
    Q.flow_grouped (Nat.le_of_succ_le hc) hn,Q.probe_grouped v p hp hn,
    ← Q.probe_grouped v .spin _ hn,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    div_div,Nat.cast_mul,mul_comm (m:ℝ)]
  rfl

theorem response_static :
    Q.response v p (β • c) =
      ((Q.cellLimit hc β).equilibrium.phi
        ((Q.cellLimit hc β).probe ((Q.probeTerm v .spin
          (show Probe.spin.width ≤ m from NeZero.pos m)).bond))
        ((Q.cellLimit hc β).probe (Q.probeTerm v p hp).bond) 0 0).re / m := by
  let h := Q.localTerm (Nat.le_of_succ_le hc)
  let X := Q.probeTerm v .spin (show Probe.spin.width ≤ m from NeZero.pos m)
  let W := Q.probeTerm v p hp
  have hc₀ := Nat.le_of_succ_le hc
  have hw : width (β • c) ≤ m := by simpa using width_combine hc₀ hc₀ β 0
  obtain ⟨D⟩ := Comparison.exists_comparison h.bond_herm β
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have hv : Tendsto (fun n : ℕ => D.costAt X.bond W.bond n / (m:ℝ)) atTop (𝓝 0) := by
    have hi := ((tendsto_pow_const_mul_const_pow_of_lt_one 1
      D.rate_positive.le D.rate_lt).const_mul (D.factor X.bond W.bond)).div_const (m:ℝ)
    rw [mul_zero,zero_div] at hi
    refine hi.congr (fun n => ?_)
    rw [Comparison.costAt,pow_one,mul_assoc]
  refine tendsto_nhds_unique (Q.response_limit v hp hw) ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [eventually_ge_atTop 64] with n hn
  have : NeZero n := ⟨by omega⟩
  have he := D.zero_wave (Q.cellLimit hc β) (show 4 ≤ n by omega)
    X.bond W.bond X.bond_herm hn le_rfl (by simp)
  rw [Q.response_volume hc v β hp (by omega),← sub_div,Real.norm_eq_abs,
    abs_div,abs_of_pos hm,← Complex.sub_re]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans he) hm.le

theorem susceptibility_cell :
    Q.susceptibility v (β • c) =
      ((Q.cellLimit hc β).equilibrium.phi
        ((Q.cellLimit hc β).probe ((∑ i : Fin m, inside i (V.act v)) ⊗ₖ 1))
        ((Q.cellLimit hc β).probe ((∑ i : Fin m, inside i (V.act v)) ⊗ₖ 1)) 0 0).re / m := by
  rw [susceptibility,Q.response_static hc v β
    (show Probe.spin.width ≤ m from NeZero.pos m),Q.spin_probe]

end Kpz.Yangian.RationalSquare
