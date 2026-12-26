import Kpz.YangianBoundary.UniformSlope
import Kpz.YangianEnergy.Drift
import Kpz.YangianEnergy.AffineFlows

/-!
# Uniformity over finite combinations of flows

The interaction, successor, spin and current on a pair of cells
are the four matrices needed by the field estimates. The parameters
can range over any set on which these matrices are bounded.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {ι : Type*} {K : ℝ} {b : ι → ℝ} {f : ι → Flows}
    (hw : ∀ i, width (f i) + 1 ≤ m)

structure CellBounds (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β K : ℝ) : Prop where
  temp : |β| ≤ K
  energy : ‖(Q.localTerm (Nat.le_of_succ_le hc)).bond‖ ≤ K
  next : ‖(Q.localTerm ((width_shift c).trans hc)).bond‖ ≤ K
  spin : ‖(spinTerm (V.act v) (V.act_herm v) m).bond‖ ≤ K
  flux : ‖(Q.currentTerm hc v).bond‖ ≤ K

omit [NeZero m] in
lemma scale_width (hc : width c + 1 ≤ m) (β : ℝ) : width (β • c) ≤ m := by
  have hx := Nat.le_of_succ_le hc
  simpa only [zero_smul,zero_add] using width_combine hx hx 0 β

theorem slope_geometric (p : ι → Fin N → ℝ) (hK : 1 ≤ K)
    (hb : ∀ i, Q.CellBounds (hw i) (p i) (b i) K) :
    Geometric Set.univ (fun n i => deriv ((Q.countedRing (hw i) (b i) (p i) n).drift (b i)
      (m*n : ℕ)) 0) := by
  let Y i := spinTerm (V.act (p i)) (V.act_herm (p i)) m
  let x i := b i • f i
  let y i := shift (f i)
  have hx (i) : width (x i) ≤ m := scale_width (hw i) (b i)
  have hy (i) : width (y i) ≤ m := (width_shift _).trans (hw i)
  have hY (i : ι) {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
      reindex (pack d m n) (pack d m n) (charge (V.act (p i))) = hamiltonian hn (Y i).bond :=
    (Y i).grouped hn
  have hk : K ≤ K*K := le_mul_of_one_le_right (zero_le_one.trans hK) hK
  refine field_slope_uniform (m:=m) (show 0 ≤ K*K by exact mul_self_nonneg _)
    (fun i => (Q.localTerm (hx i)).bond_herm)
    (fun i => (Q.localTerm (hy i)).bond_herm)
    (fun i => (Y i).bond_herm) ?_ (fun i => (hb i).next.trans hk)
    (fun i => (hb i).spin.trans hk) (fun i => (hb i).flux.trans hk) ?_ ?_ ?_ ?_
  · intro i
    have ht := (hb i).energy
    rw [Q.grouped_bond] at ht
    rw [Q.grouped_bond,show x i = b i • f i from rfl,map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hb i).temp ht (norm_nonneg _) (zero_le_one.trans hK)
  · intro i n _ hn
    have e : (Q.countedRing (hw i) (b i) (p i) n).drift (b i) (m*n:ℕ) =
        Q.responseCurve (p i) m (.current (f i)) (x i) (y i) n :=
      funext (Q.counted_response_eq (p i) (hw i) (b i))
    rw [e]
    exact Q.responseCurve_eq (p i) (p:=.current (f i)) (hw i) (hx i) (hy i) hn
  · intro i n _ hn
    have hm := Nat.le_mul_of_pos_right m (NeZero.pos n)
    rw [← Q.flow_grouped (hx i) hn,← Q.flow_grouped (hy i) hn]
    exact (Q.flow_commute ((hx i).trans hm) ((hy i).trans hm)).map (cellMap d m n)
  · intro i n _ hn s
    rw [← Q.flow_grouped (hx i) hn,← Q.flow_grouped (hy i) hn,← hY i hn,← tilt_reindex]
    exact (((Q.flow_direction (L:=m*n) (x i) (p i)).smul_left (1:ℝ)).add_left
      ((Q.flow_direction (y i) (p i)).smul_left s)).map (cellMap d m n)
  · intro i n _ hn s
    rw [← Q.flow_grouped (hx i) hn,← Q.flow_grouped (hy i) hn,← hY i hn,← tilt_reindex,gibbs_change]
    exact gibbs_charge (fun a => ((Q.flow_spin (x i) a).smul_left (1:ℝ)).add_left
      ((Q.flow_spin (y i) a).smul_left s)) (p i) 1

end Kpz.Yangian.RationalSquare
