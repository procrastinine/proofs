import Kpz.YangianBoundary.MicroscopicVariance
import Kpz.YangianEnergy.ExchangeDerivative
import Kpz.ThermalRegister.PhysicalScalar

/-!
# Independence of the spin direction

At zero field the spin covariance in each finite ring is invariant
under the adjoint action. Its scalar coefficient is independent of
the direction, so equal-length directions give the same potential
and susceptibility on the full hierarchy.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.Singlet Kpz.Experiment Kpz.ThermalTransport
open scoped Fin.CommRing

open Block Kpz.ThermalRegister.Response Kpz.ThermalRegister.Response.ResponsePair

variable {w : Fin N → ℝ} (hw : ∑ a, (v a)^2 = ∑ a, (w a)^2)
include hw

theorem pair_direction {L : ℕ} [NeZero L] (c : Flows) (i j : Fin L) :
    gibbs (Q.flow L c) β (loc i (V.act v) * loc j (V.act v)) =
      gibbs (Q.flow L c) β (loc i (V.act w) * loc j (V.act w)) := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl h => rw [show v = w from Subsingleton.elim _ _]
  | inr h =>
    obtain ⟨a⟩ := h
    let W := weight (Q.flow L c) β
    have hW : SpinInvariant V W := fun b => commute_weight _ β (Q.flow_spin c b)
    rw [gibbs_ntr (Q.flow_herm c),gibbs_ntr (Q.flow_herm c)]
    change correlation W (V.act v) i j / _ = correlation W (V.act w) i j / _
    rw [correlation_direction hW _ _ a,correlation_direction hW _ _ a,hw]

theorem ring_direction (c : Flows) (n : ℕ) :
    Q.ringMoment v c n = Q.ringMoment w c n := by
  by_cases hn : n = 0
  · simp only [ringMoment,dite_eq_left hn]
  let _ : NeZero n := ⟨hn⟩
  rw [Q.ringMoment_explicit v c rfl,Q.ringMoment_explicit w c rfl]
  simp only [crossing,segmentSpin,Finset.sum_mul,Finset.mul_sum,gibbs_sum,
    Q.pair_direction v 1 hw]

theorem static_direction :
    Q.moment v = Q.moment w ∧ Q.susceptibility v = Q.susceptibility w := by
  have hm : Q.moment v = Q.moment w := by
    funext c
    simp only [moment,Q.ring_direction v hw]
  refine ⟨hm,?_⟩
  funext x
  apply mul_left_cancel₀ (show -2/G.Cadj ≠ 0 by have := G.Cadj_pos; positivity)
  rw [← Q.moment_exchange,← Q.moment_exchange,hm]

end Kpz.Yangian.RationalSquare
