import Kpz.ThermalCells.JetBounds
import Kpz.ThermalCells.HierarchyTrain
import Kpz.ThermalCurrent.VertexSpectator
import Kpz.YangianEnergy.CellSupport

/-!
# The boundary term for a finite flow

The moving representation can have arbitrary dimension. Its only
contribution to the estimate is through the positive derivatives
of its one-site crossing.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V}

    {R : Gate α d} {K : ℝ → PairM α (Fin d)}

open Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalState Kpz.ThermalTransport Auxiliary

variable [NeZero d] [NeZero m] [Nonempty α] {A s : ℝ}

omit [NeZero m] in
lemma norm_first (X : PairM α (Cfg d m)) : ‖X‖ ≤ ‖eA2 (Fin d) X‖ := by
  have h : ‖ptrA (Probe.split α (Fin d) d m (eA2 (Fin d) X))‖ ≤ ‖eA2 (Fin d) X‖ :=
    (norm_ptrA _).trans (reindex_norm_le (Probe.reorder α (Fin d) (Cfg d m)) _)
  rwa [Probe.split_first,Gate.ptrA_siteHomG] at h

def walkBound (Q : RationalSquare V) (m : ℕ) [NeZero m] : ℝ :=
  ∑ i ∈ range (m+1), ‖BoundaryRow.jet (walk Q (0:Fin m) m) i‖

omit [NeZero d] in
lemma walkBound_spec : BoundedJets m (walk Q (0:Fin m) m) (walkBound Q m) :=
  fun _ hi => Finset.single_le_sum (f := fun i => ‖BoundaryRow.jet (walk Q (0:Fin m) m) i‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))

def factor (Q : RationalSquare V) (m : ℕ) [NeZero m] : ℝ :=
  2 ^ m * (2 ^ m * walkBound Q m) * walkBound Q m

omit [NeZero d] in
lemma factor_nonneg : 0 ≤ factor Q m := by unfold factor walkBound; positivity

theorem endpoint_bound {X : ℝ → PairM α (Fin d)} (hX : Smooth X)
    (ha : BoundedJets m X A) (hn : n ≤ m-1) :
    ‖BoundaryRow.jet (Probe.endpoint Q m X) n‖ ≤ factor Q m * A := by
  have hw := walk_smooth Q (0 : Fin m) m
  have h1 := (walkBound_spec (Q := Q) (m := m)).map hw (eB2 α) (norm_eB2 α)
  have h2 := ha.map hX (auxHom _ (Cfg d m)) norm_register
  have hb := h1.ad h2
    (smooth_linear ((eB2 α).toLinearMap.restrictScalars ℝ) hw)
    (smooth_linear ((auxHom _ _).toLinearMap.restrictScalars ℝ) hX)
  have he : BoundaryRow.jet (Probe.moved Q (0 : Fin m) m X) n =
      eA2 (Fin d) (BoundaryRow.jet (Probe.endpoint Q m X) n) :=
    (Probe.same_endpoint Q hX n hn).trans
      (jet_map (eA2 (Fin d)) (Probe.smooth_endpoint Q hX) _)
  refine (norm_first _).trans ?_
  rw [← he]
  refine (hb _ (le_trans hn (Nat.sub_le _ _))).trans ?_
  unfold factor
  exact le_of_eq (by ring)

def chargeCost (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows) :=
  (∑ n ∈ c.support, |c n|) * factor Q m

omit [NeZero d] in
lemma chargeCost_nonneg (c : Flows) : 0 ≤ chargeCost Q m c :=
  mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) factor_nonneg

variable {c : Flows}

lemma correction_bound (h : Intertwines Q R K) (hc : width c ≤ m)
    (ha : BoundedJets m (source K) A) :
    ‖endCorrection Q K m c‖ ≤ chargeCost Q m c * A := by
  rw [chargeCost,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul,Real.norm_eq_abs,norm_smul,Complex.norm_I,one_mul,mul_assoc]
  have hn := width_le.mp hc i hi
  exact mul_le_mul_of_nonneg_left (endpoint_bound (smooth_source h.smooth) ha
    (by omega : i ≤ m - 1)) (abs_nonneg _)

theorem Intertwines.tangent_bound (h : Intertwines Q R K) (hc : width c ≤ m)
    (ha : BoundedJets m (source K) A) :
    ‖endpointTangent Q R K m c‖ ≤ chargeCost Q m c * A := by
  let L : PairM α (Cfg d m) →⋆ₐ[ℂ] PairM α (Fin (d ^ m)) :=
    { encodeRegister α d m with map_star' := fun X => encodeRegister_star X }
  rw [endpointTangent,norm_smul,norm_neg,Complex.norm_I,one_mul]
  refine (norm_mul_le ..).trans ?_
  rw [norm_unitary (cellGate R m).unit_left, one_mul]
  exact (NonUnitalStarAlgHom.norm_apply_le L _).trans (correction_bound h hc ha)

theorem Intertwines.train_bound (h : Intertwines Q R K) (hc : width c + 1 ≤ m)
    (hs : 1 ≤ s) (ha : ∀ i ≤ m, ‖BoundaryRow.jet K (i+1)‖ ≤ A/s) :
    ∃ T : Train (Q.cellEnergy hc) (cellGate R m),
      T.B ≤ chargeCost Q m c * (2 ^ m * (1+A) * A) / s := by
  have hd : BoundedJets m (deriv K) (A/s) := by
    intro i hi
    rw [jet_deriv]
    exact ha _ hi
  obtain ⟨T,hT⟩ := h.train hc
  refine ⟨T,?_⟩
  rw [hT, mul_div_assoc, mul_div_assoc]
  exact h.tangent_bound (Nat.le_of_succ_le hc)
    (BoundedJets.source_bound h.smooth (h.unitary 0) hs hd)

end Displacement
end Kpz.Yangian.Cells
