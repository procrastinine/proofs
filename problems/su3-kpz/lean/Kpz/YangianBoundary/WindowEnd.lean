import Kpz.YangianBoundary.OrderedWindow
import Kpz.YangianEnergy.CellSupport

/-!
# Removing the end spins from a microscopic interval

After the spin at each site is centered, the correlation of an
ordered pair with the current is small whenever one of its two
sites is far from the cut. This controls arbitrary omissions in
the outer cells of the interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.Experiment

private def endWeight {M : ℝ} (B : Buffer M) (η : Bond (d^m)) (V : Rep G (Fin d))
    (q : One d) (a : Fin N) :=
  B.q * (B.coeff * (2 * ‖η.h‖ * ‖cellSpin q m‖ * ‖adM (V.T a) q‖ * ‖V.T a‖))

omit [NeZero m] in
private lemma endWeight_nonneg {M : ℝ} (B : Buffer M) (η : Bond (d^m)) (V : Rep G (Fin d))
    (q : One d) (a : Fin N) :
    0 ≤ endWeight B η V q a := by
  have := B.qpos
  have := B.coeff_pos
  unfold endWeight
  positivity

variable {M : ℝ} (B : Buffer M) (hβ : correctionBound (Q.cellEnergy hc) β ≤ M)

include hβ

private lemma missing_piece {S : Finset (Fin (m*(edges n+1)))} (hs : CoversMiddle m n S)
    (a : Fin N) (l : ℕ) (i j : Fin (m*(edges n+1))) (h : ¬ (i ∈ S ∧ j ∈ S)) :
    ‖openWindow (Q.cellEnergy hc) β
      (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
        cellMap d m (edges n+1) (loc i (adM (V.T a) (V.act v)) * loc j (V.T a))) l l‖ ≤
      endWeight B (Q.cellEnergy hc) V (V.act v) a * B.rho^n := by
  obtain ⟨⟨x,u⟩,rfl⟩ := (index m (edges n+1)).surjective i
  obtain ⟨⟨y,w⟩,rfl⟩ := (index m (edges n+1)).surjective j
  have h₁ : ZeroSpin (Q.cellEnergy hc) β (inside u (adM (V.T a) (V.act v))) := by
    intro k i
    rw [← inside_action]
    exact gibbs_loc_ad 0 i β _ _ (Q.cell_basis hc a)
  rw [map_mul,cellMap_loc,cellMap_loc,
    window_eq _ _ _ (by unfold edges; omega : l+edges n+l = edges (n+l))]
  let P := inside u (adM (V.T a) (V.act v))
  let W := inside w (V.T a)
  change ‖gibbs (chainH (Q.cellEnergy hc) (n+l)) β
    (padL _ 0 _ l _ (currentPiece (Q.cellEnergy hc) (cellSpin (V.act v) m) P W n x y))‖ ≤ _
  rw [pad_currentPiece]
  have hh := wide_piece B hβ (Q.cell_zero_current hc v β) h₁ (Q.cell_zero_basis hc β w a)
    _ _ _ (wide_push l (missing_wide hs h))
  have hp : ‖P‖ ≤ ‖adM (V.T a) (V.act v)‖ :=
    (reindex_norm_le _ _).trans (norm_loc_op_le _ _)
  have hw : ‖W‖ ≤ ‖V.T a‖ := (reindex_norm_le _ _).trans (norm_loc_op_le _ _)
  have := B.coeff_pos
  have := B.qpos
  refine (B.unweight (mul_nonneg B.coeff_pos.le (pieceSize_nonneg ..)) hh).trans ?_
  unfold endWeight pieceSize
  have := B.rho_pos
  gcongr

private lemma missing_window {S : Finset (Fin (m*(edges n+1)))} (hs : CoversMiddle m n S)
    (l : ℕ) :
    ‖openWindow (Q.cellEnergy hc) β
      (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
        cellMap d m (edges n+1) (ordered V (V.act v) (m*(edges n+1)))) l l -
      openWindow (Q.cellEnergy hc) β
        (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
          cellMap d m (edges n+1) (orderedOn V (V.act v) S)) l l‖ ≤
      ((edges n+1:ℕ):ℝ)^2 *
        ((m^2 * ∑ a, endWeight B (Q.cellEnergy hc) V (V.act v) a) * B.rho^n) := by
  rw [openWindow,openWindow,← gibbs_sub,← map_sub,← Matrix.mul_sub,← map_sub,ordered_missing]
  simp only [map_smul,map_sum,Matrix.mul_smul,Finset.mul_sum,gibbs_smul,gibbs_sum]
  have he : ∀ a, 0 ≤ endWeight B (Q.cellEnergy hc) V (V.act v) a :=
    endWeight_nonneg B _ V _
  have := B.rho_pos
  rw [Finset.sum_mul,Finset.mul_sum]
  refine norm_sum_le_of_le _ fun a _ => ?_
  refine le_trans (b:=((m*(edges n+1):ℕ):ℝ) * (((m*(edges n+1):ℕ):ℝ) *
      (endWeight B (Q.cellEnergy hc) V (V.act v) a * B.rho^n))) ?_ ?_
  · have := he a
    refine norm_box_sum _ (by positivity) fun j _ => norm_box_sum _ (by positivity) fun i hi => ?_
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
    exact Q.missing_piece hc v β B hβ hs a l i j (mem_filter.mp hi).2
  rw [Nat.cast_mul]
  ring_nf
  exact le_rfl

omit hβ in
theorem missing_bound :
    ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧ r < 1 ∧
      ∀ n (S : Finset (Fin (m*(edges n+1)))), CoversMiddle m n S →
        ‖bulkValue (Q.cellEnergy hc) β
          (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
            cellMap d m (edges n+1) (ordered V (V.act v) (m*(edges n+1)))) -
          bulkValue (Q.cellEnergy hc) β
            (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
              cellMap d m (edges n+1) (orderedOn V (V.act v) S))‖ ≤
          ((edges n+1:ℕ):ℝ)^2 * (A * r^n) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound (Q.cellEnergy hc) β)
  refine ⟨m^2 * ∑ a, endWeight B (Q.cellEnergy hc) V (V.act v) a,B.rho,
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => endWeight_nonneg ..),
    B.rho_pos,B.rho_lt,fun n S hs => ?_⟩
  exact le_of_tendsto ((window_tendsto _ _ _).sub (window_tendsto _ _ _)).norm
    (Eventually.of_forall (Q.missing_window hc v β B le_rfl hs))

end Kpz.Yangian.RationalSquare
