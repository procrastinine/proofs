import Kpz.YangianEnergy.OpenCell

/-!
# A uniform comparison of open spectral rows with periodic flows

Removing the first cell is a bounded perturbation of one end of the open
chain. After grouping the remaining terms, the periodic comparison only
changes the seam. Both errors decay exponentially with the distance to
the observable.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Cells

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero d] {m n : ℕ} [NeZero m] {x : Flows}

def groupedReflection (m L : ℕ) (X : Obs d (m*L)) :=
  cellMap d m L (permutation Fin.revPerm X)

theorem retained_seam (hx : width x ≤ m) (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖)
    [NeZero L] (hL : 4 ≤ L) {r : ℕ} {X : Obs d (m*L)}
    (hb : Before (L-r) (groupedReflection m L X)) (ha : After r (groupedReflection m L X)) :
    ‖gibbs (retained Q 0 x m (m*L)) 1 X -
      gibbs (Q.flow (m*L) x) 1 (permutation Fin.revPerm X)‖ ≤ U.C * U.ρ^r * ‖X‖ := by
  cases L with
  | zero => omega
  | succ n =>
    have hs := U.seam (Q.localTerm hx).bond_herm le_rfl hL hb ha
    rw [← retained_grouped Q 0 hx hL,← Q.flow_grouped hx hL] at hs
    let H := retained Q 0 x m (m*(n+1))
    let Y := permutation Fin.revPerm X
    let F := pack d m (n+1)
    let E := permute d Fin.revPerm (L := m*(n+1))
    change ‖gibbs (reindex F F _) 1 (reindex F F Y) -
      gibbs (reindex F F (reindex E E H)) 1 (reindex F F Y)‖ ≤
      U.C * U.ρ^r * ‖reindex F F Y‖ at hs
    rw [gibbs_change,gibbs_change,reindex_norm] at hs
    unfold Y at hs
    change ‖gibbs _ 1 (reindex E E X) - gibbs (reindex E E H) 1 (reindex E E X)‖ ≤
      U.C * U.ρ^r * ‖reindex E E X‖ at hs
    rw [gibbs_change,reindex_norm,norm_sub_rev] at hs
    exact hs

/-- An operator norm estimate, uniform in the volume and in the observable. -/
theorem open_comparison (hx : width x ≤ m) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {L : ℕ} [NeZero L], 4 ≤ L → ∀ {r : ℕ}, m+r ≤ m*L → ∀ {X : Obs d (m*L)},
      After (m+r) X → Before (L-r) (groupedReflection m L X) →
      After r (groupedReflection m L X) →
      ‖gibbs (interaction Q (plain (m*L)) x) 1 X -
        gibbs (Q.flow (m*L) x) 1 (permutation Fin.revPerm X)‖ ≤ C * ρ^r * ‖X‖ := by
  have h0 := open_range Q 0 0 1 x (T := 0) (by simp)
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := FiniteRange.environment h0.positive h0.nonneg
  obtain ⟨U⟩ := UniformRing.exists_uniform (d^m) (norm_nonneg (Q.localTerm hx).bond)
  refine ⟨C+U.C,max ρ U.ρ,add_pos hc U.pos,lt_max_of_lt_left hp,max_lt hr U.decay,?_⟩
  intro L _ hL r hmr X ha hb hx'
  have hA := open_range Q 0 0 (m*L) x (T := 0) (by simp)
  have hB := hA.restrict (fun i => m ≤ i.val)
  have h := he hA hB (Nat.le_add_right m r)
    (Or.inr ⟨ha,hmr,fun i hi => by rw [FiniteRange.retain,ite_eq_left hi]⟩)
  rw [open_sum,openH,field,neg_zero,zero_smul,zero_add,Nat.add_sub_cancel_left] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gibbs (retained Q 0 x m (m*L)) 1 X) _).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (h.trans (by gcongr; exact le_max_left ..))
    ((retained_seam Q hx U hL hb hx').trans (by
      have := U.rate
      have := U.pos
      gcongr
      exact le_max_right ..))

end Kpz.Yangian.BoundaryRow
