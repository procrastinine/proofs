import Kpz.YangianEnergy.VelocitySupport
import Kpz.ThermalCells.Grouped
import Kpz.ThermalState.Measurement
import Kpz.YangianEnergy.Counted
import Kpz.YangianEnergy.SawCost

/-!
# Time evolution of a current far from the origin

The speed depends only on the generator of the time evolution. Neither
the Gibbs interaction nor the temperature occurs in the truncation.
-/

noncomputable section
open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate


namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d p n L s r : ℕ} [NeZero d] [NeZero p] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c ≤ p) {K t : ℝ}

lemma time_cell {W : ChainOp d (p*(n+1))} (hs : 1 ≤ s) (hn : 32*s = n+1)
    (hw : Periodic.Around (((p*(24*s):ℕ):Fin (p*(n+1)))-1) r W) (hr : r ≤ p)
    (hk : 0 < K) (hK : 4*‖(Q.localTerm hc).bond‖ ≤ K)
    (ht : 0 ≤ t) (hv : speedFor K*t ≤ s) :
    ∃ Y : ChainOp d (p*(n+1)), OnInterval p (20*s) (28*s) Y ∧ ‖Y‖ = ‖W‖ ∧
      ‖evo (Q.flow (p*(n+1)) c) t W - Y‖ ≤ 2*(‖W‖ * (3/4:ℝ)^s) := by
  let i : Fin (n+1) := ⟨24*s,by omega⟩
  have hi : i.val = 24*s := rfl
  have h₁ : p*(24*s) < p*(n+1) := Nat.mul_lt_mul_of_pos_left (by omega) (NeZero.pos _)
  have h₂ : 1 ≤ p*(24*s) := Nat.mul_pos (NeZero.pos _) (by omega)
  have hj : (((p*(24*s):ℕ):Fin (p*(n+1)))-1).val + 1 = p * i.val := by
    have he : ((p*(24*s):ℕ):Fin (p*(n+1))).val = p*(24*s) := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt h₁]
    have h₀ : ((p*(24*s):ℕ):Fin (p*(n+1))) ≠ 0 := by
      intro h
      rw [h,Fin.val_zero] at he
      omega
    rw [hi,Fin.val_sub_one_of_ne_zero h₀,he]
    omega
  have hu := supported_boundary i hj (by omega) (by omega) hr hw
  have hL : 4 ≤ n+1 := by omega
  let E := (Q.localTerm hc).bond_herm
  let T := cellMap d p (n+1)
  let R := nearH (openBond E) i (2+s)
  let B := evo R t (T W)
  have hb : SupportedAt i (2+s) B := hu.evolved (openBond E) (by omega) t
  refine ⟨T.symm B,?_,?_,?_⟩
  · apply OnInterval.of_cells
    · rw [show cellMap d p (n+1) (T.symm B) = B from T.apply_symm_apply _]
      exact hb.after.weaken (by omega)
    rw [show cellMap d p (n+1) (T.symm B) = B from T.apply_symm_apply _]
    exact hb.before.weaken (by omega)
  · suffices ‖T (T.symm B)‖ = ‖T W‖ by
      simpa only [T,cellMap,coe_reindexAlgEquiv,reindex_norm] using this
    rw [T.apply_symm_apply]
    exact opnorm_evo (bondEnergy_herm _ _) _ _
  · have hg := truncate_time hL E hu hk hK (r:=s) (by omega) (by omega) ht
    have he : T (evo (Q.flow (p*(n+1)) c) t W) =
        evo (Periodic.hamiltonian hL (Q.localTerm hc).bond) t (T W) := by
      rw [show T (evo _ _ _) = _ from evo_change (pack d p (n+1)) _ _ _,
        Q.flow_grouped hc hL]
      rfl
    have hT (A : ChainOp d (p*(n+1))) : ‖T A‖ = ‖A‖ := reindex_norm _ _
    rw [← hT (_ - _),map_sub,he,T.apply_symm_apply,← hT W]
    refine hg.trans ?_
    rw [mul_assoc ‖T W‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cone_decay hv) (norm_nonneg _)) (by norm_num)

theorem time_local [NeZero L] {W : ChainOp d L} (hs : 1 ≤ s) (hL : p*(32*s) = L)
    (hw : Periodic.Around (((p*(24*s):ℕ):Fin L)-1) r W) (hr : r ≤ p)
    (hk : 0 < K) (hK : 4*‖(Q.localTerm hc).bond‖ ≤ K)
    (ht : 0 ≤ t) (hv : speedFor K*t ≤ s) :
    ∃ Y : ChainOp d L, OnInterval p (20*s) (28*s) Y ∧ ‖Y‖ = ‖W‖ ∧
      ‖evo (Q.flow L c) t W - Y‖ ≤ 2*(‖W‖ * (3/4:ℝ)^s) := by
  obtain ⟨n, hn⟩ : ∃ n, 32*s = n+1 := ⟨32*s-1,by omega⟩
  rw [hn] at hL
  subst L
  exact Q.time_cell hc hs hn hw hr hk hK ht hv

end Kpz.Yangian.RationalSquare
