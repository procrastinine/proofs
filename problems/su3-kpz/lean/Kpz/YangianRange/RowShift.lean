import Kpz.YangianRange.RowVariation
import Kpz.YangianRange.Interval
import Kpz.ThermalCells.FundamentalRow
import Kpz.Yangian.OpenChain

/-!
# The action of the swap row on interior tests

At zero rapidity a product of swaps moves a single spin back by one
site. Applying the same argument before the next crossing moves an
arbitrary register-site operator onto two adjacent physical sites.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Row

open Periodic Cells

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d]

abbrev phys (A : Obs d L) : register d L := siteHom (Fin d) _ A

omit [NeZero d] in
lemma fixed {ι : Type} [Fintype ι] [DecidableEq ι] {U A B : Mat ι}
    (hu : U * Uᴴ = 1) (h : A * U = U * B) : sweep U A = B := by
  rw [sweep, mul_assoc, h, ← mul_assoc, mul_eq_one_comm.mp hu, one_mul]

omit [NeZero d] in
lemma next_commutes [NeZero L] {i : Fin L} (h : m < L) (X : One d) :
    Commute (phys (loc (i + (m : Fin L)) X)) (walk Q i m 0) :=
  monodromy_disjoint _ (last_fresh i h) X

omit [NeZero d] in
lemma move [NeZero L] (i : Fin L) (h : m < L) (X : One d) :
    auxHom (Fin d) (Cfg d L) X * walk Q i (m+1) 0 =
      walk Q i (m+1) 0 * phys (loc (i + (m : Fin L)) X) := by
  simp only [walk_last, Q.placed_zero]
  rw [← mul_assoc, exchangeAt_reverse, mul_assoc, mul_assoc]
  exact congrArg (exchangeAt (i+(m:Fin L)) * ·) (next_commutes Q (i:=i) h X).eq

omit [NeZero d] in
lemma segment_commutes [NeZero L] (i : Fin L) (h : m < L) (X : One d) :
    Commute (phys (loc i X)) (walk Q (i+1) m 0) :=
  monodromy_disjoint _ (first_fresh i h) X

theorem position [NeZero L] (j : Fin L) (hj : j.val+1 < L) (X : One d) :
    sweep (walk Q (0:Fin L) L 0) (phys (loc (j+1) X)) = phys (loc j X) := by
  have hv : (0:Fin L) + (j.val : Fin L) = j := by simp
  have hv' : (0:Fin L) + ((j.val+1:ℕ) : Fin L) = j+1 := by simp
  have ht : walk Q (0:Fin L) L 0 =
      walk Q (j+1) (L-(j.val+1)) 0 * walk Q 0 (j.val+1) 0 := by
    have ht := segment_split (0:Fin L) (j.val+1) (L-(j.val+1))
    rw [Nat.add_sub_of_le (show j.val+1 ≤ L by omega), hv'] at ht
    unfold walk
    rw [ht, monodromy_append]
  apply fixed (walk_unit Q (0:Fin L) L 0)
  have he := move Q (0:Fin L) j.isLt X
  rw [hv] at he
  have hk := walk_first Q (j+1) (L-(j.val+1)-1) 0
  rw [Nat.sub_add_cancel (show 1 ≤ L-(j.val+1) by omega)] at hk
  rw [ht, hk]
  have hc := segment_commutes Q (j+1) (show L-(j.val+1)-1 < L by omega) X
  rw [← mul_assoc, ← mul_assoc, hc.eq, mul_assoc, Q.placed_zero]
  unfold phys at he ⊢
  rw [mul_assoc, ← mul_assoc (siteHom _ _ _) (exchangeAt _), ← exchangeAt_move]
  simp only [mul_assoc, he]

theorem two_sites (j : Fin n) (A : Two d) :
    sweep (walk Q (0:Fin (n+1)) (j.val+1) 0) (thA j.succ A) =
      phys (padL d 0 (n+1) j.val 2 (toCfg A)) := by
  apply fixed (walk_unit Q _ _ _)
  have hl (X : One d) := move Q (0:Fin (n+1)) (show j.val < n+1 by omega) X
  have hr (X : One d) := next_commutes Q (i:=0) (show j.val+1 < n+1 by omega) X
  have hu : (0:Fin (n+1)) + (j.val:Fin (n+1)) = j.castSucc := by
    exact Fin.ext (by simp)
  have hv : (0:Fin (n+1)) + ((j.val+1:ℕ):Fin (n+1)) = j.succ := by
    rw [zero_add]
    exact Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_succ])
  simp only [hu] at hl
  simp only [hv] at hr
  let P := reindexAlgEquiv ℂ ℂ (cfgEquiv d)
  change _ = _ * phys (padL d 0 (n+1) j.val 2 (P A))
  have he (X Y : One d) :
      padL d 0 (n+1) j.val 2 (P (auxHom (Fin d) _ X) * P (siteHom _ (Fin d) Y)) =
      loc j.castSucc X * loc j.succ Y := by
    rw [← map_mul, auxHom_apply, siteHom_apply, ← mul_kronecker_mul, mul_one, one_mul]
    exact pad_kron j X Y
  rw [kron_decomp A]
  simp only [phys, map_sum, map_smul, he, map_mul, thA_aux, thA_site, sum_mul, mul_sum,
    smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, (hr _).eq, ← mul_assoc, hl, mul_assoc]

end Kpz.Yangian.Range.Row
