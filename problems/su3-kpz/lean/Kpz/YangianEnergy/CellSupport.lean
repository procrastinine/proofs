import Kpz.YangianEnergy.Around
import Kpz.YangianEnergy.SeamCanonical

/-!
# Support after grouping sites into cells

A cell acts trivially when all of its microscopic sites do. We use
this to put a flux at the origin in the first and last cells, while
retaining wide buffers around a test in the middle of the ring.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Kpz.Setting
open scoped Matrix.Norms.L2Operator

namespace Cells

variable {d m n L : ℕ} [NeZero d]

lemma disjoint_comm {X Y : Obs d L}
    (h : ∀ i, (siteMU i).Comm X ∨ (siteMU i).Comm Y) : Commute X Y := by
  classical
  conv_rhs => rw [← Kpz.Setting.complete Y]
  refine Commute.sum_right _ _ _ fun v _ => ?_
  by_cases hz : cf v Y = 0
  · rw [hz, zero_smul]
    exact Commute.zero_right _
  refine Commute.smul_right ?_ _
  refine comm_tpv (univ.filter (fun i => (siteMU i).Comm X))
    (fun i hi => (mem_filter.mp hi).2) (fun i => fL (v i)) ?_
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi
  have he : v i = 0 := by
    by_contra hv
    exact hz (cf_zero_site ((h i).resolve_left hi) hv)
  rw [he, fL_zero]

lemma cell_avoid (p : Fin L) {X : Obs d (m*L)}
    (h : ∀ a, (siteMU (index m L (p,a))).Comm X) :
    (siteMU p).Comm (cellMap d m L X) := by
  let F := cellMap d m L
  intro b c
  let Y := F.symm (loc p (eu b c))
  have he : Commute X Y := by
    apply disjoint_comm
    intro i
    obtain ⟨⟨q,a⟩,rfl⟩ := (index m L).surjective i
    by_cases hq : p = q
    · subst q
      exact Or.inl (h a)
    right
    intro u v
    apply F.injective
    rw [siteMU_E, map_mul, map_mul, show F Y = loc p (eu b c) from F.apply_symm_apply _]
    unfold F
    rw [cellMap_loc]
    exact loc_comm hq _ _
  have hu := (he.map F).eq
  rw [show F Y = loc p (eu b c) from F.apply_symm_apply _] at hu
  exact hu

omit [NeZero d] in
lemma reindex_norm_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (X : Mat ι) : ‖reindex e e X‖ ≤ ‖X‖ := by
  let F : Mat ι →⋆ₐ[ℂ] Mat κ :=
    {(reindexAlgEquiv ℂ ℂ e).toAlgHom with
      map_star' := fun M => (conjTranspose_reindex e e M).symm}
  exact NonUnitalStarAlgHom.norm_apply_le F X

variable [NeZero m] [NeZero L] {r : ℕ}

theorem seam_support {X : Obs d (m*(n+1))} (hr : r < m) (hx : Periodic.Around 0 r X) :
    Seam.endsOnly 1 (cellMap d m (n+1) X) := by
  intro i hi
  apply cell_avoid
  intro a
  apply hx.avoid
  apply Apart.of_interval
  · rw [index_val]
    have := Nat.le_mul_of_pos_right m hi.1
    omega
  · rw [index_val, Nat.mul_succ]
    have h := Nat.mul_le_mul_left m (show i.val+1 ≤ n by omega)
    rw [Nat.mul_succ] at h
    omega

omit [NeZero d] in
lemma separated {k j : Fin L}
    (hj : r < j.val) (hj' : j.val + r < L)
    (hk : k.val + r < j.val ∨ j.val + r < k.val) : Apart r k j := by
  intro a b ha hb he
  have hv := congrArg Fin.val he
  rw [Fin.val_add, Fin.val_add, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt (by omega : a<L), Nat.mod_eq_of_lt (by omega : b<L),
    Nat.mod_eq_of_lt (by omega : j.val+b<L)] at hv
  by_cases h : k.val+a < L
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

theorem middle_support {X : Obs d (m*L)} {j : Fin (m*L)} {s : ℕ}
    (hr : r < m) (hj : m*(s+1) ≤ j.val) (hj' : j.val + m*(s+1) ≤ m*L)
    (hx : Periodic.Around j r X) :
    Before (L-s) (cellMap d m L X) ∧ After s (cellMap d m L X) := by
  rw [Nat.mul_succ] at hj hj'
  constructor
  · intro i hi
    apply cell_avoid
    intro a
    apply hx.avoid
    apply separated (by omega) (by omega)
    right
    rw [index_val]
    have h := Nat.mul_le_mul_left m (show L ≤ i.val + s by omega)
    rw [Nat.mul_add] at h
    omega
  · intro i hi
    apply cell_avoid
    intro a
    apply hx.avoid
    apply separated (by omega) (by omega)
    left
    rw [index_val]
    have h := Nat.mul_le_mul_left m (show i.val + 1 ≤ s by omega)
    rw [Nat.mul_succ] at h
    omega

end Cells
end Kpz.Yangian
