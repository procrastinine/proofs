import Kpz.YangianEnergy.ProbeRotation
import Kpz.YangianEnergy.MomentSupport
import Kpz.YangianEnergy.WardCells

/-!
# Two separated intervals on a ring of cells

An interval of a periodic chain is specified by two cuts in its
unfolding. When the last and first sites interact the upper endpoint
may exceed the ring length. The two gaps, measured in cells, are
enough to apply the ordinary open-window estimate after translation.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Fin.NatCast

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable {a b e f u w r s : ℕ}

namespace Cells

/-- Support in the cells from a up to, but excluding, b. -/
def OnInterval (m a b : ℕ) (A : ChainOp d L) :=
  Local (((m*a:ℕ) : Fin L)) (m*b-m*a) A

namespace OnInterval

variable {A B : ChainOp d L}

omit [NeZero d] in
theorem iff :
    OnInterval m a b A ↔ ∀ X : ChainOp d L,
      (∀ j : ℕ, m*a ≤ j → j < m*b → ∀ Z : One d, Commute X (loc (j:Fin L) Z)) →
        Commute X A := by
  constructor
  · intro ha X hx
    apply ha
    intro i hi Z
    obtain ⟨j,rfl⟩ := mem_segment.mp hi
    simpa only [Nat.cast_add] using hx (m*a+j.val) (by omega) (by omega) Z
  intro h X hx
  apply h
  intro j hj hj' Z
  refine hx _ (mem_segment.mpr ⟨⟨j-m*a,by omega⟩,?_⟩) Z
  change _ + ((j-m*a:ℕ):Fin L) = _
  rw [← Nat.cast_add,Nat.add_sub_of_le hj]

omit [NeZero d] in
lemma enlarge (ha : OnInterval m a b A) (hl : e ≤ a) (hr : b ≤ f) : OnInterval m e f A :=
  iff.mpr fun X hx => iff.mp ha X fun j hj hj' =>
    hx j ((Nat.mul_le_mul_left m hl).trans hj) (hj'.trans_le (Nat.mul_le_mul_left m hr))

omit [NeZero d] in
lemma mul (ha : OnInterval m a b A) (hb : OnInterval m a b B) : OnInterval m a b (A*B) :=
  fun X h => (ha X h).mul_right (hb X h)

omit [NeZero d] in
lemma center (ha : OnInterval m a b A) (H : ChainOp d L) (β : ℝ) :
    OnInterval m a b (ThermalState.centered H β A) :=
  fun X h => (ha X h).sub_right ((Commute.one_right X).smul_right _)

omit [NeZero d] in
lemma spin (q : One d) (m a b : ℕ) :
    OnInterval m a b (L := L) (segmentSpin q (m*a) (m*b)) := by
  apply iff.mpr
  intro X hx
  apply Commute.sum_right
  intro i hi
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hi
  simpa only [Fin.cast_val_eq_self] using hx i.val hl hr q

omit [NeZero d] in
lemma shifted (ha : OnInterval m a b A) (k : Fin L)
    (hk : (↑(m*a:ℕ) : Fin L) + k = (↑(m*e:ℕ) : Fin L))
    (hw : b+e ≤ f+a) : OnInterval m e f (rotation d k A) := by
  intro X hx
  let U := rotation d k
  have h : Commute (U.symm X) A := by
    apply ha
    intro j hj Z
    apply Commute.of_map U.injective
    rw [AlgEquiv.apply_symm_apply]
    have ht : U (loc j Z) = loc (j+k) Z := rotate_loc _ _ _
    rw [ht]
    apply hx
    obtain ⟨l,rfl⟩ := mem_segment.mp hj
    have hw' := Nat.mul_le_mul_left m hw
    rw [Nat.mul_add,Nat.mul_add] at hw'
    refine mem_segment.mpr ⟨⟨l.val,by omega⟩,?_⟩
    rw [add_right_comm (↑(m*a:ℕ):Fin L) _ k, hk]
  simpa only [AlgEquiv.apply_symm_apply] using h.map U

omit [NeZero d] in
lemma outside (ha : OnInterval m a b A) (hb : m*b ≤ L) (j : Fin L)
    (hj : j.val < m*a ∨ m*b ≤ j.val) (Z : One d) : Commute (loc j Z) A := by
  apply iff.mp ha
  intro i hi hi' W
  apply loc_comm
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (hi'.trans_le hb)] at h'
  omega

variable [NeZero m] {X : Obs d (m*L)}

lemma cells (hx : OnInterval m a b X) (hb : b ≤ L) :
    After a (cellMap d m L X) ∧ Before b (cellMap d m L X) := by
  have hl := Nat.mul_le_mul_left m hb
  constructor
  · intro i hi
    apply cell_avoid
    intro j e f
    refine (hx.outside hl _ (.inl ?_) (eu e f)).symm.eq
    rw [index_val]
    have h := Nat.mul_le_mul_left m hi
    rw [Nat.mul_succ] at h
    omega
  intro i hi
  apply cell_avoid
  intro j e f
  refine (hx.outside hl _ (.inr ?_) (eu e f)).symm.eq
  rw [index_val]
  exact (Nat.mul_le_mul_left m hi).trans (Nat.le_add_left _ _)

lemma middle (hx : OnInterval m a b X) (hs : 1 ≤ s) (hl : 4*s ≤ L)
    (ha : 2*s ≤ a) (hb : b+2*s ≤ L) : Middle m L s X :=
  ⟨hs,hl,(hx.cells (by omega)).2.weaken (by omega),(hx.cells (by omega)).1.weaken ha⟩

end OnInterval
end Cells

namespace RationalSquare
variable [NeZero m] (Q : RationalSquare V) {x : Flows} (hx : width x ≤ m)
    (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖) {X W : Obs d (m*L)}

/-- Two products in either order, including a wrapping interval. -/
theorem arc_pair (hL : 4 ≤ L) (ha : OnInterval m a b X) (hw : OnInterval m u w W)
    (hab : a ≤ b) (hb : b+2*r+1 ≤ u) (hu : u ≤ w) (he : w+2*r ≤ L+a)
    (hz : gibbs (Q.flow (m*L) x) 1 X = 0 ∨ gibbs (Q.flow (m*L) x) 1 W = 0) :
    ‖gibbs (Q.flow (m*L) x) 1 (X * W)‖ ≤ 4*U.C * U.ρ^r * ‖X‖ * ‖W‖ ∧
    ‖gibbs (Q.flow (m*L) x) 1 (W * X)‖ ≤ 4*U.C * U.ρ^r * ‖X‖ * ‖W‖ := by
  let k : Fin (m*L) := (↑(m*r:ℕ)) - (↑(m*a:ℕ))
  let T := rotation d k
  have h₁ := ha.shifted k (e := r) (f := b-a+r) (by unfold k; abel) (by omega)
  have h₂ := hw.shifted k (e := u-a+r) (f := w-a+r) (by
    have h : (↑(m*u:ℕ) : Fin (m*L)) =
        ↑(m*(u-a):ℕ) + ↑(m*a:ℕ) := by
      rw [← Nat.cast_add,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    rw [h,Nat.mul_add m (u-a) r,Nat.cast_add]
    unfold k
    abel) (by omega)
  obtain ⟨hA,hB⟩ := h₁.cells (by omega)
  obtain ⟨hU,hW⟩ := h₂.cells (by omega)
  have hT := Q.translation_flow (hx.trans (Nat.le_mul_of_pos_right m (NeZero.pos L)))
  have hc : Commute X W := by
    apply Commute.of_map T.injective
    apply Commute.of_map (cellMap d m L).injective
    exact commute_separate hB (hU.weaken (by omega))
  rw [← hc.eq,and_self]
  have hi := Q.cell_pair hx hL U hA hB hU (hW.weaken (by omega))
    (by omega) (by omega) (by rw [hT.mean,hT.mean]; exact hz)
  rw [← map_mul,hT.mean] at hi
  rw [Periodic.rotation,coe_reindexAlgEquiv,reindex_norm,reindex_norm] at hi
  exact hi

end RationalSquare

end Kpz.Yangian
