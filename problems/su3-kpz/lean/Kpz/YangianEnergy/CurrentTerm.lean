import Kpz.ThermalCells.Grouped

/-!
# A common cell interaction for the physical spin current

Each density contributes to several nearby cuts. Summing over those
cuts first gives a current density on the same sites as the original
interaction. We can therefore block the total current in the same
basis used for the Hamiltonian and the conserved charges.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

namespace Periodic

variable {d m L r : ℕ} [NeZero L] {i : Fin L} {q : One d} {M : ChainOp d L}

def anchored (m : ℕ) (M : ChainOp d L) (i : Fin L) (q : One d) :=
  ∑ a ∈ range m, -Complex.I • adM M (∑ t ∈ range (a+1), loc (i+(t:Fin L)) q)

lemma arcSpin_eq (i : Fin L) (q : One d) {a : ℕ} (ha : a < L) :
    (∑ t ∈ range (a+1), loc (i+(t:Fin L)) q) = arcSpin i (i+(a:Fin L)) q := by
  refine Finset.sum_bij (fun t _ => i+(t:Fin L)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rw [mem_range] at ht
    rw [mem_arc, add_sub_cancel_left, add_sub_cancel_left, Fin.val_natCast, Fin.val_natCast,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : t < L)]
    omega
  · intro t ht u hu he
    rw [mem_range] at ht hu
    have hv := congrArg Fin.val (add_left_cancel he)
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : t < L),
      Nat.mod_eq_of_lt (by omega : u < L)] at hv
    exact hv
  · intro j hj
    rw [mem_arc, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt ha] at hj
    exact ⟨(j-i).val, mem_range.mpr (by omega), by simp⟩

lemma anchored_eq (hm : m ≤ L) (hr : r ≤ m)
    (hl : Local i r M) (hc : Commute M (charge q)) :
    anchored m M i q = ∑ j, contribution M i j q := by
  let E := univ.filter fun j : Fin L => (j-i).val < m
  trans ∑ j ∈ E, contribution M i j q
  · refine Finset.sum_bij (fun t _ => i+(t:Fin L)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_range] at ht
      simp [E, Fin.val_natCast, Nat.mod_eq_of_lt (show t < L by omega), ht]
    · intro t ht u hu he
      rw [mem_range] at ht hu
      have hv := congrArg Fin.val (add_left_cancel he)
      rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : t < L),
        Nat.mod_eq_of_lt (by omega : u < L)] at hv
      exact hv
    · intro j hj
      exact ⟨(j-i).val, mem_range.mpr (mem_filter.mp hj).2, by simp⟩
    · intro t ht
      rw [arcSpin_eq i q ((mem_range.mp ht).trans_le hm)]
      rfl
  · refine sum_subset (subset_univ E) fun j hj he => contribution_vanish hl hc ?_
    simp only [E, mem_filter, hj, true_and, not_lt] at he
    omega

theorem totalCurrent_eq (hm : m ≤ L) (hr : r ≤ m) {A : Fin L → ChainOp d L}
    (hl : ∀ i, Local i r (A i)) (hc : ∀ i, Commute (A i) (charge q)) :
    totalCurrent A q = ∑ i, anchored m (A i) i q := by
  unfold totalCurrent cutCurrent
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (anchored_eq hm hr (hl i) (hc i)).symm

end Periodic

namespace RationalSquare

open Cells Periodic

variable {d m L N : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}

def currentTerm (hc : width c + 1 ≤ m) (v : Fin N → ℝ) : LocalTerm d m where
  op _ _ i := anchored m (Q.flowDensity i c) i (V.act v)
  herm _ _ _ i := by
    simp only [anchored, ad_apply, conjTranspose_sum, conjTranspose_smul, Complex.star_def,
      Complex.conj_I, conjTranspose_sub, conjTranspose_mul, Q.flowDensity_herm,
      conjTranspose_loc, V.act_herm, neg_smul, ← smul_neg, neg_sub]
  natural f g i j hL hM h := by
    have he : f (Q.flowDensity i c) = g (Q.flowDensity j c) :=
      (Q.localTerm (show width c ≤ m by omega)).natural f g i j hL hM h
    unfold anchored
    rw [map_sum, map_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    have hx := sum_congr (s₁ := range (a+1)) rfl fun t ht =>
      h t (by rw [mem_range] at ht; omega) (V.act v)
    rw [ad_apply, ad_apply]
    simp only [map_smul, map_sub, map_mul, map_sum, he, hx]

theorem current_grouped [NeZero m] [NeZero L] (hc : width c + 1 ≤ m)
    (v : Fin N → ℝ) (hL : 4 ≤ L) :
    reindex (pack d m L) (pack d m L) (Q.flowCurrent (m*L) c (V.act v)) =
      hamiltonian hL (Q.currentTerm hc v).bond := by
  rw [flowCurrent, totalCurrent_eq (Nat.le_mul_of_pos_right m (NeZero.pos L))
    (show width c ≤ m by omega) (Q.flow_local c) (fun i => Q.flowDensity_direction c i v)]
  exact (Q.currentTerm hc v).grouped hL

end RationalSquare
end Kpz.Yangian
