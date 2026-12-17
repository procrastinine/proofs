import Kpz.YangianEnergy.Invariance

/-!
# Spin current of a finite-range interaction on a ring

For a density anchored at i, take minus its time derivative of the
spin from i through the cut at j. The term at a cut outside its range
vanishes because the density commutes with the total spin. Summing
over anchors gives a local current with an exact continuity equation
at every site, including the periodic boundary.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {d L : ℕ} [NeZero L] {i j : Fin L} {q : One d} {A : Fin L → ChainOp d L}

/-- The oriented arc from i to j, including both endpoints. -/
def arc (i j : Fin L) : Finset (Fin L) := univ.filter fun k => (k-i).val ≤ (j-i).val

omit [NeZero L] in
@[simp] lemma mem_arc {k : Fin L} : k ∈ arc i j ↔ (k-i).val ≤ (j-i).val := by
  simp [arc]

lemma arc_self (i : Fin L) : arc i i = {i} := by
  ext k
  rw [mem_arc, sub_self, Fin.val_zero, Nat.le_zero, Fin.val_eq_zero_iff, sub_eq_zero, mem_singleton]

lemma arc_all (i : Fin L) : arc i (i-1) = univ := by
  ext k
  rw [mem_arc, show i-1-i = -1 by abel]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  simp only [Fin.coe_neg_one, mem_univ, iff_true]
  exact Nat.le_of_lt_succ (k-i).isLt

lemma arc_prev (hij : j ≠ i) : arc i j = insert j (arc i (j-1)) ∧ j ∉ arc i (j-1) := by
  have hn : j-i ≠ 0 := sub_ne_zero.mpr hij
  have hp := (Fin.val_ne_zero_iff.mpr hn)
  have he : (j-1-i).val = (j-i).val - 1 := by
    rw [sub_right_comm, Fin.val_sub_one_of_ne_zero hn]
  constructor
  · ext k
    rw [mem_arc, mem_insert, mem_arc, he]
    have : k = j ↔ (k-i).val = (j-i).val := by rw [← Fin.ext_iff, sub_left_inj]
    rw [this]
    omega
  · rw [mem_arc, he]
    omega

def arcSpin (i j : Fin L) (q : One d) : ChainOp d L := ∑ k ∈ arc i j, loc k q

def contribution (M : ChainOp d L) (i j : Fin L) (q : One d) : ChainOp d L :=
  -Complex.I • adM M (arcSpin i j q)

def cutCurrent (A : Fin L → ChainOp d L) (q : One d) (j : Fin L) : ChainOp d L :=
  ∑ i, contribution (A i) i j q

def totalCurrent (A : Fin L → ChainOp d L) (q : One d) := ∑ j, cutCurrent A q j

lemma cut_identity {M : ChainOp d L} (hc : Commute M (charge q)) (i j : Fin L) :
    Complex.I • adM M (loc j q) = contribution M i (j-1) q - contribution M i j q := by
  by_cases hj : j = i
  · subst j
    rw [contribution, contribution, arcSpin, arcSpin, arc_self, sum_singleton, arc_all,
      ← charge, ad_eq_zero hc.eq, smul_zero, zero_sub, neg_smul, neg_neg]
  obtain ⟨ha,hb⟩ := arc_prev hj
  rw [contribution, contribution, arcSpin, arcSpin, ha, sum_insert hb, map_add, smul_add,
    neg_smul, neg_smul]
  abel

theorem cut_continuity (hc : ∀ i, Commute (A i) (charge q)) (j : Fin L) :
    Complex.I • adM (∑ i, A i) (loc j q) = cutCurrent A q (j-1) - cutCurrent A q j := by
  rw [cutCurrent, cutCurrent, ← Finset.sum_sub_distrib, ad_skew, map_sum, smul_neg,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ad_skew, smul_neg, neg_neg, cut_identity (hc i) i j]

lemma contribution_vanish {M : ChainOp d L} {r : ℕ} (hl : Local i r M)
    (hc : Commute M (charge q)) (hj : r ≤ (j-i).val+1) :
    contribution M i j q = 0 := by
  have h : Commute M (∑ k ∈ (arc i j)ᶜ, loc k q) := by
    refine Commute.sum_right _ _ _ fun k hk => ((hl.away ?_ q).symm)
    intro e
    obtain ⟨x, rfl⟩ := mem_segment.mp e
    apply (mem_compl.mp hk)
    rw [mem_arc, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  have he : charge q = arcSpin i j q + ∑ k ∈ (arc i j)ᶜ, loc k q :=
    (Finset.sum_add_sum_compl _ _).symm
  have hz := ad_eq_zero hc.eq
  rw [he, map_add, ad_eq_zero h.eq, add_zero] at hz
  rw [contribution, hz, smul_zero]

lemma contribution_local {M : ChainOp d L} {r : ℕ} (hl : Local i r M)
    (hc : Commute M (charge q)) (j : Fin L) : Local i r (contribution M i j q) := by
  intro X hX
  by_cases he : r ≤ (j-i).val+1
  · rw [contribution_vanish hl hc he]
    exact Commute.zero_right _
  have hs : Commute X (arcSpin i j q) := by
    refine Commute.sum_right _ _ _ fun k hk => hX k ?_ q
    have ht := mem_arc.mp hk
    refine mem_segment.mpr ⟨⟨(k-i).val, by omega⟩, ?_⟩
    simp
  exact (show Commute X (adM M (arcSpin i j q)) from commute_ad (hl X hX).eq hs.eq).smul_right _

omit [NeZero L] in
theorem totalCurrent_star (hh : ∀ i, (A i)ᴴ = A i) (hq : qᴴ = q) :
    (totalCurrent A q)ᴴ = totalCurrent A q := by
  simp only [totalCurrent, cutCurrent, contribution, arcSpin, ad_apply, conjTranspose_sum,
    conjTranspose_smul, Complex.star_def, Complex.conj_I,
    conjTranspose_sub, conjTranspose_mul, hh, conjTranspose_loc, hq, neg_smul,
    ← smul_neg, neg_sub]

open Kpz.ThermalState

omit [NeZero L] in
theorem gibbs_totalCurrent {N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {H : ChainOp d L} (hh : ∀ a, Commute H (charge (V.T a)))
    (hi : ∀ i a, Commute (A i) (charge (V.T a))) (v : Fin N → ℝ) (β : ℝ) :
    gibbs H β (totalCurrent A (V.act v)) = 0 := by
  rw [totalCurrent, gibbs_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [cutCurrent, gibbs_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [contribution, arcSpin, gibbs_smul, map_sum, gibbs_sum]
  suffices (∑ k ∈ arc i j, gibbs H β (adM (A i) (loc k (V.act v)))) = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun k _ => gibbs_equivariant hh ((adM (A i)).comp (locL k)) ?_ v β
  intro a Z
  change adM (charge (V.T a)) (adM (A i) (loc k Z)) = adM _ (loc k _)
  rw [ad_comm (hi i a).symm.eq, charge, total_ad]

theorem cut_bond (hL : 4 ≤ L) {h : Two d} (hc : Commute h (total q)) (j : Fin L) :
    cutCurrent (link hL h) q j = outgoing hL h q j := by
  rw [cutCurrent, Finset.sum_eq_single j]
  · rw [contribution, arcSpin, arc_self, sum_singleton, outgoing]
  · intro i _ hi
    have := Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hi.symm)
    exact contribution_vanish (local_link hL h i) (link_charge hL hc i) (by omega)
  · simp

theorem total_bond (hL : 4 ≤ L) {h : Two d} (hc : Commute h (total q)) :
    totalCurrent (link hL h) q = spinCurrent hL h q :=
  sum_congr rfl fun j _ => cut_bond hL hc j

end Periodic

end Kpz.Yangian
