import Kpz.YangianEnergy.UniformRing

/-!
# Spin on a segment of a ring

The endpoints in this section use ordinary integer positions, with
the right endpoint excluded. A segment ending and starting at cell
boundaries becomes the corresponding segment of the grouped spin.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


namespace Periodic

variable {d L m a b c n o : ℕ} (q : One d)

def segmentSpin (q : One d) (a b : ℕ) : Obs d L :=
  ∑ i ∈ univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b), loc i q

lemma segmentSpin_split (ha : a ≤ b) (hb : b ≤ c) :
    segmentSpin (L := L) q a c = segmentSpin q a b + segmentSpin q b c := by
  simp only [segmentSpin, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | simp | omega
  all_goals omega

lemma segmentSpin_before (a b : ℕ) :
    Before b (segmentSpin (L := L) q a b) := by
  refine Avoid.sum _ _ fun i hi j hj u v => ?_
  rw [siteMU_E]
  exact (loc_comm (show i ≠ j by
    have := (mem_filter.mp hi).2
    intro he
    subst j
    omega) q _)

lemma segmentSpin_after (a b : ℕ) :
    After a (segmentSpin (L := L) q a b) := by
  refine Avoid.sum _ _ fun i hi j hj u v => ?_
  rw [siteMU_E]
  exact (loc_comm (show i ≠ j by
    have := (mem_filter.mp hi).2
    intro he
    subst j
    omega) q _)

lemma segmentSpin_norm [NeZero d] (a b : ℕ) :
    ‖segmentSpin (L := L) q a b‖ ≤ ‖q‖ * L := Block.norm_loc_sum q _

lemma pad_segmentSpin [NeZero d] (ho : o+n ≤ L) (hb : b ≤ n) :
    padL d 0 L o n (segmentSpin q a b) = segmentSpin q (o+a) (o+b) := by
  rw [segmentSpin, segmentSpin, map_sum]
  refine sum_bij (fun i _ => ⟨o+i.val, by omega⟩) ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_univ, true_and]
    intro i hi
    omega
  · intro i _ j _ h
    have he := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel he)
  · intro i hi
    have hv := (mem_filter.mp hi).2
    refine ⟨⟨i.val-o, by omega⟩,?_,Fin.ext (by dsimp; omega)⟩
    simp only [mem_filter, mem_univ, true_and]
    omega
  · intro i _
    exact padL_loc ho 0 i _ rfl _

lemma segmentSpin_arc [NeZero L] (i : Fin L) :
    segmentSpin q 0 (i.val+1) = arcSpin 0 i q := by
  rw [segmentSpin, arcSpin]
  congr 1
  ext j
  simp [mem_arc]

end Periodic

namespace Cells

variable {d L m : ℕ}

lemma segmentSpin_grouped (q : One d) (a b : ℕ) :
    cellMap d m L (segmentSpin q (m*a) (m*b)) = segmentSpin (cellSpin q m) a b := by
  simp only [segmentSpin, sum_filter, map_sum]
  rw [← Equiv.sum_comp (index m L), Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [cellSpin_sum, loc_sum]
  have he (i : Fin m) (k : ℕ) :
      (index m L (p,i)).val < m*k ↔ p.val < k := by
    rw [index_val]
    constructor
    · intro h
      by_contra! hk
      have := Nat.mul_le_mul_left m hk
      omega
    intro h
    have hv := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at hv
    omega
  have hg (i : Fin m) :
      m*a ≤ (index m L (p,i)).val ↔ a ≤ p.val := by
    simpa only [not_lt] using not_congr (he i a)
  simp_rw [hg, he]
  by_cases hp : a ≤ p.val ∧ p.val < b <;> simp [hp, cellMap_loc]

end Cells

namespace RationalSquare

variable {N d L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x : Flows}

theorem segment_mean (hx : width x ≤ L) (a b : ℕ) :
    gibbs (Q.flow L x) 1 (segmentSpin (V.act v) a b) = 0 := by
  rw [segmentSpin, gibbs_sum]
  refine sum_eq_zero fun i _ => ?_
  have he := Q.read_mean v .spin (NeZero.pos L) (Q.translation_flow hx) 1 i
  have hz : gibbs (Q.flow L x) 1 (Q.extensive v L .spin) = 0 :=
    gibbs_charge (Q.flow_spin x) v 1
  rw [hz] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne L))

end RationalSquare
end Kpz.Yangian
