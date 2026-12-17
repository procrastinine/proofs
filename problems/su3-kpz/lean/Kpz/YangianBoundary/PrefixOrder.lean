import Kpz.YangianBoundary.CellCrossing
import Kpz.YangianEnergy.OpenCell

/-!
# Restricting the ordered charge to an invariant prefix

For a spin-invariant operator supported at one end, the commutator
with the ordered charge only sees pairs within that end. In a crossing
pair the inside factor sums to one component of the total spin, which
commutes with the operator.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)


variable {m : ℕ}

lemma initial_spin (h : m ≤ L) (q : One d) :
    padL d 0 L 0 m (charge q) = segmentSpin q 0 m := by
  have he : charge (L:=m) q = segmentSpin q 0 m := by
    have ht : univ.filter (fun i : Fin m => 0 ≤ i.val ∧ i.val < m) = univ := by
      ext i
      simp
    rw [segmentSpin,ht,charge]
  rw [he,pad_segmentSpin _ (by omega) le_rfl,zero_add,zero_add]

lemma initial_ad (h : m ≤ L) (X A : Obs d m) :
    adM (padL d 0 L 0 m X) (padL d 0 L 0 m A) = padL d 0 L 0 m (adM X A) := by
  rw [ad_apply,ad_apply,map_sub,padL_mul (by omega),padL_mul (by omega)]

lemma initial_row (h : m ≤ L) (X : Obs d m) (p r : One d)
    (hx : Commute X (charge p)) :
    adM (padL d 0 L 0 m X) (∑ j : Fin L, left j p * loc j r) =
      padL d 0 L 0 m (adM X (∑ j : Fin m, left j p * loc j r)) := by
  let F := padL d 0 L 0 m
  have hb : Before m (F X) := by simpa only [zero_add] using pad_before (n:=L) (o:=0) X
  have he (j : Fin L) (hj : m ≤ j.val) :
      adM (F X) (left j p * loc j r) = 0 := by
    have ht : Commute (F X) (segmentSpin p 0 m) := by
      rw [← initial_spin h]
      exact show F X * F (charge p) = F (charge p) * F X by
        rw [← padL_mul (by omega),← padL_mul (by omega),hx.eq]
    rw [left_segment,segmentSpin_split p (Nat.zero_le m) hj]
    exact ad_eq_zero ((ht.add_right (commute_separate hb (segmentSpin_after p m j.val))).mul_right
      (commute_separate hb ((loc_after j r).weaken hj))).eq
  have hf (i : Fin m) :
      F (left i p * loc i r) = left (Fin.castLE h i) p * loc (Fin.castLE h i) r := by
    rw [left_segment,left_segment,padL_mul (by omega),
      pad_segmentSpin p (by omega) i.isLt.le,zero_add,zero_add,
      padL_loc (by omega : 0+m ≤ L) 0 i (Fin.castLE h i) (by simp)]
    rfl
  rw [map_sum,map_sum,map_sum,
    ← sum_subset (filter_subset (fun j : Fin L => j.val < m) univ)
      (fun j _ hj => he j (by simpa using hj : m ≤ j.val))]
  symm
  refine sum_bij' (fun i _ => Fin.castLE h i) (fun j hj => ⟨j.val,(mem_filter.mp hj).2⟩)
    (fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i _ => ?_)
  rw [← initial_ad h,show padL d 0 L 0 m _ = _ from hf i]

theorem ordered_prefix (h : m ≤ L) (X : Obs d m)
    (hx : ∀ w, Commute X (charge (V.act w))) :
    spinDeriv (padL d 0 L 0 m X) (ordered V (V.act v) L) =
      padL d 0 L 0 m (spinDeriv X (ordered V (V.act v) m)) := by
  have hc (a : Fin N) : Commute X (charge (adM (V.T a) (V.act v))) := by
    rw [ad_apply,V.comm_act,charge]
    simp only [loc_smul,← Finset.smul_sum]
    exact (hx _).smul_right _
  rw [spinDeriv,spinDeriv,← ad_apply,← ad_apply,ordered,ordered]
  simp only [map_smul,map_sum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simpa only [map_sum,left] using initial_row h X _ (V.T i) (hc i)

variable [NeZero m] [NeZero L]

lemma retained_eq (h : m ≤ L) (x : Flows) :
    retained Q v x m L = interaction Q (plain L) x -
      padL d 0 L 0 m (interaction Q (plain m) x) := by
  have e := open_prefix Q v 0 h x
  have f := open_sum Q v 0 L x
  simp only [openH,field,neg_zero,zero_smul,zero_add] at e f
  rw [eq_sub_iff_add_eq,← e,← f,retained,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold FiniteRange.retain
  split_ifs <;> simp <;> omega

theorem retained_ordered (h : m ≤ L) {x : Flows} (hx : width x < m) :
    spinDeriv (retained Q v x m L) (ordered V (V.act v) L) =
      (2:ℂ) • (padL d 0 L 0 m (far Q m x (V.act v)) - far Q L x (V.act v)) := by
  have e (X W Y : Obs d L) : spinDeriv (X-W) Y = spinDeriv X Y - spinDeriv W Y := by
    rw [spinDeriv,spinDeriv,spinDeriv,Matrix.sub_mul,Matrix.mul_sub,← smul_sub]
    congr 1
    abel
  have ht := congrArg (padL d 0 L 0 m) (face_diff Q v x m)
  rw [map_sub,map_smul,← face_shift Q h hx] at ht
  rw [retained_eq Q v h,e,ordered_prefix v h _ (interaction_spin Q (plain m) x)]
  calc
    _ = (2:ℂ) • ((1/2:ℂ) • spinDeriv (interaction Q (plain L) x) (ordered V (V.act v) L) -
        (1/2:ℂ) • padL d 0 L 0 m (spinDeriv (interaction Q (plain m) x) (ordered V (V.act v) m))) := by
      rw [← smul_sub,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
    _ = _ := by rw [← face_diff,← ht,sub_sub_sub_cancel_left]

end Kpz.Yangian.BoundaryRow
