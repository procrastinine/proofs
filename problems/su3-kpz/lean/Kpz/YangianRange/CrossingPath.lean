import Kpz.YangianRange.CrossingSolution

/-!
# A homogeneous row at the reciprocal parameter

Removing either end of the row leaves the shorter row with a single
spectator site. This gives both the null vector of the insertion
difference and the product rules needed below.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def run (R : Two d) (m : ℕ) : register d m := monodromy (fun _ => R) (lI m)

omit [NeZero d] in
lemma run_zero (R : Two d) : run R 0 = 1 := by simp [run,monodromy,lI]

omit [NeZero d] in
lemma run_one (d m : ℕ) : run (d:=d) 1 m = 1 := by simp [run,monodromy]

omit [NeZero d] in
lemma run_smul (R : Two d) (z : ℂ) (m : ℕ) : run (z • R) m = z^m • run R m := by
  unfold run monodromy
  have h (l : List (Fin m)) :
      (l.map (fun i => thA i (z • R))).prod =
        z^l.length • (l.map (fun i => thA i R)).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_smul,ih,
        smul_mul_smul_comm,List.length_cons,pow_succ']
  simpa only [lI,List.length_reverse,List.length_finRange] using h (lI m)

omit [NeZero d] in
lemma run_real (Q : RationalSquare V) [NeZero m] (t : ℝ) :
    run (Q.R t) m = full Q m t := by rw [full,Cells.walk,segment_full,run]

lemma pad_step (R : Two d) {i : Fin m} {j : Fin n} (h : o+m ≤ n)
    (hj : j.val = o+i.val) : pad n o (thA i R) = thA j R := by
  apply ext_blocks
  intro a b
  rw [block_pad]
  exact padL_loc h 0 i j hj (block a b R)

lemma pad_product (R : Two d) (l : List (Fin m)) (f : Fin m → Fin n)
    (h : o+m ≤ n) (hf : ∀ i, (f i).val = o+i.val) :
    pad n o (monodromy (fun _ => R) l) = monodromy (fun _ => R) (l.map f) := by
  induction l with
  | nil => exact pad_one
  | cons i l ih =>
    rw [monodromy_cons,pad_mul _ _ h,pad_step _ h (hf i),ih,List.map_cons,monodromy_cons]

lemma run_first (R : Two d) (m : ℕ) :
    run R (m+1) = pad (m+1) 1 (run R m) * thA 0 R := by
  rw [run,run,pad_product _ _ Fin.succ (by omega) (fun i => by simp [add_comm]),
    lI,lI,List.finRange_succ,List.reverse_cons,List.map_reverse,monodromy_append]
  simp [monodromy]

lemma run_last (R : Two d) (m : ℕ) :
    run R (m+1) = thA (Fin.last m) R * pad (m+1) 0 (run R m) := by
  rw [run,run,pad_product _ _ Fin.castSucc (by omega) (fun i => by simp),
    lI,lI,List.finRange_succ_last,List.reverse_append,List.map_reverse,monodromy_append]
  simp [monodromy]

lemma cut_run (R : Two d) (m : ℕ) : cut R (run R m) = 0 := by
  rw [cut_apply,← run_first,← run_last,sub_self]

omit [NeZero d] in
lemma run_sym {R : Two d} (hr : Conserves V R) (m : ℕ) : Symmetric V (run R m) := by
  intro a
  unfold run monodromy
  apply Commute.list_prod_right
  intro X hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact joint_commutes (hr a).symm i

omit [NeZero d] in
lemma regular_vertex {R : ℂ → Two d} (hr : AnalyticAt ℂ R 0) (i : Fin m) :
    AnalyticAt ℂ (fun z => thA i (R z)) 0 :=
  regular_linear (E := Two d) (F := register d m) (thA i).toLinearMap hr

lemma regular_pad {Z : ℂ → register d m} (hz : AnalyticAt ℂ Z 0) (n o : ℕ) :
    AnalyticAt ℂ (fun z => pad n o (Z z)) 0 :=
  regular_linear (E := register d m) (F := register d n) (pad n o) hz

lemma regular_run {R : ℂ → Two d} (hr : AnalyticAt ℂ R 0) (m : ℕ) :
    AnalyticAt ℂ (fun z => run (R z) m) 0 := by
  induction m with
  | zero => simpa only [run_zero] using (analyticAt_const (𝕜:=ℂ) (E:=ℂ) (x:=0)
      (v:=(1 : register d 0)))
  | succ m ih =>
    simp only [run_last]
    exact (regular_vertex hr (Fin.last m)).fun_mul
      (regular_pad ih (m+1) 0)

lemma regular_cut {R : ℂ → Two d} (hr : AnalyticAt ℂ R 0) {Z : ℂ → register d m}
    (hz : AnalyticAt ℂ Z 0) : AnalyticAt ℂ (fun z => cut (R z) (Z z)) 0 := by
  simp only [cut_apply]
  exact ((regular_pad hz (m+1) 1).fun_mul
    (regular_vertex hr (0:Fin (m+1)))).fun_sub
      ((regular_vertex hr (Fin.last m)).fun_mul
        (regular_pad hz (m+1) 0))

end Kpz.Yangian.Range.Crossing
