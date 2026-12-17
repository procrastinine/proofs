import Kpz.YangianCorrected.RotationField

/-!
# The corrections retained by a sequence of windows

A correction appears exactly at the last site of its support. It
survives precisely when the memory at that site reaches its first
site. A reset therefore removes just the terms crossing the cut.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded

def retained (F : Family ι (Mat α)) (t : Finset ι) (o : ℕ → ℕ) :=
  t.filter fun i => F.hi i - 1 - o (F.hi i - 1) ≤ F.lo i

def ending (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) :=
  t.filter fun i => m ≤ F.lo i ∧ F.hi i = n+1

def added (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) :=
  ∑ i ∈ F.ending t m n, F.z i

lemma retained_all (h : F.Tested t r) {d : ℕ} (hd : r ≤ d+1) :
    F.retained t (fun _ => d) = t := by
  apply filter_eq_self.mpr
  intro i hi
  have he := h.width i hi
  change F.hi i - 1 - d ≤ F.lo i
  omega

lemma retained_added (F : Family ι (Mat α)) (t : Finset ι)
    (o : ℕ → ℕ) (m n : ℕ) :
    F.added (F.retained t o) m n = F.added t (max m (n-o n)) n := by
  have he : F.ending (F.retained t o) m n = F.ending t (max m (n-o n)) n := by
    ext i
    by_cases h : F.hi i = n+1
    · simp [retained,ending,h,max_le_iff,and_assoc,and_comm,and_left_comm]
    · simp [retained,ending,h]
  rw [added,he,added]

lemma cross_sum (F : Family ι (Mat α)) (m n : ℕ) :
    ∑ x ∈ Ico m n, cross (F.S x) (F.S n) = cross (Q F.S m n) (F.S n) := by
  let f : Cartesian (Mat α) →+ Cartesian (Mat α) :=
    { toFun := fun X => cross X (F.S n)
      map_zero' := by funext i; fin_cases i <;> simp [cross]
      map_add' := fun X Y => Rotation.turn_add X Y (F.S n) }
  exact (map_sum f F.S (Ico m n)).symm

lemma corrected_step (F : Family ι (Mat α)) (t : Finset ι) (hm : m ≤ n) :
    F.corrected t m (n+1) =
      F.corrected t m n + cross (Q F.S m n) (F.S n) + F.added t m n := by
  classical
  have he : F.active t m (n+1) = F.active t m n ∪ F.ending t m n := by
    ext i
    simp only [active,ending,mem_filter,mem_union]
    grind
  have hd : Disjoint (F.active t m n) (F.ending t m n) := by
    rw [disjoint_left]
    simp only [active,ending,mem_filter]
    grind
  simp only [corrected,Z,one_smul,he,sum_union hd,pairs,added]
  rw [sum_Ico_succ_top hm,F.cross_sum]
  abel

lemma corrected_empty (F : Family ι (Mat α)) (t : Finset ι) (m : ℕ) :
    F.corrected t m m = 0 := by
  have he : F.active t m m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hs := F.support i
    have hh := (mem_filter.mp hi).2
    omega
  simp [corrected,Z,he,pairs]

lemma q_commute (F : Family ι (Mat α)) (l : ℕ) (hm : m ≤ n) (i j : Fin 3) :
    Commute (Q F.S l m i) (F.S n j) := by
  rw [Q,Finset.sum_apply]
  refine Commute.sum_left _ _ _ fun x hx => ?_
  have he := F.separate x n ((mem_Ico.mp hx).2.trans_le hm) i j
  rw [Ring.lie_def,sub_eq_zero] at he
  exact he

end Cartesian.Family
end Kpz.Yangian.Corrected

