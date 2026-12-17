import Kpz.YangianCorrected.SlotMoment

/-!
# Physical symmetries in the doublet product

The diagonal action is the physical generator plus one copy of
a doublet generator on each auxiliary factor. The same construction
includes symmetries that act trivially on the auxiliary space.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}

open Conjugation Finset
namespace Slots

variable {D : Type*} [Ring D] [Algebra ℂ D]
    {κ : B →ₗ[ℂ] D} {E : B} {R : Slots A B s}


def diagonal (R : Slots A B s) (X : Block A) (Y : A) :=
  ∑ i, R.put i X + R.physical Y

lemma transpose_put (R : Slots A B s) (X : Block A) {i k : Fin s} (hi : i ≠ k) (l : Fin s) :
    R.swap i k * R.put l X = R.put (Equiv.swap i k l) X * R.swap i k := by
  by_cases hl : l = i
  · subst l
    rw [Equiv.swap_apply_left,R.swap_put hi]
  by_cases hk : l = k
  · subst l
    rw [Equiv.swap_apply_right,R.put_swap hi]
  rw [Equiv.swap_apply_of_ne_of_ne hl hk]
  exact (swap_comm_of (slot_comm (R.commute i) (R.separate l i hl) X)
    (slot_comm (R.commute k) (R.separate l k hk) X)).eq

lemma symmetric (R : Slots A B s) (X : Block A) (Y : A)
    {i k : Fin s} (hi : i ≠ k) : Commute (R.swap i k) (R.diagonal X Y) := by
  refine Commute.add_right ?_ (swap_comm_of (R.commute i _) (R.commute k _))
  change _ * (∑ l, R.put l X) = (∑ l, R.put l X) * _
  simp only [mul_sum,sum_mul,R.transpose_put X hi]
  exact Equiv.sum_comp (Equiv.swap i k) (fun l => R.put l X * R.swap i k)

lemma Projects.stable (h : R.Projects E) (X : Block A) (Y : A) :
    E * (R.diagonal X Y * E) = R.diagonal X Y * E := by
  apply h.onto
  intro i k hi
  have hk : i ≠ k := by omega
  rw [← mul_assoc,(R.symmetric X Y hk).eq,mul_assoc,(h.ends i k hk).2]

lemma put_T (R : Slots A B s) (i : Fin s) (a : Axis) :
    R.put i (T a) = match a with
      | .e => (R.U i).E 0 1
      | .f => (R.U i).E 1 0
      | .h => (R.U i).E 0 0 - (R.U i).E 1 1 := by
  cases a
  · have he : (T .e : Block A) = Matrix.single 0 1 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [T]
    rw [he,put,slot_single]
  · have he : (T .f : Block A) = Matrix.single 1 0 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [T]
    rw [he,put,slot_single]
  · have he : (T .h : Block A) = Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [T]
    rw [he,map_sub,put,slot_single,slot_single]

lemma separate_T (R : Slots A B s) (X : Block A) {i k : Fin s}
    (hi : i ≠ k) (a : Axis) : Commute (R.put k (T a)) (R.put i X) := by
  have h (x y) : Commute (R.put i X) ((R.U k).E x y) :=
    slot_comm (R.commute k) (R.separate i k hi) X x y
  rw [R.put_T]
  cases a
  · exact (h 0 1).symm
  · exact (h 1 0).symm
  · exact ((h 0 0).sub_right (h 1 1)).symm

theorem conserved (R : Slots A B s) (hm : Solution q j M) (n : ℕ) (a : Axis) (i : Fin s) :
    Commute (R.diagonal (T a) (q a)) (R.put i (M n)) := by
  have hv : Commute (Fundamental.total q a) (M n) := sub_eq_zero.mp (hm.invariant n a)
  have hc := hv.map (R.put i)
  rw [Fundamental.total,Pi.add_apply,map_add,lift,show R.put i (scalar (q a)) =
    R.physical (q a) from slot_scalar _] at hc
  rw [diagonal,← add_sum_erase _ _ (mem_univ i),add_right_comm]
  exact hc.add_left (Commute.sum_left _ _ _
    (fun k hk => R.separate_T _ (mem_erase.mp hk).1.symm a))

end Slots
end Kpz.Yangian.Corrected.Symmetric
