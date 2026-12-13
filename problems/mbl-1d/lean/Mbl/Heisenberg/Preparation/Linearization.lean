module

public import Mbl.Heisenberg.Preparation.Mesh

/-!
# A coordinate difference estimates the matrix variation throughout a cell
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {v x y z : Sample} {m : Mesh u r}
    (P : CoreProblem u I M J) (h : Size u r J)

lemma replace_axis (y : Sample) (b : ℝ) (p i : ℤ) :
    (y+b • axis p) i = if i=p then y i+b else y i := by
  by_cases hi : i=p <;> simp [axis,hi]

lemma Nearby.change_one (hd : Nearby u r J x y) (p : ℤ) :
    Nearby u r J x (y+(x p-y p) • axis p) := by
  intro i hi
  rw [replace_axis]
  by_cases he : i=p
  · subst i
    rw [ite_eq_left rfl,add_sub_cancel,sub_self,abs_zero]
    exact (abs_nonneg _).trans (hd _ hi)
  rw [ite_eq_right he]
  exact hd _ hi

lemma spread_except {S : Finset ℤ} {p : ℤ} (hp : p ∈ S) (x y : Sample) :
    spread S x (y+(x p-y p) • axis p) = spread (S.erase p) x y := by
  unfold spread
  rw [← sum_erase_add _ _ hp,replace_axis,ite_eq_left rfl,add_sub_cancel,sub_self,abs_zero,add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [replace_axis,ite_eq_right (mem_erase.mp hi).1]

include h

lemma V_near (hx : x ∈ P.domain) (hy : y ∈ P.domain) (hd : Nearby u r J x y) :
    ‖P.V x-P.V y‖ ≤ width u r := by
  have hp := width_pos h
  let a := width u r
  let d := a⁻¹ • (x-y)
  have he : y+a • d = x := by
    rw [show d = a⁻¹ • (x-y) from rfl,smul_inv_smul₀ hp.ne',add_sub_cancel]
  have hu : Unit J d := by
    intro z hz
    unfold d
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,abs_inv,abs_of_pos hp,inv_mul_eq_div]
    exact (div_le_one hp).mpr (hd _ hz)
  have hl : |a| ≤ u^(-150:ℤ) := (abs_of_pos hp).le.trans
    ((width_le h).trans ((increment_le h).trans (h.zle (by decide))))
  have ha := P.V_along_lip h hy hu hl (he.symm ▸ hx)
  rw [he,abs_of_pos hp] at ha
  exact ha.trans (mul_le_of_le_one_left hp.le (h.zunit (by decide)))

lemma generator_near (hx : x ∈ P.active) (hy : y ∈ P.active)
    (hd : Nearby u r J x y) (i : ↥I) :
    ‖P.generator r x i - P.generator r y i‖ ≤ increment u r := by
  have ha := P.V_near h (P.move_domain h hx (self_close h x) i)
    (P.move_domain h hy (self_close h y) i)
    (fun j hj => by rw [Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub];exact hd j hj)
  have hb := P.V_near h (P.active_subset hx) (P.active_subset hy) hd
  rw [generator,generator,add_sub_add_left_eq_sub,differ,differ,← smul_sub,sub_sub_sub_comm,
    norm_smul,norm_inv,complex_norm_real,abs_of_pos (increment_pos h),inv_mul_eq_div,
    div_le_iff₀ (increment_pos h)]
  refine (norm_sub_le _ _).trans ?_
  unfold increment
  rw [← zpow_add₀ h.pos.ne']
  exact h.add_le ha hb (by have := degree_large r; omega) (by have := degree_large r; omega)

lemma increment_domain (hy : y ∈ P.active) {b : ℝ} (hb : |b| ≤ width u r) (i : ℤ) :
    y + b • axis i ∈ P.domain :=
  P.near_domain hy (fun z hz =>
    (field_displacement (axis_unit J i) (show y+b • axis i = _ from rfl) z hz).trans
      (hb.trans ((width_le h).trans ((increment_le h).trans (h.zle (by decide))))))

lemma one_axis (hy : y ∈ P.active) {b : ℝ} (hb : |b| ≤ width u r) (i : ↥I) :
    ‖(P.matrix (y+b • axis i)-P.matrix y) - (b:ℂ) • P.generator r y i‖ ≤
      increment u r * |b| := by
  have hh := P.V_line_error h (P.active_subset hy) (axis_unit J i) (increment_pos h)
    ((increment_le h).trans (h.zle (by decide))) (hb.trans (width_le h))
    (P.move_domain h hy (self_close h y) i) (P.increment_domain h hy hb i)
  change ‖(fieldOp I (y+b • axis i)+P.V _-(fieldOp I y+P.V y)) - _‖ ≤ _
  rw [generator,smul_add,add_sub_add_comm,field_linear,add_sub_cancel_left,
    add_sub_add_left_eq_sub]
  exact hh

lemma linearization (hx : x ∈ P.active) (hy : y ∈ P.active) (hz : z ∈ P.active)
    (hd : Nearby u r J x y) (hd' : Nearby u r J y z) (i : ↥I) :
    ‖P.matrix x - P.matrix y - ((x i-y i:ℝ):ℂ) • P.generator r z i‖ ≤
      2 * spread ((I ∪ M).erase i.val) x y + 2 * increment u r * |x i-y i| := by
  let b := x i-y i
  let w := y+b • axis i
  have hb : |b| ≤ width u r := hd _ (P.left_subset i.property)
  have hw := P.increment_domain h hy hb i
  have hm := P.matrix_sum h hx hw
    (fun j hj => hd.change_one i j (P.subset hj))
  rw [spread_except (mem_union_left _ i.property) x y] at hm
  have ht := P.one_axis h hy hb i
  have hg : ‖(b:ℂ) • (P.generator r y i-P.generator r z i)‖ ≤ increment u r * |b| := by
    rw [norm_smul,complex_norm_real,mul_comm]
    exact mul_le_mul_of_nonneg_right (P.generator_near h hy hz hd' i) (abs_nonneg _)
  have he : P.matrix x - P.matrix y - (b:ℂ) • P.generator r z i =
      P.matrix x-P.matrix w + ((P.matrix w-P.matrix y - (b:ℂ) • P.generator r y i) +
      (b:ℂ) • (P.generator r y i-P.generator r z i)) := by
    rw [smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add hm ((norm_add_le _ _).trans ?_))
  rw [mul_assoc (2:ℝ) (increment u r),two_mul]
  exact add_le_add ht hg

end CoreProblem

end Rotation

end Mbl.Heisenberg
