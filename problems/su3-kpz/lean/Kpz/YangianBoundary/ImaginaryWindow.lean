import Kpz.YangianBoundary.OneChange
import Kpz.YangianEnergy.Canonical

/-!
# Locality in imaginary time for an inhomogeneous interaction

Remove the terms near the support of the observable. It is then fixed
by imaginary time evolution. The two relative weights that restore the
interaction can each be approximated in operator norm on a larger interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState.FiniteRange

variable {d n w r p a b t : ℕ} [NeZero d] {K v : ℝ}
    {A B : Fin n → Obs d n} {X Y : Obs d n}

theorem isolate (hA : FiniteRange A w K) (ha : After (p-r) Y) (hb : Before (p+r) Y) :
    ∃ B : Fin n → Obs d n, FiniteRange B (w+r) K ∧
      Agree p (w+r) A B ∧ Commute (∑ i, B i) Y := by
  let P := fun i => i ∉ box n p (w+r)
  refine ⟨retain A P,(hA.restrict P).widen (by omega) le_rfl,
    fun i hi => by rw [retain,ite_eq_left (show P i from hi)],?_⟩
  refine Commute.sum_left _ _ _ fun i _ => ?_
  unfold retain
  split
  · rename_i hi
    unfold P at hi
    rw [mem_box] at hi
    by_cases hl : i.val+1 ≤ p-r
    · exact commute_separate ((hA.before i).weaken hl) ha
    exact (commute_separate hb ((hA.after i).weaken (by omega))).symm
  · exact Commute.zero_left _

def patchTime (w p : ℕ) (A B : Fin n → Obs d n) (v : ℝ) (Y : Obs d n) (t : ℕ) :=
  restore w p A B (-v) t * Y * restore w p B A (-v) t

variable (hA : FiniteRange A w K) (hB : FiniteRange B w K)
    (he : Agree p w A B) (hv : |v| ≤ 1) (hp : p ≤ n)

omit [NeZero d] in
include hA hB hp in
theorem patch_after (ha : After p Y) (v : ℝ) (t : ℕ) :
    After (p-t) (patchTime w p A B v Y t) :=
  (((restore_local hA hB hp _ t).1.mul (ha.weaken (Nat.sub_le ..))).mul
    (restore_local hB hA hp _ t).1)

omit [NeZero d] in
include hA hB hp in
theorem patch_before (hb : Before p Y) (v : ℝ) (t : ℕ) :
    Before (p+t) (patchTime w p A B v Y t) :=
  (((restore_local hA hB hp _ t).2.mul (hb.weaken (Nat.le_add_right ..))).mul
    (restore_local hB hA hp _ t).2)

include hA hB he hv in
theorem patch_bound (Y : Obs d n) (t : ℕ) :
    ‖patchTime w p A B v Y t‖ ≤ limitCost w K * ‖Y‖ * limitCost w K := by
  have hs : abs (-v) ≤ 1 := (abs_neg v).le.trans hv
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
      (relative_bound hA hB he hs (count w n t)) (norm_nonneg _)))
    (relative_bound hB hA he.symm hs (count w n t)) (norm_nonneg _)
    (mul_nonneg (zero_le_one.trans hA.large_cost) (norm_nonneg _)))

include hA hB he hp hv in
theorem patch_error (hc : Commute (∑ i, B i) Y) (t : ℕ) :
    ‖imaginary (∑ i, A i) v Y - patchTime w p A B v Y t‖ ≤
      2 * limitCost w K ^ 2 * ‖Y‖ * (1/2)^t := by
  let E := relative w p A B (-v) n
  let F := relative w p B A (-v) n
  let e := restore w p A B (-v) t
  let f := restore w p B A (-v) t
  let M := limitCost w K
  have hs : abs (-v) ≤ 1 := (abs_neg v).le.trans hv
  have hM : 0 ≤ M := zero_le_one.trans hA.large_cost
  have hE : ‖E‖ ≤ M := relative_bound hA hB he hs _
  have hf : ‖f‖ ≤ M := relative_bound hB hA he.symm hs _
  have heE : ‖E-e‖ ≤ M * (1/2)^t :=
    (norm_sub_rev ..).trans_le (restore_error hA hB he hs _)
  have hfF : ‖F-f‖ ≤ M * (1/2)^t :=
    (norm_sub_rev ..).trans_le (restore_error hB hA he.symm hs _)
  have h : imaginary (∑ i, A i) v Y = E * Y * F := by
    unfold E F
    rw [relative_full _ _ hA.positive hp,relative_full _ _ hA.positive hp,neg_neg,
      imaginary,Matrix.mul_assoc (weight _ (-v)) (weight _ v),
      (commute_weight _ _ hc).eq]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (weight _ v) (weight _ (-v)),
      weight_mul_neg,Matrix.one_mul]
  rw [h,show patchTime w p A B v Y t = e * Y * f from rfl,
    show E * Y * F - e * Y * f = E * Y * (F-f) + (E-e) * Y * f from by noncomm_ring]
  refine (norm_add_le ..).trans ?_
  calc
    _ ≤ (‖E‖*‖Y‖)*‖F-f‖ + (‖E-e‖*‖Y‖)*‖f‖ :=
      add_le_add ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..)
        (norm_nonneg _))) ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
        (norm_mul_le ..) (norm_nonneg _)))
    _ ≤ M * ‖Y‖ * (M * (1/2)^t) + (M * (1/2)^t) * ‖Y‖ * M := by gcongr
    _ = _ := by unfold M; ring

end Kpz.ThermalState.FiniteRange
