module

public import Quench.Three.Contour.Choices

/-!
# Cancellation of the derivative of the invariant

The logarithms need be analytic only near one regular point. Summing
the dilogarithm derivatives yields the contributions of both translates.
The quadratic term cancels the unshifted part by graph symmetry.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

namespace Recurrence.Chart

variable {ι : Type*} [Fintype ι] {R : Recurrence ι} (H : R.Chart) {z : ℂ}

variable {A P M : ι → ℂ → ℂ}

omit [Fintype ι] in
theorem plus_branch (i : ι) (h : BranchAt (R.plus i) (P i) z) :
    BranchAt (R.field i) (fun w => P i (w+R.shift)) (z-R.shift) := by
  have hc : BranchAt (R.plus i) (P i) (z-R.shift+R.shift) := by simpa
  have he := hc.comp (g := fun w => w+R.shift) (z := z-R.shift)
    (differentiableAt_id.add_const _)
  simpa only [Function.comp_def,plus,add_sub_cancel_right] using he

omit [Fintype ι] in
theorem minus_branch (i : ι) (h : BranchAt (R.field i) (A i) z) :
    BranchAt (R.minus i) (fun w => A i (w+R.shift)) (z-R.shift) := by
  have hc : BranchAt (R.field i) (A i) (z-R.shift+R.shift) := by simpa
  exact hc.comp (g := fun w => w+R.shift) (z := z-R.shift)
    (differentiableAt_id.add_const _)

theorem shifted_deriv (hz : z ∈ H.overlap)
    (ha : ∀ i, BranchAt (R.field i) (A i) z)
    (hp : ∀ i, BranchAt (R.plus i) (P i) z) :
    HasLocalDeriv (fun w => H.action (w-R.shift) (fun i => P i w) (fun i => A i w))
      (R.graph.dot (fun i => P i z) (fun i => deriv (A i) z)) z := by
  have h := H.action_deriv hz.2 (A := fun i w => P i (w+R.shift))
    (B := fun i w => A i (w+R.shift))
    (fun i => plus_branch i (hp i)) (fun i => minus_branch i (ha i))
  have hd (i : ι) : deriv (fun w => A i (w+R.shift)) (z-R.shift) = deriv (A i) z := by
    have he : HasDerivAt (A i) (deriv (A i) z) (z-R.shift+R.shift) := by
      rw [sub_add_cancel]; exact (ha i).diff.hasDerivAt
    simpa only [Function.comp_def,mul_one] using
      (he.comp (z-R.shift) ((hasDerivAt_id' _).add_const R.shift)).deriv
  simp_rw [hd] at h
  simpa only [sub_add_cancel,mul_one] using
    h.comp (f := fun w => w-R.shift) (z := z) ((hasDerivAt_id' _).sub_const R.shift)

theorem terms_deriv (hz : z ∈ H.overlap)
    (ha : ∀ i, BranchAt (R.field i) (A i) z)
    (hp : ∀ i, BranchAt (R.plus i) (P i) z)
    (hm : ∀ i, BranchAt (R.minus i) (M i) z)
    (hi : ∀ i ∉ R.active, P i z + M i z = 0) :
    HasLocalDeriv (fun w => R.terms w (fun i => A i w) (fun i => P i w) (fun i => M i w))
      (R.graph.dot ((fun i => P i z) + (fun i => M i z)) (fun i => deriv (A i) z)) z := by
  have he : R.graph.dot ((fun i => P i z) + (fun i => M i z)) (fun i => deriv (A i) z) =
      ∑ i ∈ R.active, (P i z + M i z)*R.graph.around (fun j => deriv (A j) z) i := by
    simp only [Bonds.dot,Pi.add_apply]
    symm
    exact sum_subset (subset_univ _) fun i _ h => by rw [hi i h, zero_mul]
  rw [he]
  unfold terms
  refine HasLocalDeriv.sum fun i h => ?_
  have hb : BranchAt (fun w => 1-R.X i w) (fun w => P i w + M i w) z := by
    refine ((hp i).add (hm i)).congr ?_
    filter_upwards [H.open_overlap.mem_nhds hz] with w hw
    exact H.relation w hw.1 hw.2 i h
  have hh := J_deriv hb (R.graph.branch_around ha i)
  rw [R.graph.deriv_around (fun j => (ha j).diff)] at hh
  exact hh

theorem value_deriv (hz : z ∈ H.overlap)
    (ha : ∀ i, BranchAt (R.field i) (A i) z)
    (hp : ∀ i, BranchAt (R.plus i) (P i) z)
    (hm : ∀ i, BranchAt (R.minus i) (M i) z)
    (hi : ∀ i ∉ R.active, P i z + M i z = 0) :
    HasLocalDeriv (fun w => H.value w (fun i => A i w) (fun i => P i w) (fun i => M i w))
      0 z := by
  have h := H.terms_deriv hz ha hp hm hi
  have hq := R.graph.deriv_dot (fun i => (hm i).diff) (fun i => (ha i).diff)
  have hd := ((h.sub (HasLocalDeriv.of_deriv hq)).sub (H.shifted_deriv hz ha hp)).add
    (H.action_deriv hz.1 ha hm)
  rw [R.graph.dot_add_left,R.graph.dot_comm (fun i => deriv (M i) z)] at hd
  have h₀ {a b c : ℂ} : a+b-(c+b)-a+c = 0 := by ring
  rw [h₀] at hd
  exact hd

end Recurrence.Chart

end Quench.Potts.Contour
end
