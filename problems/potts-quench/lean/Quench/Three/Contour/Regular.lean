module

public import Quench.Three.Contour.Recurrence

/-!
# Regular points of the difference equation

A chart contains finitely many possible zeros, counted by the anchors
of linear factors. At any other point one can choose local logarithms
that sum to zero at every pair of reciprocal translates.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

namespace Factors

variable {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}

theorem root_mem (F : Factors U f) (hz : z ∈ U) (h : f z = 0) :
    z ∈ Set.range (fun i => (F.entry i).anchor) := by
  rw [← F.eq _ hz] at h
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp h
  refine ⟨i,?_⟩
  change (F.entry i).anchor = z
  generalize F.entry i = a at *
  cases a with
  | root a _ => exact (sub_eq_zero.mp hi).symm
  | unit u _ => exact (exp_ne_zero _ hi).elim

end Factors

namespace Recurrence.Chart

variable {ι : Type*} {R : Recurrence ι} (H : R.Chart) {z : ℂ}

def possible := ⋃ i,
  (Set.range fun k => ((H.F i).entry k).anchor) ∪
  (Set.range fun k => ((H.G i).entry k).anchor) ∪
  (Set.range fun k => ((H.F i).entry k).anchor + R.shift)

theorem possible_finite [Fintype ι] : H.possible.Finite :=
  Set.finite_iUnion fun _ => ((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)

def bad : Set ℂ := {z ∈ H.overlap | ¬R.Regular z}

theorem bad_finite [Fintype ι] : H.bad.Finite := by
  refine H.possible_finite.subset ?_
  rintro z ⟨hz,hn⟩
  by_contra hp
  apply hn
  intro i
  have h := fun h => hp (Set.mem_iUnion.mpr (Exists.intro i h))
  refine ⟨fun he => h (.inl (.inl ((H.F i).root_mem hz.1 he))),?_,
    fun he => h (.inl (.inr ((H.G i).root_mem hz.1 he)))⟩
  intro he
  obtain ⟨j,hj⟩ := (H.F i).root_mem hz.2 he
  exact h (.inr ⟨j, (eq_sub_iff_add_eq.mp hj)⟩)

theorem log_lifts (hz : z ∈ H.overlap) (hr : R.Regular z) :
    ∃ A P M : ι → ℂ → ℂ, (∀ i, BranchAt (R.field i) (A i) z) ∧
      (∀ i, BranchAt (R.plus i) (P i) z) ∧
      (∀ i, BranchAt (R.minus i) (M i) z) ∧
      ∀ w i, i ∉ R.active → P i w + M i w = 0 := by
  classical
  let A := fun i => (H.F i).logBranch z
  let M := fun i => (H.G i).logBranch z
  let P := fun i => if i ∈ R.active then fun w => (H.F i).logBranch (z-R.shift) (w-R.shift)
      else fun w => -M i w
  have hm (i : ι) : BranchAt (R.minus i) (M i) z :=
    (H.G i).logBranch_lifts H.rect.opens hz.1 (hr i).2.2
  refine ⟨A,P,M,fun i => (H.F i).logBranch_lifts H.rect.opens hz.1 (hr i).1,?_,hm,?_⟩
  · intro i
    unfold P
    split
    · exact ((H.F i).logBranch_lifts H.rect.opens hz.2 (hr i).2.1).comp
        (g := fun w => w-R.shift) (differentiableAt_id.sub_const _)
    next hi =>
      refine ⟨(hm i).diff.neg,?_⟩
      filter_upwards [H.open_overlap.mem_nhds hz,(hm i).lifts] with w hw he
      have hn : R.minus i w ≠ 0 := he ▸ exp_ne_zero _
      rw [exp_neg,he,← one_div,div_eq_iff hn,H.reciprocal w hw.1 hw.2 i hi]
  exact fun w i hi => by simp [P,hi]

theorem logs_exist [Fintype ι] (hz : z ∈ H.overlap) (hr : R.Regular z) :
    ∃ (A P M : ι → ℂ → ℂ), (∀ i, BranchAt (R.field i) (A i) z) ∧
      (∀ i, BranchAt (R.plus i) (P i) z) ∧
      (∀ i, BranchAt (R.minus i) (M i) z) ∧
      ∀ᶠ w in 𝓝 z, R.Logs w (fun i => A i w) (fun i => P i w) (fun i => M i w) := by
  obtain ⟨A,P,M,ha,hp,hm,hi⟩ := H.log_lifts hz hr
  refine ⟨A,P,M,ha,hp,hm,?_⟩
  filter_upwards [eventually_all.mpr fun i => (ha i).lifts,
    eventually_all.mpr fun i => (hp i).lifts,eventually_all.mpr fun i => (hm i).lifts]
    with w h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃,hi w⟩

end Recurrence.Chart

end Quench.Potts.Contour
end
