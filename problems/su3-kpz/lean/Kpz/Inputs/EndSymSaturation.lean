import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Module

noncomputable section
open Module
open scoped DirectSum

namespace Kpz.Inputs

/-- Sharp lower bounds for distinct eigenspaces exhaust a finite-dimensional operator. -/
theorem eigenspaces_of_finrank_sum {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [Fintype ι] (T : Module.End K M) (e : ι → K)
    (he : Function.Injective e) (s : ι → ℕ)
    (lower : ∀ i, s i ≤ finrank K (T.eigenspace (e i)))
    (total : ∑ i, s i = finrank K M) :
    (⨆ i, T.eigenspace (e i)) = ⊤ ∧ ∀ i, finrank K (T.eigenspace (e i)) = s i := by
  classical
  let E (i : ι) := T.eigenspace (e i)
  have ind : iSupIndep E := T.eigenspaces_iSupIndep.comp he
  have inj : Function.Injective (DirectSum.coeLinearMap E) := ind.dfinsupp_lsum_injective
  have rank : finrank K (⨆ i, E i : Submodule K M) = ∑ i, finrank K (E i) := by
    rw [← DirectSum.range_coeLinearMap, LinearMap.finrank_range_of_inj inj]
    exact finrank_directSum K (fun i => ↥(E i))
  have bound : ∑ i, finrank K (E i) ≤ finrank K M := by
    rw [← rank]; exact Submodule.finrank_le _
  have same : ∑ i, s i = ∑ i, finrank K (E i) :=
    (Finset.sum_le_sum fun i _ => lower i).antisymm (total ▸ bound)
  refine ⟨Submodule.eq_top_of_finrank_eq (rank.trans (same.symm.trans total)), ?_⟩
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ => lower i).mp same i (Finset.mem_univ _)).symm

end Kpz.Inputs
