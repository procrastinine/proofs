module

public import Squeezing.HomogeneousTensor
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Preservation of a nonzero determinant along an analytic curve
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

namespace Relations

theorem generic_nonzero {s : Set ℝ} {f : ℝ → ℂ}
    (ha : AnalyticOnNhd ℝ f s) (hs : IsPreconnected s) (h : ∃ x ∈ s, f x ≠ 0) :
    ∀ᶠ x in cocountable, x ∈ s → f x ≠ 0 := by
  rw [eventually_iff,mem_cocountable]
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_forall,not_not] at hx
  by_contra hh
  have hz : ∃ᶠ y in 𝓝[≠] x, f y = 0 := by
    rw [frequently_iff_neBot]
    refine ⟨fun h' => hh (bot_unique ?_)⟩
    rw [← h']
    apply inf_le_inf_left
    apply principal_mono.mpr
    simp [Set.subset_def]
  obtain ⟨y,hy,hn⟩ := h
  exact hn (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hs hx.1 hz hy)

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem analytic_det {A : ℝ → Matrix σ σ ℂ} {t : ℝ}
    (h : ∀ x y, AnalyticAt ℝ (fun u => A u x y) t) :
    AnalyticAt ℝ (fun u => (A u).det) t := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro p _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => h _ _)

theorem analytic_test (n : ι → ℤ) (z : ℂ) {A : ℝ → Matrix σ σ ℂ} {s : Set ℝ}
    (h : ∀ x y, AnalyticOnNhd ℝ (fun u => A u x y) s) :
    AnalyticOnNhd ℝ (fun u => (test n z (A u)).det) s := by
  intro t ht
  apply analytic_det
  intro x y
  simp only [test,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine AnalyticAt.sub ?_ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  refine analyticAt_const.mul ?_
  simp only [single,tensor,Matrix.of_apply]
  apply Finset.analyticAt_fun_prod
  intro j _
  by_cases e : i = j
  · simp only [ite_eq_left e]
    exact h _ _ _ ht
  simp only [ite_eq_right e]
  exact analyticAt_const

theorem continuous_test (n : ι → ℤ) (z : ℂ) :
    Continuous (fun A : Matrix σ σ ℂ => (test n z A).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro x y
  simp only [test,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Continuous.sub ?_ continuous_const
  apply continuous_finsetSum
  intro i _
  refine continuous_const.mul ?_
  simp only [single,tensor,Matrix.of_apply]
  apply continuous_finsetProd
  intro j _
  by_cases e : i = j
  · simp only [ite_eq_left e]
    fun_prop
  simp only [ite_eq_right e]
  exact continuous_const

end Relations

end Squeezing.Homogeneous
