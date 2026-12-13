module

public import Squeezing.HomogeneousAnalytic

@[expose] public section

/-!
# Analytic transport of integer relations among complex eigenvalues
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

namespace Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (b : OrthonormalBasis ι ℂ (Space N))

def matrix (A : Op N) :=
  LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap

def entry (i j : ι) : Op N →L[ℝ] ℂ :=
  let L : Op N →ₗ[ℂ] ℂ :=
    { toFun := fun A => matrix b A i j
      map_add' := fun x y => by
        simp [matrix,LinearMap.toMatrix_apply]
      map_smul' := fun c x => by
        simp [matrix,LinearMap.toMatrix_apply] }
  (LinearMap.toContinuousLinearMap L).restrictScalars ℝ

theorem continuous_matrix_op : Continuous (matrix b) :=
  continuous_matrix fun i j => (entry b i j).continuous

theorem transform {A : Op N} {d : OrthonormalBasis ι ℂ (Space N)} {f : ι → ℂ}
    (hd : ∀ i, A (d i) = f i • d i) :
    matrix b A * b.toBasis.toMatrix d.toBasis =
      b.toBasis.toMatrix d.toBasis * Matrix.diagonal f := by
  rw [matrix,linearMap_toMatrix_mul_basis_toMatrix]
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.mul_diagonal,Module.Basis.toMatrix_apply]
  simp [hd,mul_comm]

def probe (n : ι → ℤ) (z : ℂ) (A : Op N) := (test n z (matrix b A)).det

theorem probe_eq (n : ι → ℤ) (z : ℂ) {A : Op N}
    {d : OrthonormalBasis ι ℂ (Space N)} {f : ι → ℂ}
    (hd : ∀ i, A (d i) = f i • d i) :
    probe b n z A = ∏ x : ι → ι, ((∑ i, (n i:ℂ)*f (x i))-z) :=
  test_det _ _ (Module.Basis.toMatrix_mul_toMatrix_flip d.toBasis b.toBasis) (transform b hd)

theorem continuous_probe (n : ι → ℤ) (z : ℂ) : Continuous (probe b n z) :=
  (continuous_test n z).comp (continuous_matrix_op b)

theorem analytic_probe (n : ι → ℤ) (z : ℂ) {A : ℝ → Op N} {s : Set ℝ}
    (ha : AnalyticOnNhd ℝ A s) : AnalyticOnNhd ℝ (fun t => probe b n z (A t)) s := by
  apply analytic_test
  intro i j t ht
  exact ((entry b i j).analyticAt _).comp (ha t ht)

theorem probe_vanishes (n : ι → ℤ) (z : ℂ) {A : Op N}
    {d : OrthonormalBasis ι ℂ (Space N)} {f : ι → ℂ}
    (hd : ∀ i, A (d i) = f i • d i) (he : ∑ i, (n i:ℂ)*f i = z) :
    probe b n z A = 0 := by
  rw [probe_eq _ _ _ hd]
  exact Finset.prod_eq_zero (Finset.mem_univ id) (sub_eq_zero.mpr he)

theorem probe_survives (n : ι → ℤ) (z : ℂ) {A : Op N}
    {d : OrthonormalBasis ι ℂ (Space N)} {f : ι → ℂ}
    (hd : ∀ i, A (d i) = f i • d i) (he : ∀ x : ι → ι, ∑ i, (n i:ℂ)*f (x i) ≠ z) :
    probe b n z A ≠ 0 := by
  rw [probe_eq _ _ _ hd]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (he i))

/-- No analytic labelling of the eigenvalues is needed, even at the endpoint. -/
theorem transport {s : Set ℝ} {A : ℝ → Op N} {G : Op N}
    (hs : IsPreconnected s) (ha : AnalyticOnNhd ℝ A s) (hg : G ∈ closure (A '' s))
    (n : ι → ℤ) (z : ℂ) (hn : probe b n z G ≠ 0) :
    ∀ᶠ x in cocountable, x ∈ s → probe b n z (A x) ≠ 0 := by
  refine generic_nonzero (analytic_probe b n z ha) hs ?_
  by_contra! h
  apply hn
  have ho : IsClosed {B | probe b n z B = 0} :=
    isClosed_eq (continuous_probe b n z) continuous_const
  have hc : A '' s ⊆ {B | probe b n z B = 0} := by
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht
  exact closure_minimal hc ho hg

end Relations

end Squeezing.Homogeneous
