module

public import Quench.Potts.Columns.FieldRatio

/-!
# Extending the imaginary-time circumference of a marked trace
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial.Field

open Heat Matrix
open scoped Classical
variable {C : Type*} [Fintype C] [DecidableEq C] {n m L j : ℕ}
    {β t s : ℝ}
local notation "X" => (Fin n → C)

theorem extend_matrix {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (hM : Mᵀ = M) {D : ℝ} (hD : 1 ≤ D)
    (h : trace (NormedSpace.exp ((j:ℝ) • M)) ≤ D) (hj : j ≤ n) (hn : n ≤ L * j) :
    trace (NormedSpace.exp ((n:ℝ) • M)) ≤ D ^ (L+1) := by
  have he (k : ℕ) : NormedSpace.exp ((k:ℝ) • M) = NormedSpace.exp M ^ k := by
    rw [Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul]
  have hg : Gram (NormedSpace.exp M) := by
    refine ⟨I,inferInstance,NormedSpace.exp ((1/2:ℝ) • M),?_⟩
    rw [← Matrix.exp_transpose,transpose_smul,hM,← Matrix.exp_add_of_commute _ _
      (Commute.refl _),← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  rw [he] at h ⊢
  exact hg.extend_trace hD h hj hn

variable [Nonempty C]

def density (β s : ℝ) (i : Fin n) (f : C → ℝ) :=
  β • ((n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n)) + s • Twist.site i f

theorem density_symm (β s : ℝ) (i : Fin n) (f : C → ℝ) :
    (density β s i f)ᵀ = density β s i f := by
  have hh := G_transpose (C := C) (finRotate n)
  rw [G,transpose_sub,transpose_smul,transpose_one] at hh
  have he : (H (C := C) (finRotate n))ᵀ = H (finRotate n) := sub_right_inj.mp hh
  rw [density,transpose_add,transpose_smul,transpose_sub,transpose_smul,transpose_one,he,
    transpose_smul, Twist.site]
  congr 2
  ext a b
  by_cases h : a=b <;> simp [h,Ne.symm]

theorem extend {D : ℝ} (hD : 1 ≤ D) (i : Fin n) (f : C → ℝ)
    (h : Z (j*β) (j*s) i f ≤ D) (hj : j ≤ m) (hm : m ≤ L * j) :
    Z (m*β) (m*s) i f ≤ D ^ (L+1) := by
  have he (k : ℕ) :
      Z (k*β) (k*s) i f = trace (NormedSpace.exp ((k:ℝ) • density β s i f)) := by
    rw [Z,density,smul_add,smul_smul,smul_smul]
  rw [he] at h ⊢
  exact extend_matrix _ (density_symm β s i f) hD h hj hm

end Quench.Potts.Spatial.Field
end
