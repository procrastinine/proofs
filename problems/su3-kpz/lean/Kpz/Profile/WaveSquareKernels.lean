module

public import Kpz.Profile.WaveSquareParseval

/-!
# Continuous kernels as Hilbert–Schmidt operators

The column construction is a contraction for the uniform norm on
continuous kernels. A matrix-element representation in the Fourier
basis then identifies the operator on the entire circle space.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma ext_matrix {A B : Op Space}
    (h : ∀ i j : ℤ, ⟪basis i,A (basis j)⟫_ℂ = ⟪basis i,B (basis j)⟫_ℂ) : A = B := by
  apply ext_basis
  intro j
  apply basis.repr.injective
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h]

namespace Kernels

variable (c d : Kernels)

lemma column_add (j : ℤ) : column (c+d) j = column c j + column d j := by
  have hi (g : Kernels) (x : Point) : Integrable (fun y => g (x,y) * mode j y) law :=
    (((g.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (fourier j).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext x
  simp only [column,ContinuousMap.coe_mk,ContinuousMap.add_apply,add_mul]
  exact integral_add (hi c x) (hi d x)

lemma column_smul (z : ℂ) (j : ℤ) : column (z • c) j = z • column c j := by
  ext x
  simp only [column,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,
    integral_const_mul]

lemma bound : ‖columns c‖ ≤ ‖c‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq]
  have small {g : Point → ℝ} (hg : ∀ x, 0 ≤ g x) (he : ∀ x, g x ≤ ‖c‖^2) :
      (∫ x, g x ∂law) ≤ ‖c‖^2 := by
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall hg)
      (integrable_const (‖c‖^2)) (Filter.Eventually.of_forall he)).trans_eq
        (by simp)
  exact small (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun x => small (fun _ => sq_nonneg _) (fun y =>
      pow_le_pow_left₀ (norm_nonneg _) (c.norm_coe_le_norm (x,y)) 2))

def lift : Kernels →L[ℂ] Columns := by
  let A : Kernels →ₗ[ℂ] Columns :=
    { toFun := columns
      map_add' := fun c d => by
        apply lp.ext
        funext j
        change ContinuousMap.toLp 2 law ℂ (column (c+d) j) = _
        rw [column_add,map_add]
        rfl
      map_smul' := fun z c => by
        apply lp.ext
        funext j
        change ContinuousMap.toLp 2 law ℂ (column (z • c) j) = _
        rw [column_smul,map_smul]
        rfl }
  exact A.mkContinuous 1 fun c => by rw [one_mul]; exact bound c

lemma lift_apply : lift c = columns c := rfl

lemma lift_matrix (i j : ℤ) : ⟪basis i,ideal.op (lift c) (basis j)⟫_ℂ = entry c i j :=
  matrix c i j

lemma lift_norm : ‖lift c‖^2 = ∫ x, ∫ y, ‖c (x,y)‖^2 ∂law ∂law := norm_sq c

end Kernels

theorem Regular.operator {K : Op Space} {m : ℂ × ℂ → ℂ} {c : Point × Point → ℂ}
    (h : Regular K m c) : ideal.op (Kernels.lift ⟨c,h.continuous⟩) = K := by
  apply ext_matrix
  intro i j
  rw [Kernels.lift_matrix,h.matrix]
  rfl

end Kpz.Profile.UniformColour.Certificate.Square.Circle
