import Kpz.Profile.ScatterExtremal
import Kpz.Profile.ScatterRecover

/-!
# Adjoint closure and independent cyclicity

The adjoint of the constant coefficient is a polynomial in the two
coefficients, since each Hermitian factor has scalar square. Also,
the first projection of the paired cyclic span is stable under the
entries of the first monodromy matrix. At unequal real rapidities
this implies stability under each auxiliary action separately.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {x : ℝ} {a b : ℂ}

/-- Subtract the imaginary rapidity shift on the first factor. -/
def shiftSpin (X : Matrix d d (Matrix ι ι ℂ)) (x : ℝ) :=
  X - (Complex.I * (x : ℂ)) • 1

lemma adjoint_shift (hX : Xᴴ = X) (x : ℝ) :
    (shiftSpin X x)ᴴ = X + (Complex.I * (x : ℂ)) • 1 := by
  simp [shiftSpin, conjTranspose_smul, hX]

lemma adjoint_product (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hXX : X * X = a • 1) (hYY : Y * Y = b • 1) (x : ℝ) :
    (shiftSpin X x * Y)ᴴ =
      (X + Y) * (X + Y) - (a + b) • 1 - shiftSpin X x * Y := by
  rw [conjTranspose_mul, hY, adjoint_shift hX, shiftSpin]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, hXX, hYY, add_smul]
  abel

lemma adjoint_reversed (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hXX : X * X = a • 1) (hYY : Y * Y = b • 1) (x : ℝ) :
    (Y * shiftSpin X x)ᴴ =
      (X + Y) * (X + Y) - (a + b) • 1 - Y * shiftSpin X x := by
  rw [conjTranspose_mul, hY, adjoint_shift hX, shiftSpin]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, hXX, hYY, add_smul]
  abel

lemma adjoint_entries {R : RelationSpace ι}
    (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hXX : X * X = a • 1) (hYY : Y * Y = b • 1)
    (hs : RelatesBlocks R (shiftSpin X x + Y) (Y + shiftSpin X x))
    (hc : RelatesBlocks R (shiftSpin X x * Y) (Y * shiftSpin X x)) :
    ∀ l : Letter d, Related R ((pencil (shiftSpin X x) Y).entry l)ᴴ
      ((pencil Y (shiftSpin X x)).entry l)ᴴ := by
  rw [add_comm Y] at hs
  have h := hs.add (RelatesBlocks.one.smul (Complex.I * (x : ℂ)))
  rw [shiftSpin, sub_add_eq_add_sub, sub_add_cancel] at h
  rintro ⟨m, i, j⟩
  cases m
  · have he : RelatesBlocks R (shiftSpin X x + Y)ᴴ (Y + shiftSpin X x)ᴴ := by
      rw [add_comm Y, conjTranspose_add, hY, adjoint_shift hX, add_right_comm]
      exact h.add (RelatesBlocks.one.smul _)
    exact he j i
  have he : RelatesBlocks R (shiftSpin X x * Y)ᴴ (Y * shiftSpin X x)ᴴ := by
    rw [adjoint_product hX hY hXX hYY, adjoint_reversed hX hY hXX hYY]
    exact ((h.mul h).sub (RelatesBlocks.one.smul _)).sub hc
  exact he j i

def domain (R : RelationSpace ι) := R.map (LinearMap.fst ℂ (ι → ℂ) (ι → ℂ))

lemma mem_domain {R : RelationSpace ι} {v : ι → ℂ} :
    v ∈ domain R ↔ ∃ w, (v, w) ∈ R := by
  constructor
  · rintro ⟨⟨y, w⟩, hw, he⟩
    change y = v at he
    exact ⟨w, he ▸ hw⟩
  rintro ⟨w, hw⟩
  exact ⟨(v, w), hw, rfl⟩

lemma RelatesBlocks.stable {R : RelationSpace ι} (h : RelatesBlocks R X Y) :
    Stable (domain R) X := by
  intro i j v hv
  obtain ⟨w, hw⟩ := mem_domain.mp hv
  exact mem_domain.mpr ⟨_, h i j (v, w) hw⟩

def JointCyclic (X Y : Matrix d d (Matrix ι ι ℂ)) (ξ : ι → ℂ) : Prop :=
  ∀ K : Submodule ℂ (ι → ℂ), ξ ∈ K → Stable K X → Stable K Y → ∀ v, v ∈ K

lemma paired_full {ξ : ι → ℂ} (hx : x ≠ 0) (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hYY : Y * Y = b • 1) (hcyc : JointCyclic X Y ξ) :
    FullDomain ((pencil (shiftSpin X x) Y).paired (pencil Y (shiftSpin X x)) ξ ξ) := by
  let P := pencil (shiftSpin X x) Y
  let Q := pencil Y (shiftSpin X x)
  have h₀ := mem_domain.mpr ⟨ξ, Pencil.paired_vector P Q ξ ξ⟩
  obtain ⟨ha, hb⟩ := recover_factors hx hX hY hYY
    (Pencil.paired_S P Q ξ ξ).stable (Pencil.paired_C P Q ξ ξ).stable
  exact fun v => mem_domain.mp (hcyc _ h₀ ha hb v)

end Kpz.Profile.Scatter
