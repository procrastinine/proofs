import Kpz.Profile.ScatterDenominator

/-!
# Common denominators under matrix multiplication and inclusion

Constant linear maps, including embeddings in larger tensor products,
preserve a numerator degree bound. The degrees add when multiplying
two matrix quotients.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {I : Set ℝ} {ε : ℝ} {m n : ℕ} {A B : ℝ → Matrix ι ι ℂ}

lemma MatrixBound.extend (h : MatrixBound m A)
    (e : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) : MatrixBound m (fun t => e (A t)) := by
  have he (t : ℝ) : e (A t) = ∑ i, ∑ j, (A t i j) • e (Matrix.single i j 1) := by
    simp_rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one, ← map_sum]
    exact congrArg e (matrix_eq_sum_single _)
  intro i j
  simp only [he, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact PolyBound.sum (F := fun x t => ∑ y, A t x y * e (Matrix.single x y 1) i j)
    fun x => PolyBound.sum (F := fun y t => A t x y * e (Matrix.single x y 1) i j)
      fun y => (h x y).mul_const _

lemma MatrixBound.trace (h : MatrixBound m A) : PolyBound m (fun t => Matrix.trace (A t)) :=
  PolyBound.sum (F := fun i t => A t i i) fun i => h i i

def MatrixRatio (I : Set ℝ) (ε : ℝ) (n : ℕ) (A : ℝ → Matrix ι ι ℂ) : Prop :=
  ∃ (D : ℝ → ℂ) (P : ℝ → Matrix ι ι ℂ), Denominator I ε n D ∧ MatrixBound n P ∧
    ∀ t ∈ I, P t = D t • A t

def LocalRatio (I : Set ℝ) (ε : ℝ) (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (D P : ℝ → ℂ), Denominator I ε n D ∧ PolyBound n P ∧ ∀ t ∈ I, P t = D t * f t

namespace MatrixRatio

lemma extend (h : MatrixRatio I ε m A) (e : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) :
    MatrixRatio I ε m (fun t => e (A t)) := by
  obtain ⟨D,P,hD,hP,he⟩ := h
  exact ⟨_,_,hD,hP.extend e,fun t ht => by simp only [he t ht,map_smul]⟩

lemma mul (h : MatrixRatio I ε m A) (g : MatrixRatio I ε n B) :
    MatrixRatio I ε (m+n) (fun t => A t * B t) := by
  obtain ⟨D,P,hD,hP,he⟩ := h
  obtain ⟨E,Q,hE,hQ,hf⟩ := g
  exact ⟨_,_,hD.mul hE,hP.mul hQ,fun t ht => by
    simp only [he t ht,hf t ht,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (D t) (E t)]⟩

lemma mul_right (h : MatrixRatio I ε m A) (C : Matrix ι ι ℂ) :
    MatrixRatio I ε m (fun t => A t * C) := by
  obtain ⟨D,P,hD,hP,he⟩ := h
  exact ⟨_,_,hD,hP.mul_right C,fun t ht => by simp only [he t ht,Matrix.smul_mul]⟩

lemma adjoint (h : MatrixRatio I ε m A) : MatrixRatio I ε m (fun t => (A t)ᴴ) := by
  obtain ⟨D,P,hD,hP,he⟩ := h
  exact ⟨_,_,hD.conjugate,hP.adjoint,fun t ht => by
    simp only [he t ht, Matrix.conjTranspose_smul, Complex.star_def]⟩

lemma trace (h : MatrixRatio I ε m A) (c : ℂ) :
    LocalRatio I ε m (fun t => c * Matrix.trace (A t)) := by
  obtain ⟨D,P,hD,hP,he⟩ := h
  exact ⟨_,_,hD,hP.trace.const_mul c,fun t ht => by
    simp only [he t ht, Matrix.trace_smul, smul_eq_mul, mul_left_comm]⟩

end MatrixRatio
end Kpz.Profile.Scatter
