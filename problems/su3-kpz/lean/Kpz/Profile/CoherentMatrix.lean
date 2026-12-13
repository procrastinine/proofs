import Kpz.Profile.CoherentSymbol
import Kpz.Profile.ScatterDisplacement

/-!
# Matrix-valued comparison from entrywise estimates

A matrix product requires one sum over its inner index. A gate test
then adds the squared errors over the two outer indices.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {P U : Matrix ι ι ℂ} {A H : Matrix d d (Matrix ι ι ℂ)} {a b : Matrix d d ℂ}
  {ε η M : ℝ}

/-- Simultaneous vector errors for all physical matrix entries. -/
def ApproxMatrix (P : Matrix ι ι ℂ) (A : Matrix d d (Matrix ι ι ℂ))
    (a : Matrix d d ℂ) (ε : ℝ) : Prop :=
  ∀ i j, ApproxEntry P (A i j) (a i j) ε

lemma ApproxMatrix.add (hA : ApproxMatrix P A a ε) (hH : ApproxMatrix P H b η) :
    ApproxMatrix P (A + H) (a + b) (ε + η) :=
  fun i j => (hA i j).add (hH i j)

lemma ApproxMatrix.mul (hA : ApproxMatrix P A a ε) (hH : ApproxMatrix P H b ε)
    (ha : ∀ i j, EntryBound (A i j) (a i j) M) (hb : ∀ i j, EntryBound (H i j) (b i j) M) :
    ApproxMatrix P (A * H) (a * b) ((Fintype.card d : ℝ) * (2 * M * ε)) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h := ApproxEntry.sum Finset.univ (A := fun k => A i k * H k j)
    (a := fun k => a i k * b k j) (ε := fun _ => 2 * M * ε)
    (fun k _ => (hA i k).mul (hH k j) (ha i k) (hb k j))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

lemma ApproxMatrix.adjoint (h : ApproxMatrix P A a ε) :
    ApproxMatrix P (Matrix.of fun i j => (A i j)ᴴ)
      (Matrix.of fun i j => conj (a i j)) ε := by
  intro i j
  simp only [Matrix.of_apply]
  exact ⟨(h i j).bra, by rw [conjTranspose_conjTranspose, starRingEnd_self_apply]; exact (h i j).ket⟩

variable [Nonempty ι] {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (C : Coherent ι X μ)

lemma Coherent.matrix_error_approx {a : X → Matrix d d ℂ}
    (h : ∀ᵐ x ∂μ, ApproxMatrix (C.proj x) A (a x) ε) :
    C.matrixError A a ≤ (Fintype.card d : ℝ) ^ 2 * ε ^ 2 := by
  calc
    _ ≤ ∑ _ : d, ∑ _ : d, ε ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => C.error_approx ?_
      filter_upwards [h] with x hx
      exact hx i j
    _ = _ := by simp [sq, mul_assoc]

/-- Sufficient conditions for a matrix test in the displacement estimate. -/
theorem Coherent.realizes_of_entries {a b : X → Matrix d d ℂ}
    (h : ∀ i j, U * A i j = H i j * U)
    (ha : ∀ᵐ x ∂μ, ApproxMatrix (C.proj x) A (a x) ε)
    (hb : ∀ᵐ y ∂μ, ApproxMatrix (C.proj y) H (b y) ε)
    (he : 2 * ((Fintype.card d : ℝ) ^ 2 * ε ^ 2) ≤ η) :
    C.realizes U a b η := by
  refine ⟨A, H, h, le_trans ?_ he⟩
  rw [two_mul]
  refine add_le_add (C.matrix_error_approx ha) (C.matrix_error_approx ?_)
  filter_upwards [hb] with y hy
  exact hy.adjoint

end Kpz.Profile
