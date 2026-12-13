import Kpz.Profile.CoherentFrame

/-!
# Tensor products of coherent resolutions

Different rows can have different auxiliary dimensions. On the register of
their joint basis labels the matrix product, adjoint and trace factorize,
so independent choices of the coherent states resolve the normalized trace.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset MeasureTheory Kpz.Lax Kpz.CurrentBound Kpz.Rows.Gate

namespace Kpz.Profile

section Tensor

variable {α : Type} [Fintype α] [DecidableEq α] {I : α → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Product in independent, possibly different bases. -/
def tensorMatrix (A : ∀ i, Matrix (I i) (I i) ℂ) : Matrix (∀ i, I i) (∀ i, I i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

lemma tensorMatrix_eq_tpv {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    tensorMatrix (I := fun _ => Fin d) A = tpv A := rfl

lemma tensorMatrix_mul (A B : ∀ i, Matrix (I i) (I i) ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i => A i * B i) := by
  ext x y
  simp only [tensorMatrix, of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm

lemma tensorMatrix_one :
    tensorMatrix (I := I) (fun i => (1 : Matrix (I i) (I i) ℂ)) = 1 := by
  ext x y
  simp only [tensorMatrix, of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma tensorMatrix_adjoint (A : ∀ i, Matrix (I i) (I i) ℂ) :
    (tensorMatrix A)ᴴ = tensorMatrix (fun i => (A i)ᴴ) := by
  ext x y
  simp [tensorMatrix, conjTranspose_apply, star_prod]

lemma trace_tensorMatrix (A : ∀ i, Matrix (I i) (I i) ℂ) :
    trace (tensorMatrix A) = ∏ i, trace (A i) := by
  simp only [trace, diag_apply, tensorMatrix, of_apply]
  rw [Fintype.prod_sum]

lemma tauA_tensorMatrix (A : ∀ i, Matrix (I i) (I i) ℂ) :
    tauA (tensorMatrix A) = ∏ i, tauA (A i) := by
  simp only [tauA, trace_tensorMatrix, Fintype.card_pi, Nat.cast_prod, prod_mul_distrib,
    prod_inv_distrib]

end Tensor

namespace Coherent

variable {ι X : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

lemma resolve_entry (C : Coherent ι X μ) (x y : ι) :
    (∫ p, C.proj p x y ∂μ) = (Fintype.card ι : ℂ)⁻¹ * (1 : Matrix ι ι ℂ) x y := by
  have h := C.resolve (Matrix.single y x 1)
  simp only [tauA, trace_mul_single, MulOpposite.op_one, one_smul] at h
  have g := Matrix.trace_mul_single (1 : Matrix ι ι ℂ) y x 1
  rw [Matrix.one_mul, MulOpposite.op_one, one_smul] at g
  exact h.trans (congrArg (_ * ·) g)

lemma resolve_of_entries [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    (P : X → Matrix ι ι ℂ) (hc : Continuous P)
    (hp : ∀ x y, (∫ p, P p x y ∂μ) = (Fintype.card ι : ℂ)⁻¹ * (1 : Matrix ι ι ℂ) x y)
    (A : Matrix ι ι ℂ) :
    (∫ p, trace (P p * A) ∂μ) = tauA A := by
  have hi (x y : ι) : Integrable (fun p => P p x y * A y x) μ := by
    apply integrable_cont
    fun_prop
  simp only [trace, diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y), integral_mul_const, hp, mul_assoc,
    ← Finset.mul_sum]
  change (Fintype.card ι : ℂ)⁻¹ * trace ((1 : Matrix ι ι ℂ) * A) = tauA A
  rw [Matrix.one_mul, tauA]

variable {α : Type} [Fintype α] [DecidableEq α] {I : α → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [CompactSpace X] [OpensMeasurableSpace X]
  {ν : α → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  [OpensMeasurableSpace (α → X)]

lemma tensor_cont (C : ∀ i, Coherent (I i) X (ν i)) :
    Continuous fun p : α → X => tensorMatrix fun i => (C i).proj (p i) := by
  refine continuous_matrix fun x y => continuous_finsetProd _ fun i _ => ?_
  exact (continuous_apply (y i)).comp ((continuous_apply (x i)).comp
    ((C i).cont.comp (continuous_apply i)))

/-- Independent coherent states give a coherent resolution for the entire register. -/
def tensor (C : ∀ i, Coherent (I i) X (ν i)) :
    Coherent (∀ i, I i) (α → X) (Measure.pi ν) where
  proj p := tensorMatrix fun i => (C i).proj (p i)
  cont := tensor_cont C
  herm p := by simp only [tensorMatrix_adjoint, herm]
  idem p := by simp only [tensorMatrix_mul, idem]
  tr p := by simp [trace_tensorMatrix, tr]
  resolve := by
    apply resolve_of_entries _ (tensor_cont C)
    intro x y
    change (∫ p : α → X, ∏ i, (C i).proj (p i) (x i) (y i) ∂Measure.pi ν) = _
    rw [integral_fintype_prod_eq_prod (fun i p => (C i).proj p (x i) (y i))]
    simp only [resolve_entry, prod_mul_distrib, prod_inv_distrib, Fintype.card_pi, Nat.cast_prod]
    rw [← tensorMatrix_one (I := I)]
    rfl

end Coherent

end Kpz.Profile
