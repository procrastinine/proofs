import Kpz.Profile.CoherentIntertwine

/-!
# Propagating coherent vector errors through finite products

A scalar approximation for a matrix element and its adjoint is enough
to control a two-factor product. Only a uniform bound for left
multiplication is needed. The two operators need not commute.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Simultaneous ket and bra estimates on a coherent line P. -/
structure ApproxEntry (P A : Matrix ι ι ℂ) (a : ℂ) (ε : ℝ) : Prop where
  ket : hn (A * P - a • P) ≤ ε
  bra : hn (Aᴴ * P - conj a • P) ≤ ε

/-- A bound on a matrix element acting on arbitrary auxiliary vectors,
on its adjoint and on its classical counterpart. -/
structure EntryBound (A : Matrix ι ι ℂ) (a : ℂ) (M : ℝ) : Prop where
  direct : ∀ D, hn (A * D) ≤ M * hn D
  adjoint : ∀ D, hn (Aᴴ * D) ≤ M * hn D
  scalar : ‖a‖ ≤ M

variable {P A B : Matrix ι ι ℂ} {a b : ℂ} {ε η M : ℝ}

namespace ApproxEntry

lemma mono (h : ApproxEntry P A a ε) (he : ε ≤ η) : ApproxEntry P A a η :=
  ⟨h.ket.trans he, h.bra.trans he⟩

lemma scalar (P : Matrix ι ι ℂ) (a : ℂ) : ApproxEntry P (a • (1 : Matrix ι ι ℂ)) a 0 := by
  constructor <;> simp [hn]

lemma add (hA : ApproxEntry P A a ε) (hB : ApproxEntry P B b η) :
    ApproxEntry P (A + B) (a + b) (ε + η) := by
  constructor
  · rw [Matrix.add_mul, add_smul, add_sub_add_comm]
    exact (hn_add_le _ _).trans (add_le_add hA.ket hB.ket)
  rw [conjTranspose_add, map_add, Matrix.add_mul, add_smul, add_sub_add_comm]
  exact (hn_add_le _ _).trans (add_le_add hA.bra hB.bra)

lemma smul (c : ℂ) (hA : ApproxEntry P A a ε) :
    ApproxEntry P (c • A) (c * a) (‖c‖ * ε) := by
  constructor
  · rw [Matrix.smul_mul, ← smul_smul, ← smul_sub, hn_smul]
    exact mul_le_mul_of_nonneg_left hA.ket (norm_nonneg _)
  rw [conjTranspose_smul, Complex.star_def, map_mul, Matrix.smul_mul, ← smul_smul,
    ← smul_sub, hn_smul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left hA.bra (norm_nonneg _)

lemma sum {β : Type} {A : β → Matrix ι ι ℂ} {a : β → ℂ} {ε : β → ℝ} (S : Finset β)
    (h : ∀ i ∈ S, ApproxEntry P (A i) (a i) (ε i)) :
    ApproxEntry P (∑ i ∈ S, A i) (∑ i ∈ S, a i) (∑ i ∈ S, ε i) := by
  constructor
  · rw [Finset.sum_mul, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact (hn_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).ket)
  rw [conjTranspose_sum, map_sum, Finset.sum_mul, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact (hn_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).bra)

private lemma product_error (hA : hn (A * P - a • P) ≤ ε) (hB : hn (B * P - b • P) ≤ ε)
    (h : ∀ D, hn (A * D) ≤ M * hn D) (hb : ‖b‖ ≤ M) :
    hn (A * B * P - (a * b) • P) ≤ 2 * M * ε := by
  have he : A * B * P - (a * b) • P =
      A * (B * P - b • P) + b • (A * P - a • P) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, mul_comm b a,
      Matrix.mul_assoc]
    abel
  have hm := (norm_nonneg _).trans hb
  rw [he]
  refine (hn_add_le _ _).trans ?_
  rw [hn_smul, two_mul, add_mul]
  exact add_le_add ((h _).trans (mul_le_mul_of_nonneg_left hB hm))
    (mul_le_mul hb hA (hn_nonneg _) hm)

lemma mul (hA : ApproxEntry P A a ε) (hB : ApproxEntry P B b ε)
    (h₁ : EntryBound A a M) (h₂ : EntryBound B b M) :
    ApproxEntry P (A * B) (a * b) (2 * M * ε) := by
  refine ⟨product_error hA.ket hB.ket h₁.direct h₂.scalar, ?_⟩
  rw [conjTranspose_mul, map_mul, mul_comm (conj a)]
  exact product_error hB.bra hA.bra h₂.adjoint ((Complex.norm_conj _).trans_le h₁.scalar)

end ApproxEntry

namespace EntryBound

lemma mono (h : EntryBound A a ε) (he : ε ≤ η) : EntryBound A a η :=
  ⟨fun D => (h.direct D).trans (mul_le_mul_of_nonneg_right he (hn_nonneg _)),
   fun D => (h.adjoint D).trans (mul_le_mul_of_nonneg_right he (hn_nonneg _)), h.scalar.trans he⟩

lemma identity (a : ℂ) : EntryBound (a • (1 : Matrix ι ι ℂ)) a ‖a‖ := by
  constructor
  · intro D
    rw [Matrix.smul_mul, Matrix.one_mul, hn_smul]
  · intro D
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Matrix.smul_mul,
      Matrix.one_mul, hn_smul, Complex.norm_conj]
  exact le_rfl

lemma add (hA : EntryBound A a ε) (hB : EntryBound B b η) :
    EntryBound (A + B) (a + b) (ε + η) := by
  constructor
  · intro D
    rw [Matrix.add_mul, add_mul]
    exact (hn_add_le _ _).trans (add_le_add (hA.direct D) (hB.direct D))
  · intro D
    rw [conjTranspose_add, Matrix.add_mul, add_mul]
    exact (hn_add_le _ _).trans (add_le_add (hA.adjoint D) (hB.adjoint D))
  exact (norm_add_le _ _).trans (add_le_add hA.scalar hB.scalar)

lemma smul (c : ℂ) (hA : EntryBound A a ε) : EntryBound (c • A) (c * a) (‖c‖ * ε) := by
  constructor
  · intro D
    rw [Matrix.smul_mul, hn_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.direct _) (norm_nonneg _)
  · intro D
    rw [conjTranspose_smul, Complex.star_def, Matrix.smul_mul, hn_smul, Complex.norm_conj,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.adjoint _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hA.scalar (norm_nonneg _)

end EntryBound

variable [Nonempty ι] {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (C : Coherent ι X μ)

lemma Coherent.error_of_ae {a : X → ℂ}
    (h : ∀ᵐ x ∂μ, hn (A * C.proj x - a x • C.proj x) ^ 2 ≤ ε) :
    C.errorSq A a ≤ ε := by
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const ε) h) ?_
  simp

lemma Coherent.error_approx {a : X → ℂ}
    (h : ∀ᵐ x ∂μ, ApproxEntry (C.proj x) A (a x) ε) :
    C.errorSq A a ≤ ε ^ 2 := by
  apply C.error_of_ae
  filter_upwards [h] with x hx
  exact pow_le_pow_left₀ (hn_nonneg _) hx.ket _

end Kpz.Profile
