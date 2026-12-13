import Kpz.Profile.CoherentCoupling
import Kpz.Profile.CoherentTrace

/-!
# An intertwining identity controls the coupling

Let `U A = H U`. The discrepancy of the two proposed symbols in the
coupling is bounded by the squared coherent errors for `A` on the input
and for `Hᴴ` on the output. This applies to each complex coefficient of
a product of Lax matrices and also to spectator registers.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Lax Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile.Coherent

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} (C : Coherent ι X μ)

lemma weight_sub_le (A H : Matrix ι ι ℂ) :
    weight (A - H) ≤ 2 * (weight A + weight H) := by
  have ht : hn (A - H) ≤ hn A + hn H := by
    rw [sub_eq_add_neg]
    simpa only [hn_neg] using hn_add_le A (-H)
  have h := pow_le_pow_left₀ (hn_nonneg _) ht 2
  have h' : hn (A - H) ^ 2 ≤ 2 * (hn A ^ 2 + hn H ^ 2) := by
    nlinarith only [h, sq_nonneg (hn A - hn H)]
  unfold weight
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans_eq ?_
  ring

lemma weight_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    weight (c • A) = weight A * ‖c‖ ^ 2 := by
  rw [weight, weight, hn_smul, mul_pow]
  ring

/-- An input replacement acts on the ket and an output replacement on
the bra. No self-adjointness of the coefficient is required. -/
lemma residual_identity {U A H : Matrix ι ι ℂ} (h : U * A = H * U)
    (a b : X → ℂ) (x y : X) :
    C.proj y * U * C.residual A a x -
      (C.residual Hᴴ (fun z => conj (b z)) y)ᴴ * U * C.proj x =
      (b y - a x) • (C.proj y * U * C.proj x) := by
  simp only [residual, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, C.herm,
    conjTranspose_smul, Complex.star_def, Complex.conj_conj, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, sub_smul]
  rw [← Matrix.mul_assoc (C.proj y * U) A, Matrix.mul_assoc (C.proj y) U A, h]
  simp only [Matrix.mul_assoc]
  abel

variable [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]

lemma input_replacement {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1)
    {F : X → Matrix ι ι ℂ} (hF : Continuous F) :
    (∫ p : X × X, weight (C.proj p.2 * U * F p.1) ∂μ.prod μ) = ∫ x, hn (F x) ^ 2 ∂μ := by
  have hi : Integrable (fun p : X × X => weight (C.proj p.2 * U * F p.1)) (μ.prod μ) :=
    integrable_cont (continuous_weight (((C.cont.comp continuous_snd).matrix_mul continuous_const).matrix_mul
      (hF.comp continuous_fst)))
  rw [integral_prod _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ y, weight (C.proj y * U * F x) ∂μ) = hn (F x) ^ 2
  simp_rw [Matrix.mul_assoc]
  rw [C.integral_weight_proj_mul, ← hr_eq_hn, hr_mul_isometry (mul_eq_one_comm.mp hU), hr_eq_hn]

lemma output_replacement {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1)
    {G : X → Matrix ι ι ℂ} (hG : Continuous G) :
    (∫ p : X × X, weight ((G p.2)ᴴ * U * C.proj p.1) ∂μ.prod μ) = ∫ y, hn (G y) ^ 2 ∂μ := by
  have hi : Integrable (fun p : X × X => weight ((G p.2)ᴴ * U * C.proj p.1)) (μ.prod μ) :=
    integrable_cont (continuous_weight
      (((hG.comp continuous_snd).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        (C.cont.comp continuous_fst)))
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (∫ x, weight ((G y)ᴴ * U * C.proj x) ∂μ) = hn (G y) ^ 2
  rw [C.integral_weight_mul_proj, hn_mul_unitary_right hU, hn_adjoint]

/-- The mean square estimate for one complex coefficient of an exact
intertwining relation. -/
theorem intertwining_error {U A H : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (h : U * A = H * U)
    {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) :
    C.coupled U (fun p => ‖b p.2 - a p.1‖ ^ 2) ≤
      2 * (C.errorSq A a + C.errorSq Hᴴ (fun y => conj (b y))) := by
  let F := C.residual A a
  let G := C.residual Hᴴ (fun y => conj (b y))
  have hF : Continuous F := C.cont_residual A ha
  have hG : Continuous G := C.cont_residual Hᴴ (continuous_star.comp hb)
  let W₁ (p : X × X) := weight (C.proj p.2 * U * F p.1)
  let W₂ (p : X × X) := weight ((G p.2)ᴴ * U * C.proj p.1)
  have h₁ : Integrable W₁ (μ.prod μ) :=
    integrable_cont (continuous_weight (((C.cont.comp continuous_snd).matrix_mul continuous_const).matrix_mul
      (hF.comp continuous_fst)))
  have h₂ : Integrable W₂ (μ.prod μ) :=
    integrable_cont (continuous_weight
      (((hG.comp continuous_snd).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        (C.cont.comp continuous_fst)))
  have hc : Continuous fun p : X × X => ‖b p.2 - a p.1‖ ^ 2 :=
    ((hb.comp continuous_snd).sub (ha.comp continuous_fst)).norm.pow 2
  calc
    _ ≤ ∫ p, 2 * (W₁ p + W₂ p) ∂μ.prod μ := by
      refine integral_mono (C.integrable_density U hc) ((h₁.add h₂).const_mul _) ?_
      intro p
      change weight (C.proj p.2 * U * C.proj p.1) * ‖b p.2 - a p.1‖ ^ 2 ≤ _
      rw [← weight_smul, ← C.residual_identity h a b]
      exact weight_sub_le _ _
    _ = _ := by
      rw [integral_const_mul, integral_add h₁ h₂]
      exact congrArg (2 * ·) (congrArg₂ (· + ·)
        (C.input_replacement hU hF) (C.output_replacement hU hG))


lemma coupled_sum (U : Matrix ι ι ℂ) {α : Type} (S : Finset α) {F : α → X × X → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    C.coupled U (fun p => ∑ i ∈ S, F i p) = ∑ i ∈ S, C.coupled U (F i) := by
  simp only [coupled, Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ => C.integrable_density U (hF i))

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Total coherent error over the matrix entries of one coefficient. -/
def matrixError (A : Matrix d d (Matrix ι ι ℂ)) (a : X → Matrix d d ℂ) : ℝ :=
  ∑ i, ∑ j, C.errorSq (A i j) (fun x => a x i j)

/-- A matrix coefficient, summed over all entries. For the output the
adjoint and conjugate are taken entrywise. -/
theorem intertwining_matrix {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1)
    {A H : Matrix d d (Matrix ι ι ℂ)} (h : ∀ i j, U * A i j = H i j * U)
    {a b : X → Matrix d d ℂ} (ha : Continuous a) (hb : Continuous b) :
    C.coupled U (fun p => hn (b p.2 - a p.1) ^ 2) ≤
      2 * (C.matrixError A a + C.matrixError (Matrix.of fun i j => (H i j)ᴴ)
        (fun y => Matrix.of fun i j => conj (b y i j))) := by
  let F (i j : d) (p : X × X) := ‖b p.2 i j - a p.1 i j‖ ^ 2
  have hc (i j : d) : Continuous (F i j) :=
    (((hb.matrix_elem i j).comp continuous_snd).sub
      ((ha.matrix_elem i j).comp continuous_fst)).norm.pow 2
  have he (p : X × X) : hn (b p.2 - a p.1) ^ 2 = ∑ i, ∑ j, F i j p := by
    rw [← hr_eq_hn, hr_sq_sum]
    rfl
  have hs (i j : d) : C.coupled U (F i j) ≤
      2 * (C.errorSq (A i j) (fun x => a x i j) +
        C.errorSq (H i j)ᴴ (fun y => conj (b y i j))) :=
    C.intertwining_error (U := U) (A := A i j) (H := H i j)
      (a := fun x => a x i j) (b := fun y => b y i j) hU (h i j)
      (ha.matrix_elem i j) (hb.matrix_elem i j)
  simp_rw [he]
  rw [C.coupled_sum U Finset.univ (F := fun i p => ∑ j, F i j p)
    (fun i => continuous_finsetSum _ (fun j _ => hc i j))]
  simp only [matrixError, Matrix.of_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [C.coupled_sum U Finset.univ (F := F i) (hc i)]
  exact Finset.sum_le_sum fun j _ => hs i j

end Kpz.Profile.Coherent
