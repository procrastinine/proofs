import Kpz.Profile.ScatterExchange

/-!
# The exchange takes place within a simultaneous unitary orbit

The polar part of the common similarity gives a unitary that acts
identically on both planes. We retain the rational formula for the
map itself, so continuity follows from ordinary matrix inversion.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder in
/-- Polar decomposition restricted to matrices commuting with the Gram
matrix. The same unitary works for all of them. -/
lemma polar_conjugates {G : Matrix d d ℂ} (hG : IsUnit G) :
    ∃ U : Matrix d d ℂ, Uᴴ * U = 1 ∧ (Uᴴ * G).PosSemidef ∧
      ∀ P, Commute (Gᴴ * G) P → U * P * Uᴴ = G * P * G⁻¹ := by
  let S := CFC.sqrt (Gᴴ * G)
  have hg : 0 ≤ Gᴴ * G := star_mul_self_nonneg G
  have hs : IsUnit S := (CFC.isUnit_sqrt_iff _ hg).mpr (hG.star.mul hG)
  have h₁ : Sᴴ = S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have h₂ : S * S = Gᴴ * G := CFC.sqrt_mul_sqrt_self _ hg
  have h₃ (P : Matrix d d ℂ) (h : Commute (Gᴴ * G) P) : Commute S P :=
    h.cfcₙ_nnreal NNReal.sqrt
  have hi := (Matrix.isUnit_iff_isUnit_det S).mp hs
  let U := G * S⁻¹
  have hus : U * S = G := by
    unfold U
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S hi, Matrix.mul_one]
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, h₁, Matrix.mul_assoc,
      ← Matrix.mul_assoc Gᴴ, ← h₂, Matrix.mul_assoc S S, Matrix.mul_nonsing_inv S hi,
      Matrix.mul_one, Matrix.nonsing_inv_mul S hi]
  have hug : Uᴴ * G = S := by
    rw [← hus, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hp : (Uᴴ * G).PosSemidef := by
    rw [hug, ← Matrix.nonneg_iff_posSemidef]
    exact CFC.sqrt_nonneg _
  refine ⟨U, hu, hp, fun P hP => hG.mul_right_cancel ?_⟩
  rw [Matrix.mul_assoc, hug, Matrix.mul_assoc U, ← (h₃ P hP).eq,
    ← Matrix.mul_assoc, hus, Matrix.mul_assoc, Matrix.nonsing_inv_mul G
      ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.mul_one]

/-- Conjugation by a unitary. -/
def rotate (U P : Matrix d d ℂ) : Matrix d d ℂ := U * P * Uᴴ

lemma rotate_proj {U P : Matrix d d ℂ} (hU : Uᴴ * U = 1) (hP : IsStarProjection P) :
    IsStarProjection (rotate U P) := by
  have hp : Pᴴ = P := hP.isSelfAdjoint
  constructor
  · show rotate U P * rotate U P = _
    unfold rotate
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc U P P, hP.isIdempotentElem.eq]
  · show (rotate U P)ᴴ = _
    rw [rotate, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, hp,
      Matrix.mul_assoc]

lemma rotate_trace {U : Matrix d d ℂ} (hU : Uᴴ * U = 1) (P : Matrix d d ℂ) :
    trace (rotate U P) = trace P := by
  rw [rotate, trace_mul_cycle, hU, Matrix.one_mul]

lemma rotate_comp (U V P : Matrix d d ℂ) :
    rotate (U * V) P = rotate U (rotate V P) := by
  simp only [rotate, conjTranspose_mul, Matrix.mul_assoc]

lemma rotate_turn {U : Matrix d d ℂ} (hU : Uᴴ * U = 1)
    (a b : RowLabel) (P Q : Matrix d d ℂ) :
    turn a b (rotate U P) (rotate U Q) = rotate U (turn a b P Q) := by
  have hu := mul_eq_one_comm.mp hU
  simp only [turn, rotate, RowLabel.skew, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hu]

/-- The image of any register under simultaneous similarity. -/
def conjugate (G P : Matrix d d ℂ) : Matrix d d ℂ := G * P * G⁻¹

lemma rotate_conjugate {U : Matrix d d ℂ} (hU : Uᴴ * U = 1) (G P : Matrix d d ℂ) :
    conjugate (rotate U G) (rotate U P) = rotate U (conjugate G P) := by
  have hu : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hU
  have hv : (Uᴴ)⁻¹ = U := Matrix.inv_eq_right_inv hU
  unfold conjugate rotate
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hv, hu]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

variable (a b : RowLabel) {P Q : Matrix d d ℂ}

/-- The output is written in the original register order. -/
def exchange (P Q : Matrix d d ℂ) : Matrix d d ℂ × Matrix d d ℂ :=
  (conjugate (turn a b P Q) P, conjugate (turn a b P Q) Q)

lemma exchange_orbit (hne : a.v ≠ b.v) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ U : Matrix d d ℂ, Uᴴ * U = 1 ∧ exchange a b P Q = (rotate U P, rotate U Q) := by
  obtain ⟨U, hU, _, h⟩ := polar_conjugates (turn_isUnit a b hne hP hQ)
  obtain ⟨hp, hq⟩ := turn_gram_commutes a b hP hQ
  exact ⟨U, hU, Prod.ext (h P hp).symm (h Q hq).symm⟩

lemma exchange_proj (hne : a.v ≠ b.v) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsStarProjection (exchange a b P Q).1 ∧ IsStarProjection (exchange a b P Q).2 := by
  obtain ⟨U, hU, he⟩ := exchange_orbit a b hne hP hQ
  rw [he]
  exact ⟨rotate_proj hU hP, rotate_proj hU hQ⟩

lemma exchange_equivariant {U : Matrix d d ℂ} (hU : Uᴴ * U = 1) (P Q : Matrix d d ℂ) :
    exchange a b (rotate U P) (rotate U Q) =
      (rotate U (exchange a b P Q).1, rotate U (exchange a b P Q).2) := by
  simp only [exchange, rotate_turn hU, rotate_conjugate hU]

lemma factor_conjugate {G : Matrix d d ℂ} (hG : IsUnit G) (P : Matrix d d ℂ) (z : ℂ) :
    a.factor (conjugate G P) z * G = G * a.factor P z := by
  rw [RowLabel.factor, RowLabel.factor, conjugate, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc (G * P),
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.mul_one]

/-- The full polynomial identity follows from the explicit exchange,
without any compactness or large-width assumption. -/
theorem exchange_product (hne : a.v ≠ b.v) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (z : ℂ) :
    b.factor (exchange a b P Q).2 z * a.factor (exchange a b P Q).1 z =
      a.factor P z * b.factor Q z := by
  have hg := turn_isUnit a b hne hP hQ
  apply hg.mul_right_cancel
  change b.factor (conjugate _ Q) z * a.factor (conjugate _ P) z * turn a b P Q = _
  rw [Matrix.mul_assoc, factor_conjugate a hg, ← Matrix.mul_assoc, factor_conjugate b hg,
    Matrix.mul_assoc, turn_intertwines a b P hQ]

lemma exchange_continuous {X : Type} [TopologicalSpace X] {P Q : X → Matrix d d ℂ}
    (hne : a.v ≠ b.v) (hP : ∀ x, IsStarProjection (P x)) (hQ : ∀ x, IsStarProjection (Q x))
    (hcP : Continuous P) (hcQ : Continuous Q) :
    Continuous fun x => exchange a b (P x) (Q x) := by
  have ht : Continuous fun x => turn a b (P x) (Q x) := by
    unfold turn RowLabel.skew
    fun_prop
  have hi : Continuous fun x => (turn a b (P x) (Q x))⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have he := (Matrix.isUnit_iff_isUnit_det _).mp (turn_isUnit a b hne (hP x) (hQ x))
    have hm : ContinuousAt Ring.inverse (turn a b (P x) (Q x)).det := by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
      exact continuousAt_inv₀ he.ne_zero
    exact (continuousAt_matrix_inv (turn a b (P x) (Q x)) hm).comp
      (f := fun x => turn a b (P x) (Q x)) (x := x) ht.continuousAt
  exact ((ht.matrix_mul hcP).matrix_mul hi).prodMk ((ht.matrix_mul hcQ).matrix_mul hi)

end Kpz.Profile.Scatter
