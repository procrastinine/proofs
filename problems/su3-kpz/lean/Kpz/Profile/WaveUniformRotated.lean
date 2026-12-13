import Kpz.Profile.WaveUniformRailPaths

/-!
# Uniform bases after transport

The image basis is obtained by orthonormalizing a product applied
to an independent Haar basis. Rotating all lines and that basis by
the same fixed unitary rotates the result and leaves its law
unchanged. This argument works for the adjoint product as well.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {R : ℝ} {s : ι → RowLabel}

omit [NeZero n] in
lemma patch_det (P : Plane (Fin n)) (z : ℂ) : (patch P.val z).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := patch P.val (-z))
  have hp : P.val * P.val = P.val := P.property.1
  rw [patch,patch,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.exp_add,
    neg_neg,← add_div,add_neg_cancel,zero_div,Complex.exp_zero,one_smul]
  rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,hp,smul_smul,
    ← add_assoc,add_assoc (1 : SquareMatrix n),add_assoc (1 : SquareMatrix n),← add_smul,← add_smul]
  rw [show Complex.exp z - 1 + (Complex.exp (-z) - 1) +
      (Complex.exp (-z) - 1) * (Complex.exp z - 1) = 0 by
    have he : Complex.exp z * Complex.exp (-z) = 1 := by
      rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    linear_combination he,zero_smul,add_zero]

lemma patch_rotate (U : RotationGroup n) (P : Plane (Fin n)) (z : ℂ) :
    patch (rotatePlane U P).val z = U.val * patch P.val z * U.valᴴ := by
  change patch (U.val * P.val * U.valᴴ) z = _
  rw [patch,patch,Matrix.mul_smul,Matrix.smul_mul,mul_add,Matrix.mul_one,Matrix.mul_smul,
    add_mul,Matrix.smul_mul,mul_eq_one_comm.mpr (unit U)]

structure Side (n : ℕ) [NeZero n] (L : List ι) where
  value : (ι → Plane (Fin n)) → SquareMatrix n
  continuous : Continuous value
  det : ∀ p, (value p).det ≠ 0
  local_eq : ∀ p q, (∀ i ∈ L, p i = q i) → value p = value q
  rotate : ∀ (U : RotationGroup n) p,
    value (fun i => rotatePlane U (p i)) = U.val * value p * U.valᴴ

variable {L : List ι}

def side (n : ℕ) [NeZero n] (hs : ∀ i, Small R (s i)) (L : List ι) (w : ℂ) : Side n L where
  value p := rail hs L p w
  continuous := by
    induction L with
    | nil => exact continuous_const
    | cons i L ih =>
      refine Continuous.matrix_mul (A := fun p : ι → Plane (Fin n) =>
        patch (p i).val (params hs w i)) ?_ ih
      unfold patch
      fun_prop
  det p := by
    induction L with
    | nil => simp [rail]
    | cons i L ih => exact det_mul_ne (patch_det (p i) (params hs w i)) ih
  local_eq p q h := by
    rw [rail,rail]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    simp only [h i hi]
  rotate U p := by
    induction L with
    | nil => exact (show (1 : SquareMatrix n) = U.val * 1 * U.valᴴ from by
        rw [Matrix.mul_one,mul_eq_one_comm.mpr (unit U)])
    | cons i L ih =>
      change patch (rotatePlane U (p i)).val (params hs w i) *
        rail hs L (fun j => rotatePlane U (p j)) w =
          U.val * (patch (p i).val (params hs w i) * rail hs L p w) * U.valᴴ
      rw [patch_rotate,ih]
      rw [Matrix.mul_assoc _ U.valᴴ,← Matrix.mul_assoc U.valᴴ,← Matrix.mul_assoc U.valᴴ,
        unit U,Matrix.one_mul]
      simp only [Matrix.mul_assoc]

namespace Side

variable (F : Side n L)

def adjoint : Side n L where
  value p := (F.value p)ᴴ
  continuous := F.continuous.matrix_conjTranspose
  det p := det_adjoint (F.det _)
  local_eq _ _ h := congrArg Matrix.conjTranspose (F.local_eq _ _ h)
  rotate U p := by rw [F.rotate,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

def product (q : Trial n ι) := F.value q.1 * q.2.val

omit [Fintype ι] in
lemma product_det (q : Trial n ι) : (F.product q).det ≠ 0 :=
  det_mul_ne (F.det q.1) (unit_det (unit q.2))

lemma product_entries : Coefficients F.product :=
  Coefficients.mul
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (F.continuous.matrix_elem i j).measurable.comp measurable_fst)
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (Square.Rotation.measurable_entry i j).comp measurable_snd)

def basis (q : Trial n ι) : RotationGroup n :=
  ⟨QR.orth (F.product q),mem_unitaryGroup_iff'.mpr (QR.iso (QR.square (F.product_det q)))⟩

lemma basis_entries : Coefficients (fun q => (F.basis q).val) :=
  QR.coefficients F.product_entries

lemma basis_measurable : Measurable F.basis := by
  let g := fun U : RotationGroup n => fun i j => U.val i j
  have hg : Continuous g := continuous_pi fun i => continuous_pi fun j =>
    continuous_subtype_val.matrix_elem i j
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg Matrix.of h)
  exact (hg.isClosedEmbedding hi).measurableEmbedding.measurable_comp_iff.mp F.basis_entries

omit [Fintype ι] in
lemma basis_local : Supported L F.basis := by
  intro p q U he
  apply Subtype.ext
  change QR.orth (F.value p * U.val) = QR.orth (F.value q * U.val)
  rw [F.local_eq p q he]

omit [Fintype ι] in
lemma basis_rotate (U : RotationGroup n) (q : Trial n ι) :
    F.basis ((fun i => rotatePlane U (q.1 i)),U*q.2) = U * F.basis q := by
  apply Subtype.ext
  change QR.orth (F.value _ * (U.val * q.2.val)) =
    U.val * QR.orth (F.value q.1 * q.2.val)
  rw [F.rotate,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,unit U,
    Matrix.one_mul,Matrix.mul_assoc,QR.left _ (unit U)]

abbrev law (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] := (ArrayLaw n ι).prod (haar n)

lemma basis_haar : (law n ι).map F.basis = haar n := by
  let μ := (law n ι).map F.basis
  have hp : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply F.basis_measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  have hi : μ.IsMulLeftInvariant := by
    constructor
    intro U
    have hU := measurePreserving_mul_left (haar n) U
    have hR : MeasurePreserving (fun p : ι → Plane (Fin n) => fun i => rotatePlane U (p i))
        (ArrayLaw n ι) (ArrayLaw n ι) := measurePreserving_pi (fun _ => lineLaw n)
      (fun _ => lineLaw n) (fun _ => orbitLaw_invariant _ U)
    have hs := hR.prod hU
    have he : (U * ·) ∘ F.basis = F.basis ∘ Prod.map
        (fun p : ι → Plane (Fin n) => fun i => rotatePlane U (p i)) (U * ·) :=
      funext fun q => (F.basis_rotate U q).symm
    unfold μ
    rw [Measure.map_map hU.measurable F.basis_measurable,he,
      ← Measure.map_map F.basis_measurable hs.measurable,hs.map_eq]
  have hh := Measure.haarMeasure_unique μ (whole n)
  have hu : μ (whole n) = 1 := measure_univ
  rw [hu,one_smul] at hh
  exact hh

end Side

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
