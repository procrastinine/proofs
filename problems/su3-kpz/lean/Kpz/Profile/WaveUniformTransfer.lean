module

public import Kpz.Profile.WaveUniformDiagonal

/-!
# Transport of two independent flags on a rectangle

Factorization of the common product gives the same orthonormal
frame after either path. Between split coordinates at the two
intermediate corners, the relative product therefore reduces to
a quotient of block diagonal matrices. The only inputs to these
matrices are the forward flags.
-/

@[expose] public section

noncomputable section

open Matrix OrderDual

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n t : ℕ} {A B C D U V W X Y : SquareMatrix n}

lemma det_mul_ne {A B : SquareMatrix n} (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    (A*B).det ≠ 0 := by
  rw [det_mul]
  exact mul_ne_zero ha hb

lemma det_adjoint (ha : A.det ≠ 0) : Aᴴ.det ≠ 0 := by
  rw [det_conjTranspose]
  exact star_ne_zero.mpr ha

lemma sandwich (hu : Uᴴ * U = 1) (X : SquareMatrix n) : U * (Uᴴ * X) = X := by
  rw [← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]

namespace QR

def transport (A B : SquareMatrix n) := (orth (A*B))ᴴ * A * orth B

lemma transport_upper (h : (A*B).det ≠ 0) : (transport A B).BlockTriangular id := by
  change ( (orth (A*B))ᴴ * A * (B * change (Bᴴ * B)) ).BlockTriangular id
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ A]
  exact (tri (square h)).mul (change_upper _)

lemma transport_det (ha : A.det ≠ 0) (hb : B.det ≠ 0) : (transport A B).det ≠ 0 :=
  det_mul_ne (det_mul_ne (unit_det_adjoint (iso (square (det_mul_ne ha hb)))) ha)
    (unit_det (iso (square hb)))

lemma front (h : A*B = C*D) (hc : C.det ≠ 0) (hd : D.det ≠ 0) :
    (orth D)ᴴ * (C⁻¹ * A) * orth B = (transport C D)⁻¹ * transport A B := by
  have hv := iso (square hd)
  have hw := iso (square (det_mul_ne hc hd))
  rw [transport,transport,h,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hv,
    Matrix.inv_eq_right_inv hw]
  simp only [Matrix.mul_assoc,sandwich hw]

lemma rear (ha : A.det ≠ 0) (hv : Vᴴ * V = 1) (hc : C.det ≠ 0) :
    ((orth (Cᴴ * V))ᴴ * (C⁻¹ * A) * orth (Aᴴ * V)).BlockTriangular toDual := by
  let X := change ((Cᴴ * V)ᴴ * (Cᴴ * V))
  have he : (orth (Cᴴ * V))ᴴ * (C⁻¹ * A) * orth (Aᴴ * V) =
      Xᴴ * ((orth (Aᴴ * V))ᴴ * (Aᴴ * V))ᴴ := by
    change (Cᴴ * V * X)ᴴ * (C⁻¹ * A) * orth (Aᴴ * V) = _
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left C _ (isUnit_iff_ne_zero.mpr hc)]
  rw [he]
  refine (lower_adjoint (change_upper _)).mul ?_
  exact lower_adjoint (tri (square (det_mul_ne (det_adjoint ha) (unit_det hv))))

end QR

namespace Groups

variable (P : Groups n t)

def Normal (P : Groups n t) (U V X : SquareMatrix n) : Prop :=
  (Uᴴ * X).BlockTriangular P.label ∧ (Vᴴ * X).BlockTriangular (toDual ∘ P.label) ∧
    ∀ i j, P.label i = P.label j → (Uᴴ * X) i j = if i = j then 1 else 0

lemma change_identity (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (X Y W : SquareMatrix n) :
    Y⁻¹ * W * X = (Vᴴ * Y)⁻¹ * (Vᴴ * W * U) * (Uᴴ * X) := by
  rw [Matrix.mul_inv_rev,Matrix.inv_eq_right_inv hv]
  simp only [Matrix.mul_assoc,sandwich hu,sandwich hv]

lemma change_upper {α : Type*} [LinearOrder α] {a : Fin n → α}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hx : (Uᴴ * X).BlockTriangular a) (hy : (Vᴴ * Y).BlockTriangular a)
    (hw : (Vᴴ * W * U).BlockTriangular a) : (Y⁻¹ * W * X).BlockTriangular a := by
  rw [change_identity hu hv]
  exact ((upper_inverse hy).mul hw).mul hx

lemma reduce (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hxdet : X.det ≠ 0) (hy : Y.det ≠ 0)
    {R S : SquareMatrix n} (hf : Rᴴ * R = 1) (hg : Sᴴ * S = 1)
    (hx : P.Normal U R X) (hk : P.Normal V S Y)
    (hw : (Vᴴ * W * U).BlockTriangular P.label)
    (hz : (Sᴴ * W * R).BlockTriangular (toDual ∘ P.label)) :
    W = Y * P.blocks (Vᴴ * W * U) * X⁻¹ := by
  have h₁ := change_upper hu hv hx.1 hk.1 hw
  have h₂ := change_upper hf hg hx.2.1 hk.2.1 hz
  have he : Y⁻¹ * W * X = P.blocks (Vᴴ * W * U) := by
    rw [← P.blocks_eq h₁ h₂,change_identity hu hv,
      P.blocks_mul ((upper_inverse hk.1).mul hw) hx.1,P.blocks_mul (upper_inverse hk.1) hw,
      P.blocks_inverse hk.1 (det_mul_ne (unit_det_adjoint hv) hy),P.blocks_diagonal hx.2.2,
      P.blocks_diagonal hk.2.2,inv_one,Matrix.one_mul,Matrix.mul_one]
  rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy),
    Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hxdet),Matrix.mul_one]

lemma blocks_antitone (hp : Monotone P.label) (h : X.BlockTriangular toDual) :
    X.BlockTriangular (toDual ∘ P.label) := by
  intro i j hij
  change P.label i < P.label j at hij
  exact h (show i < j from lt_of_not_ge fun hz => hij.not_ge (hp hz))

/-- The relative product in split coordinates is the quotient of
the two orthogonal transports on successive subquotients. -/
theorem rectangle (hp : Monotone P.label)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (he : A*B = C*D) (hv : Vᴴ * V = 1)
    (hx : P.Normal (QR.orth B) (QR.orth (Aᴴ*V)) X)
    (hy : P.Normal (QR.orth D) (QR.orth (Cᴴ*V)) Y)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    C⁻¹ * A = Y * ((P.blocks (QR.transport C D))⁻¹ * P.blocks (QR.transport A B)) * X⁻¹ := by
  have hx₀ := QR.iso (QR.square (det_mul_ne (det_adjoint ha) (unit_det hv)))
  have hy₀ := QR.iso (QR.square (det_mul_ne (det_adjoint hc) (unit_det hv)))
  have hu := QR.iso (QR.square hb)
  have hw := QR.iso (QR.square hd)
  have hf := P.blocks_mono hp (QR.transport_upper (det_mul_ne ha hb))
  have hg := P.blocks_mono hp (QR.transport_upper (det_mul_ne hc hd))
  have hz := P.blocks_antitone hp (QR.rear ha hv hc)
  have hi := (upper_inverse hg).mul hf
  rw [← QR.front he hc hd] at hi
  exact (P.reduce hu hw hX hY hx₀ hy₀ hx hy hi hz).trans (by
    rw [QR.front he hc hd,P.blocks_mul (upper_inverse hg) hf,
      P.blocks_inverse hg (QR.transport_det hc hd)])

end Groups

end Kpz.Profile.UniformColour.Certificate.Angular
