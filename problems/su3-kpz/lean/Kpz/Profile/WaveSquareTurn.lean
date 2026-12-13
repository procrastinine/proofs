module

public import Kpz.Profile.WaveSquareConditional

/-!
# Rotating the common part of two flags

Extend a unitary transformation by the identity off the given frame.
If the frame lies in a larger subspace, first extending inside that
subspace and then in the ambient space gives the same transformation.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n p : ℕ}
  {T : Matrix (Fin d) (Fin n) ℂ} {A : Matrix (Fin d) (Fin p) ℂ}

def rotateIn (ht : Tᴴ * T = 1) (L : Group n) : Group d := by
  refine ⟨1 + T * (L.val-1) * Tᴴ,?_⟩
  obtain ⟨F,h⟩ := complete_frame ht
  have h' : Complementary F T := ⟨h.extra,ht,h.reverse,by rw [add_comm,h.size]⟩
  have he : (1 : Angular.SquareMatrix d) + T * (L.val-1) * Tᴴ = (h'.insert L).val := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,← h'.complete]
    change F*Fᴴ + T*Tᴴ + (T*L.val*Tᴴ - T*Tᴴ) = F*Fᴴ + T*L.val*Tᴴ
    abel
  rw [he]
  exact (h'.insert L).property

lemma rotateIn_eq (ht : Tᴴ * T = 1) (L : Group n) :
    (rotateIn ht L).val = 1 + T * (L.val-1) * Tᴴ := rfl

lemma rotateIn_continuous (ht : Tᴴ * T = 1) : Continuous (rotateIn ht) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun L : Group n => (rotateIn ht L).val)
  simp only [rotateIn_eq]
  fun_prop

lemma rotateIn_on (ht : Tᴴ * T = 1) (L : Group n) :
    (rotateIn ht L).val * T = T * L.val := by
  rw [rotateIn_eq,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc _ Tᴴ T,ht,
    Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]

lemma rotateIn_off (ht : Tᴴ * T = 1) (L : Group n) (ho : Tᴴ * A = 0) :
    (rotateIn ht L).val * A = A := by
  rw [rotateIn_eq,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc _ Tᴴ A,ho,
    Matrix.mul_zero,add_zero]

lemma rotateIn_mul (ht : Tᴴ * T = 1) (L K : Group n) :
    rotateIn ht (L*K) = rotateIn ht L * rotateIn ht K := by
  apply Subtype.ext
  change (rotateIn ht (L*K)).val = (rotateIn ht L).val * (rotateIn ht K).val
  rw [rotateIn_eq ht K,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
    rotateIn_on,rotateIn_eq,rotateIn_eq,Submonoid.coe_mul]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
  abel

lemma rotateIn_push (ht : Tᴴ * T = 1) (U : Group d) (L : Group n) :
    U * rotateIn ht L = rotateIn (product (unit U) ht) L * U := by
  apply Subtype.ext
  change U.val * (rotateIn ht L).val = (rotateIn (product (unit U) ht) L).val * U.val
  rw [rotateIn_eq,rotateIn_eq,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    conjTranspose_mul,Matrix.mul_assoc _ (Tᴴ * U.valᴴ) U.val,
    Matrix.mul_assoc Tᴴ U.valᴴ U.val,unit,Matrix.mul_one]
  simp only [Matrix.mul_assoc]

lemma rotateIn_nested (ht : Tᴴ * T = 1) {F : Matrix (Fin n) (Fin p) ℂ}
    (hf : Fᴴ * F = 1) (K : Group p) :
    rotateIn ht (rotateIn hf K) = rotateIn (product ht hf) K := by
  apply Subtype.ext
  rw [rotateIn_eq,rotateIn_eq,rotateIn_eq,add_sub_cancel_left,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma subframe (ha : Aᴴ * A = 1) (he : plane T * A = A) :
    (Tᴴ*A)ᴴ * (Tᴴ*A) = 1 := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc T Tᴴ]
  exact (congrArg (Aᴴ * ·) he).trans ha

lemma rotateIn_inside (ht : Tᴴ * T = 1) (ha : Aᴴ * A = 1) (he : plane T * A = A)
    (K : Group p) :
    rotateIn ht (rotateIn (subframe ha he) K) = rotateIn ha K := by
  rw [rotateIn_nested]
  apply Subtype.ext
  rw [rotateIn_eq,rotateIn_eq,← Matrix.mul_assoc T Tᴴ A,show T*Tᴴ*A=A from he]

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
