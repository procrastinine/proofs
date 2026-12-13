module

public import Monitored.PauliExpansion

/-!
# The Kraus operator for a Pauli measurement and the unitary for a rotation

We calculate the fourth power of each coefficient, averaged over the
sign. Squaring the interference term removes the phase convention.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix

namespace Monitored.Pauli

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [AddCommGroup P] (A : Frame I P)

def Frame.apply (p : P) (a b : ℂ) (v : Ket I) := (a • (1 : Matrix I I ℂ) + b • A.op p) * v

theorem Frame.transform (p q : P) (a b : ℂ) (v : Ket I) :
    (A.coord (A.apply p a b v) q : ℂ) =
      (conj a * a + A.s p q * (conj b * b)) * A.coord v q +
      ((conj b * a + A.s p q * (conj a * b)) * A.phase p q) * A.coord v (p+q) := by
  simp only [A.coord_coe, apply, eval_apply]
  simp only [conjTranspose_add, conjTranspose_smul,
    conjTranspose_one, A.hermitian, Complex.star_def, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [A.conjugate, A.flip p q, A.product]
  simp only [eval_add, eval_smul]
  ring

def quad (s t x y : ℝ) := (s*x^2)^2 + 6*(s*x^2)*(t*y^2) + (t*y^2)^2

theorem paired (a b x y : ℂ) :
    ((a*x + b*y)^4 + (a*x + -(b*y))^4)/2 =
      (a^2*x^2)^2 + 6*(a^2*x^2)*(b^2*y^2) + (b^2*y^2)^2 := by ring

theorem Frame.step4 (p q : P) (a b : ℂ) (v : Ket I) {s t : ℝ}
    (hs : (conj a * a + A.s p q * (conj b * b))^2 = (s : ℂ))
    (ht : (conj b * a + A.s p q * (conj a * b))^2 * A.s p q = (t : ℂ)) :
    (A.coord (A.apply p a b v) q ^ 4 + A.coord (A.apply p a (-b) v) q ^ 4)/2 =
        quad s t (A.coord v q) (A.coord v (p+q)) := by
  apply Complex.ofReal_injective
  simp only [quad, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat, A.transform, map_neg, neg_neg, neg_mul,
    mul_neg, ← neg_add]
  rw [paired, hs, mul_pow _ (A.phase p q), A.phase_sq, ht]

def half : ℂ := (↑(Real.sqrt 2) : ℂ) / 2

theorem half_conj : conj half = half := by rw [half, map_div₀, Complex.conj_ofReal, map_ofNat]
theorem half_sq : half ^ 2 = (1:ℂ)/2 := by
  rw [half, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The unnormalized output uses the fair-sign proposal, hence the square root of two. -/
def Frame.plus (p : P) (v : Ket I) := A.apply p half half v
def Frame.minus (p : P) (v : Ket I) := A.apply p half (-half) v

theorem Frame.sign_weight [Nonempty I] (p : P) (v : Ket I) :
    weight (A.plus p v) = weight v + A.coord v p ∧
    weight (A.minus p v) = weight v - A.coord v p := by
  have hs : A.s p 0 = 1 := by rw [A.symm, A.trivial]
  have hp : A.phase p 0 = 1 := by
    have h := A.product p 0
    rw [A.identity, Matrix.mul_one, add_zero] at h
    have h' := congrArg (fun X => A.op p * X) h
    simp only [Matrix.mul_smul, A.square] at h'
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    simpa using (congrArg (fun X => X i i) h').symm
  constructor
  · apply Complex.ofReal_injective
    rw [← A.coord_zero (A.plus _ _), plus, A.transform, A.coord_zero, add_zero, hp, hs, half_conj,
      ← sq, half_sq, Complex.ofReal_add]
    push_cast
    ring
  · apply Complex.ofReal_injective
    rw [← A.coord_zero (A.minus _ _), minus, A.transform, A.coord_zero, add_zero, hp, hs, map_neg,
      half_conj, neg_mul_neg, ← sq, half_sq, Complex.ofReal_sub]
    push_cast
    linear_combination (-(A.coord v p : ℂ) * 2) * half_sq

theorem Frame.measure_four (p q : P) (v : Ket I) :
    (A.coord (A.plus p v) q ^ 4 + A.coord (A.minus p v) q ^ 4)/2 =
       (1 + A.s p q)/2 *
         (A.coord v q ^ 4 + A.coord v (p+q)^4 +
           6 * (A.coord v q ^ 2 * A.coord v (p+q)^2)) := by
  have hc : (1 + A.s p q)/2 = 0 ∨ (1 + A.s p q)/2 = 1 := by
    rcases A.sign p q with h|h <;> norm_num [h]
  have h := A.step4 p q half half v (s := (1 + A.s p q)/2) (t := (1 + A.s p q)/2)
  have hh : half * half = 1/2 := (sq _).symm.trans half_sq
  rw [half_conj, hh] at h
  have h' := h (by rcases A.sign p q with he|he <;> norm_num [he])
    (by rcases A.sign p q with he|he <;> norm_num [he])
  rw [plus, minus, h', quad]
  rcases hc with h|h <;> rw [h] <;> ring

/-- Real and imaginary parts of the half-angle representation. -/
structure Angle where
  a : ℝ
  b : ℝ
  unit : a^2 + b^2 = 1

def Angle.c (u : Angle) := u.a^2 - u.b^2
def Angle.t (u : Angle) := 2*u.a*u.b
def Angle.mix (u : Angle) := u.c^2 * u.t^2

theorem Angle.unit' (u : Angle) : u.c^2 + u.t^2 = 1 := by
  unfold c t
  linear_combination (u.a^2 + u.b^2 + 1)*u.unit

def Frame.left (p : P) (u : Angle) (v : Ket I) := A.apply p u.a (Complex.I * u.b) v
def Frame.right (p : P) (u : Angle) (v : Ket I) := A.apply p u.a (-(Complex.I * u.b)) v

theorem Frame.rotate_coeff (p q : P) (u : Angle) :
    conj (u.a:ℂ) * u.a + A.s p q * (conj (Complex.I * u.b) * (Complex.I * u.b)) =
      if A.s p q = 1 then (1:ℂ) else (u.c:ℂ) := by
  have h : (u.a:ℂ)^2 + (u.b:ℂ)^2 = 1 := by exact_mod_cast u.unit
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Angle.c, Complex.ofReal_sub,
    Complex.ofReal_pow]
  rcases A.sign p q with e|e
  · simp only [e, ite_true, Complex.ofReal_one]
    linear_combination h - (u.b:ℂ)^2 * Complex.I_sq
  · rw [ite_eq_right (by rw [e]; norm_num), e]
    push_cast
    linear_combination (u.b:ℂ)^2 * Complex.I_sq

theorem Frame.rotate_four (p q : P) (u : Angle) (v : Ket I) :
    (A.coord (A.left p u v) q ^ 4 + A.coord (A.right p u v) q ^ 4)/2 =
      if A.s p q = 1 then A.coord v q ^ 4
      else quad (u.c^2) (u.t^2) (A.coord v q) (A.coord v (p+q)) := by
  unfold left right
  rcases A.sign p q with e|e
  · have h := A.step4 p q u.a (Complex.I * u.b) v (s := 1) (t := 0)
    rw [A.rotate_coeff, ite_eq_left e] at h
    rw [ite_eq_left e, h (by simp) (by
      simp only [e, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_one,
        Complex.ofReal_zero]
      ring), quad]
    ring
  · have hne : A.s p q ≠ 1 := by rw [e]; norm_num
    rw [ite_eq_right hne]
    refine A.step4 p q u.a (Complex.I * u.b) v ?_ ?_
    · rw [A.rotate_coeff, ite_eq_right hne, Complex.ofReal_pow]
    simp only [e, map_mul, Complex.conj_I, Complex.conj_ofReal, Angle.t]
    push_cast
    linear_combination (-(2 * (u.a:ℂ) * (u.b:ℂ))^2) * Complex.I_sq

theorem Frame.rotation_weight (p : P) (u : Angle) (v : Ket I) :
    weight (A.left p u v) = weight v ∧ weight (A.right p u v) = weight v := by
  have e : A.s p 0 = 1 := by rw [A.symm, A.trivial]
  constructor
  · apply Complex.ofReal_injective
    rw [← A.coord_zero (A.left _ _ _), left, A.transform, A.rotate_coeff, ite_eq_left e,
      A.coord_zero, e]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_one]
    ring
  · apply Complex.ofReal_injective
    rw [← A.coord_zero (A.right _ _ _), right, A.transform, map_neg, neg_mul_neg,
      A.rotate_coeff, ite_eq_left e, A.coord_zero, e]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_one]
    ring

theorem Frame.shift_four (p : P) (v : Ket I) (f : ℝ → ℝ) :
    ∑ q, f (A.s p q) * A.coord v (p+q)^4 = ∑ q, f (A.s p q) * A.coord v q ^ 4 := by
  rw [← Equiv.sum_comp (Equiv.addLeft p) (fun q => f (A.s p q) * A.coord v q ^ 4)]
  simp only [Equiv.coe_addLeft, A.shift]

theorem balance_sum {J : Type} [Fintype J] {f g s t : J → ℝ}
    (he : ∑ i, f i = ∑ i, g i) (h : ∀ i, s i = f i - g i + t i) :
    ∑ i, s i = ∑ i, t i := by
  simp only [h, sum_add_distrib, sum_sub_distrib, he, sub_self, zero_add]

theorem Frame.measure_axis (p : P) (v : Ket I) :
    (A.fourth (A.plus p v) + A.fourth (A.minus p v))/2 =
      ∑ q, (1+A.s p q) * (A.coord v q ^ 4 + 3*(A.coord v q ^ 2 * A.coord v (p+q) ^ 2)) := by
  simp only [fourth, ← Finset.sum_add_distrib, Finset.sum_div, A.measure_four]
  apply balance_sum (A.shift_four p v (fun s => (1+s)/2))
  intro q
  ring

theorem Angle.charge_identity (u : Angle) :
    u.c^4 + u.t^4 = 1-2*u.mix := by
  unfold Angle.mix
  linear_combination (u.c^2 + u.t^2 + 1) * u.unit'

theorem Frame.rotate_axis (p : P) (v : Ket I) (u : Angle) :
    (A.fourth (A.left p u v) + A.fourth (A.right p u v))/2 =
      ∑ q, (A.coord v q ^ 4 + u.mix * ((1-A.s p q) *
        (3*(A.coord v q ^ 2 * A.coord v (p+q) ^ 2) - A.coord v q^4))) := by
  simp only [fourth, ← Finset.sum_add_distrib, Finset.sum_div, A.rotate_four]
  apply balance_sum (A.shift_four p v (fun s => (1-s)/2 * u.t^4))
  · intro q
    rcases A.sign p q with h|h
    · rw [ite_eq_left h, h]; ring
    · rw [ite_eq_right (by rw [h]; norm_num), h, quad]
      have he := Angle.charge_identity u
      unfold Angle.mix at he ⊢
      linear_combination (A.coord v q)^4 * he

end Monitored.Pauli
