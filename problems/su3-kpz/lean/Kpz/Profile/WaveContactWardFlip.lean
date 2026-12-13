import Kpz.Profile.ScatterWardImaginary

/-!
# Partial transpose of the resolvent

Covariance gives a shifted resolvent identity after transposing
only the site indices. On the imaginary axis its skew part is a
Gram matrix. This recovers a positive partial transpose without
a factor depending on the dimension of the site.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


lemma trace_scalar_mul (x : Matrix ι ι ℂ) (A : Tensor ι d) :
    trace (scalar (Fin d) x * A) = x * trace A := by
  simp only [trace,diag_apply,scalar_left,Matrix.mul_sum]

lemma trace_mul_scalar (x : Matrix ι ι ℂ) (A : Tensor ι d) :
    trace (A * scalar (Fin d) x) = trace A * x := by
  simp only [trace,diag_apply,scalar_right,Matrix.sum_mul]

lemma scalar_star (x : Matrix ι ι ℂ) :
    (scalar (Fin d) x)ᴴ = scalar (Fin d) xᴴ := by
  ext i j : 1
  by_cases h : i=j
  · subst j
    simp [Matrix.star_eq_conjTranspose]
  simp [h,Ne.symm h]

omit [Fintype ι] [DecidableEq ι] in
lemma flip_star (A : Tensor ι d) : (Aᵀ)ᴴ = Aᴴᵀ := by
  ext i j : 1
  rfl

lemma flip_scalar (x : Matrix ι ι ℂ) (A : Tensor ι d) :
    (scalar (Fin d) x * A)ᵀ = scalar (Fin d) x * Aᵀ := by
  ext i j : 1
  simp only [transpose_apply,scalar_left]

lemma transpose_correction (hl : Brackets Z R) :
    Zᵀ * Rᵀ = (R * Z)ᵀ + (d:ℂ) • Rᵀ - scalar (Fin d) (trace R) := by
  ext i j : 1
  have he : (Zᵀ * Rᵀ) i j - (R * Z) j i =
      ∑ k, (R j i - if j=i then R k k else 0) := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by
      simpa only [transpose_apply,ite_true] using hl k i j k
  rw [sub_eq_iff_eq_add] at he
  rw [he,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,transpose_apply,transpose_apply,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul ℂ,
    scalar_apply,diagonal_apply]
  by_cases h : i=j
  · subst j
    simp only [ite_true,trace,diag_apply]
    abel
  simp [h,Ne.symm h,add_comm]

lemma Resolvent.transposed {z : ℂ} (h : Resolvent Z R z) (hl : Brackets Z Z) :
    (Zᵀ - ((d:ℂ)+z) • 1) * Rᵀ = 1 - scalar (Fin d) (trace R) := by
  rw [Matrix.sub_mul,transpose_correction (h.covariant hl),h.left',
    transpose_add,transpose_one,transpose_smul,Matrix.smul_mul,Matrix.one_mul]
  module

variable [Nonempty ι] [NeZero d]

lemma Resolvent.skew (h : Resolvent Z R (imag J)) (hz : Zᴴ=Z) :
    R - Rᴴ = (2*imag J) • (R*Rᴴ) := by
  have ht := resolvent_sub (z := -imag J) (h.starred hz)
    (show Resolvent Z R (- -imag J) by rwa [neg_neg])
  rw [mul_neg,neg_smul] at ht
  exact (neg_inj.mp (by rw [ht,neg_sub]))

def reverseGram (R : Tensor ι d) := ((Rᵀ)ᴴ * Rᵀ)ᵀ

lemma Resolvent.gram (h : Resolvent Z R (imag J)) (hz : Zᴴ=Z) (hl : Brackets Z Z) :
    (2*imag J) • reverseGram R = (2*imag J) • (R*Rᴴ) -
      scalar (Fin d) ((trace R)ᴴ) * R + Rᴴ * scalar (Fin d) (trace R) := by
  let W := Zᵀ - ((d:ℂ)+imag J) • 1
  have hw : Wᴴ-W=(2*imag J) • (1:Tensor ι d) := by
    unfold W
    rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,flip_star,hz,
      star_add,star_natCast,imag_star]
    module
  have he : W*Rᵀ = 1-scalar (Fin d) (trace R) := h.transposed hl
  have hu : (2*imag J) • ((Rᵀ)ᴴ * Rᵀ) = (W*Rᵀ)ᴴ * Rᵀ - (Rᵀ)ᴴ * (W*Rᵀ) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_sub,← Matrix.sub_mul,hw,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  rw [he,conjTranspose_sub,conjTranspose_one,scalar_star,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one] at hu
  have hf (x : Matrix ι ι ℂ) (A : Tensor ι d) :
      (A*scalar (Fin d) x)ᵀ = Aᵀ * scalar (Fin d) x := by
    ext i j : 1
    simp only [transpose_apply,scalar_right]
  have ht := congrArg Matrix.transpose hu
  simp only [transpose_smul,transpose_sub,flip_scalar,hf,flip_star,transpose_transpose] at ht
  rw [reverseGram,← h.skew hz]
  exact ht.trans (by abel)

end Kpz.Profile.Scatter.Ward
