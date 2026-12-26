import Kpz.Fluctuation.Incoming

/-!
# Estimating a matrix from its observed columns

A linear approximation to the entries of a gate need not itself be
unitary. To estimate quadratic expressions in these entries we use
the inverse of their Gram matrix with a small positive constant added.
The two trace bounds below are uniform in the number of columns.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open scoped ComplexOrder

namespace Estimate
variable {H : Mat α} {ε : ℝ}

def regular (H : Mat α) (ε : ℝ) := H + (ε:ℂ) • 1

def weight (H : Mat α) (ε : ℝ) := (regular H ε)⁻¹

omit [Fintype α] [Nonempty α] in
lemma positive (hH : H.PosSemidef) (he : 0 < ε) : (regular H ε).PosDef :=
  by rw [regular,Complex.coe_smul]; exact PosDef.posSemidef_add hH (PosDef.one.smul he)

omit [Nonempty α] in
lemma left (hH : H.PosSemidef) (he : 0 < ε) :
    weight H ε * regular H ε = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (positive hH he).isUnit)

omit [Nonempty α] in
lemma right (hH : H.PosSemidef) (he : 0 < ε) :
    regular H ε * weight H ε = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (positive hH he).isUnit)

omit [Nonempty α] in
lemma adj (hH : H.PosSemidef) (he : 0 < ε) : (weight H ε)ᴴ = weight H ε :=
  (positive hH he).inv.isHermitian.eq

omit [Nonempty α] [DecidableEq α] in
lemma nonneg {A : Mat α} (h : A.PosSemidef) : 0 ≤ (ntr A).re := by
  rw [ntr,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp h.trace_nonneg).1

omit [Nonempty α] in
lemma eliminate (hH : H.PosSemidef) (he : 0 < ε) :
    weight H ε * H = 1 - (ε:ℂ) • weight H ε := by
  have h := left hH he
  rw [regular,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at h
  exact eq_sub_of_add_eq h

lemma energy (hH : H.PosSemidef) (he : 0 < ε) :
    (ntr (weight H ε * H * weight H ε * H)).re ≤ 1 := by
  have hn := nonneg (hH.mul_mul_conjTranspose_same (weight H ε))
  rw [adj hH he,eliminate hH he,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,
    ntr_sub,ntr_smul,Complex.sub_re,Complex.re_ofReal_mul] at hn
  have hr := nonneg (positive hH he).inv.posSemidef
  rw [Matrix.mul_assoc _ (weight H ε),eliminate hH he,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  simp only [ntr_sub,ntr_smul,ntr_one,Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul]
  change 0 ≤ (ntr (weight H ε)).re at hr
  nlinarith [mul_nonneg he.le hn,mul_nonneg he.le hr]

lemma overlap (hH : H.PosSemidef) (he : 0 < ε) (T : Mat α) :
    2*(ntr T).re - (ntr H).re - ε ≤ (ntr (T * weight H ε * Tᴴ)).re := by
  have h := nonneg ((positive hH he).inv.posSemidef.mul_mul_conjTranspose_same
    (T-regular H ε))
  change 0 ≤ (ntr ((T-regular H ε)*weight H ε*(T-regular H ε)ᴴ)).re at h
  rw [conjTranspose_sub,(positive hH he).isHermitian.eq,Matrix.sub_mul,
    right hH he,Matrix.sub_mul,one_mul,Matrix.mul_sub,Matrix.mul_assoc T (weight H ε) (regular H ε),
    left hH he,Matrix.mul_one,ntr_sub,ntr_sub,ntr_sub,ntr_conjTranspose,
    Complex.star_def,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.conj_re,
    regular,ntr_add,ntr_smul,ntr_one,mul_one,Complex.add_re,Complex.ofReal_re] at h
  linarith

end Estimate
end Kpz.Fluctuation
