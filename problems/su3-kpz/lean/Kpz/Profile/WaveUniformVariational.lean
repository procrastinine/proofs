import Kpz.Profile.WaveUniformProbe

/-!
# One projection after a rank-one update

To test the new projection on a line, use the old projection of the
line transported by the update as a candidate in the least-squares
problem. The resulting lower bound is affine in the incoming line.
Applying the same argument to the orthogonal complement will give
the reverse bound.
-/

noncomputable section

open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {P T W L Y : SquareMatrix n} {b : ℂ}

lemma gram_positive (Y : SquareMatrix n) : 0 ≤ (trace (Yᴴ*Y)).re :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1

lemma bounded_overlap (ht : IsStarProjection T) (hp : IsStarProjection P) :
    0 ≤ scalar T P ∧ scalar T P ≤ (trace T).re := by
  have bound (A : SquareMatrix n) (ha : IsStarProjection A) : 0 ≤ scalar T A := by
    have h₁ : Aᴴ=A := ha.isSelfAdjoint
    have h₂ : Tᴴ=T := ht.isSelfAdjoint
    have hx := gram_positive (A*T)
    rw [conjTranspose_mul,h₁,h₂,← Matrix.mul_assoc,Matrix.mul_assoc T A,
      ha.isIdempotentElem.eq,trace_mul_cycle,ht.isIdempotentElem.eq] at hx
    exact hx
  have he := bound (1-P) hp.one_sub
  rw [scalar,Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at he
  exact ⟨bound P hp,sub_nonneg.mp he⟩

theorem variational (ht : IsStarProjection T) (hw : IsStarProjection W) (hy : W*Y=Y) :
    2*(trace (Yᴴ*T)).re - (trace (Yᴴ*Y)).re ≤ scalar T W := by
  have h₁ : Wᴴ=W := hw.isSelfAdjoint
  have h₂ : Tᴴ=T := ht.isSelfAdjoint
  have h₃ : Yᴴ*W=Yᴴ := by rw [← h₁,← conjTranspose_mul,hy]
  have h₄ : (trace (T*Y)).re = (trace (Yᴴ*T)).re := by
    rw [← Complex.conj_re (trace (T*Y)),starRingEnd_apply,← trace_conjTranspose,
      conjTranspose_mul,h₂]
  have he := gram_positive (W*T-Y)
  rw [conjTranspose_sub,conjTranspose_mul,h₁,h₂,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    ← Matrix.mul_assoc,Matrix.mul_assoc T W,hw.isIdempotentElem.eq,Matrix.mul_assoc T W Y,hy,
    ← Matrix.mul_assoc Yᴴ W,h₃,trace_sub,trace_sub,trace_sub,trace_mul_cycle T W T,
    ht.isIdempotentElem.eq,Complex.sub_re,Complex.sub_re,Complex.sub_re,h₄] at he
  unfold scalar
  linarith only [he]

def update (b : ℂ) (L : SquareMatrix n) := 1+b • L

def variation (P T : SquareMatrix n) (b : ℂ) :=
  (2*conj b) • (T*P) - (b + conj b + conj b*b) • (P*T*P)

lemma update_square (b : ℂ) (hl : IsStarProjection L) :
    (update b L)ᴴ * update b L = 1 + (b+conj b+conj b*b) • L := by
  have h : Lᴴ=L := hl.isSelfAdjoint
  rw [update,conjTranspose_add,conjTranspose_one,conjTranspose_smul,Complex.star_def,h,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,
    hl.isIdempotentElem.eq,smul_smul,add_smul,add_smul]
  abel

lemma trial_linear (ht : IsStarProjection T) (hp : IsStarProjection P) (hl : IsStarProjection L) :
    trace ((update b L*P*T)ᴴ*T) = trace (T*P) + conj b * trace (T*P*L) := by
  have h₁ : Lᴴ=L := hl.isSelfAdjoint
  have h₂ : Tᴴ=T := ht.isSelfAdjoint
  have h₃ : Pᴴ=P := hp.isSelfAdjoint
  rw [conjTranspose_mul,conjTranspose_mul,h₂,h₃,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,ht.isIdempotentElem.eq,update,conjTranspose_add,
    conjTranspose_one,conjTranspose_smul,h₁,Complex.star_def,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]

lemma trial_quadratic (ht : IsStarProjection T) (hp : IsStarProjection P) (hl : IsStarProjection L) :
    trace ((update b L*P*T)ᴴ*(update b L*P*T)) =
      trace (T*P) + (b+conj b+conj b*b)*trace (P*T*P*L) := by
  have h₂ : Tᴴ=T := ht.isSelfAdjoint
  have h₃ : Pᴴ=P := hp.isSelfAdjoint
  rw [conjTranspose_mul,conjTranspose_mul,h₂,h₃,← Matrix.mul_assoc T P,
    ← Matrix.mul_assoc _ (update b L*P),← Matrix.mul_assoc _ (update b L) P,
    Matrix.mul_assoc _ (update b L)ᴴ,update_square b hl,trace_mul_cycle,
    ← Matrix.mul_assoc T (T*P),← Matrix.mul_assoc T T P,
    ht.isIdempotentElem.eq,trace_mul_cycle,← Matrix.mul_assoc P T P,
    Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,
    trace_mul_cycle P T P,hp.isIdempotentElem.eq,trace_mul_comm P T]

theorem trial_lower (ht : IsStarProjection T) (hp : IsStarProjection P) (hl : IsStarProjection L)
    (hw : IsStarProjection W) (hy : W*(update b L*P) = update b L*P) :
    scalar T P + scalar (variation P T b) L ≤ scalar T W := by
  have he := variational ht hw (Y:=update b L*P*T)
    (by rw [← Matrix.mul_assoc W,hy])
  rw [trial_linear ht hp hl,trial_quadratic ht hp hl,Complex.add_re,Complex.add_re] at he
  rw [scalar,scalar, variation,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    trace_sub,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,Complex.sub_re,mul_assoc,
    Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  linarith only [he]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
