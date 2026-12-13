import Kpz.Profile.ScatterMomentDirection

/-!
# The covariance of two separated spin scales

Write D for the change of the first spin under exchange. The
exchange equation gives (A+B+iδ)D=[A,B]. Since the two spins each
have scalar square, the only cross term in the squared norm has a
bound in terms of their two radii. No estimate on a near-singular
inverse is needed.
-/

noncomputable section
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped ComplexConjugate
namespace Kpz.Profile.Cut.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B U : Matrix ι ι ℂ} {s t u v : ℝ}

lemma Exchange.displacement (he : Exchange A B U u v) (hu : Uᴴ * U = 1)
    (hA : A*A = ((s:ℂ)^2) • 1) :
    (A+B)*(Uᴴ*A*U-A) + (Complex.I*((u-v:ℝ):ℂ)) • (Uᴴ*A*U-A) = A*B-B*A := by
  rw [Matrix.mul_sub,smul_sub,sub_add_sub_comm,he.shifted hu hA,Matrix.mul_add,Matrix.add_mul]
  abel

lemma scaled_hs (ha : Aᴴ = A) (hA : A*A = ((s:ℂ)^2) • 1) (hs : 0 ≤ s)
    (X : Matrix ι ι ℂ) : normalizedHS (A*X) = s*normalizedHS X := by
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (mul_nonneg hs (normalizedHS_nonneg _))).mp
  rw [normalizedHS_sq,mul_pow,normalizedHS_sq,conjTranspose_mul,ha,
    Matrix.mul_assoc,←Matrix.mul_assoc A,hA,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
    tauA_smul,←Complex.ofReal_pow,Complex.re_ofReal_mul]

lemma mixed_hs (X Y : Matrix ι ι ℂ) :
    |normalizedHS (X+Y)^2 - (normalizedHS X^2+normalizedHS Y^2)| ≤
      2*normalizedHS X*normalizedHS Y := by
  have ht : normalizedHS (-Y) = normalizedHS Y := by rw [normalizedHS,normalizedHS,hn_neg]
  have ha : normalizedHS (-Y)ᴴ = normalizedHS Y := by
    rw [normalizedHS,normalizedHS,hn_adjoint,hn_neg]
  rw [←sub_neg_eq_add,normalizedHS_sub_sq,ht]
  have he := (Complex.abs_re_le_norm _).trans (norm_tauA_mul_le (-Y)ᴴ X)
  rw [ha] at he
  rw [show normalizedHS X^2-2*(tauA ((-Y)ᴴ * X)).re+normalizedHS Y^2 -
      (normalizedHS X^2+normalizedHS Y^2) = -2*(tauA ((-Y)ᴴ * X)).re by ring,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

lemma mixed_radius (ha : Aᴴ = A) (hb : Bᴴ = B)
    (hA : A*A = ((s:ℂ)^2) • 1) (hB : B*B = ((t:ℂ)^2) • 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (X : Matrix ι ι ℂ) :
    |normalizedHS ((A+B)*X)^2 - (s^2+t^2)*normalizedHS X^2| ≤
      2*s*t*normalizedHS X^2 := by
  have h := mixed_hs (A*X) (B*X)
  rw [scaled_hs ha hA hs,scaled_hs hb hB ht,← Matrix.add_mul,mul_pow,mul_pow,←add_mul] at h
  exact h.trans_eq (by ring)

theorem Exchange.radius (he : Exchange A B U u v) (hu : Uᴴ * U = 1)
    (ha : Aᴴ = A) (hb : Bᴴ = B)
    (hA : A*A = ((s:ℂ)^2) • 1) (hB : B*B = ((t:ℂ)^2) • 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |normalizedHS (A*B-B*A)^2 - (s^2+t^2+(u-v)^2)*normalizedHS (Uᴴ*A*U-A)^2| ≤
      2*s*t*normalizedHS (Uᴴ*A*U-A)^2 := by
  let X := Uᴴ*A*U-A
  have e : normalizedHS (A*B-B*A)^2 = normalizedHS ((A+B)*X)^2 +
      (u-v)^2*normalizedHS X^2 := by
    have h := skew_norm_sq (T := A+B) (by rw [conjTranspose_add,ha,hb]) X (-(u-v))
    rw [Complex.ofReal_neg,mul_neg,neg_smul,sub_neg_eq_add,neg_sq] at h
    rw [← he.displacement hu hA]
    exact h
  rw [e,add_mul _ ((u-v)^2),add_sub_add_right_eq_sub]
  exact mixed_radius ha hb hA hB hs ht X

end Kpz.Profile.Cut.Contact
