import Kpz.Profile.WaveContactTensor

/-!
# A lower bound from the exchange equation

The exchange equation for two rows of equal height and width
determines the discrepancy X between their auxiliary spins. Testing
it against the undressed spin difference Y gives a lower estimate
in terms of the commutator of the two spins.
-/

noncomputable section
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped ComplexConjugate

namespace Kpz.Profile.Cut.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T X Y : Matrix ι ι ℂ} {δ γ : ℝ}

lemma skew_norm_sq (ht : Tᴴ = T) (Y : Matrix ι ι ℂ) (δ : ℝ) :
    normalizedHS (T*Y - (Complex.I*(δ:ℂ)) • Y)^2 =
      normalizedHS (T*Y)^2 + δ^2*normalizedHS Y^2 := by
  have hp : (T*Y)ᴴ * ((Complex.I*(δ:ℂ)) • Y) +
      ((Complex.I*(δ:ℂ)) • Y)ᴴ * (T*Y) = 0 := by
    rw [conjTranspose_smul,conjTranspose_mul,ht,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,
      neg_mul,neg_smul,add_neg_cancel]
  have hq : ((Complex.I*(δ:ℂ)) • Y)ᴴ * ((Complex.I*(δ:ℂ)) • Y) =
      ((δ^2:ℝ):ℂ) • (Yᴴ * Y) := by
    rw [conjTranspose_smul,smul_mul_smul_comm,Complex.star_def,map_mul,Complex.conj_I,
      Complex.conj_ofReal,mul_mul_mul_comm,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
      Complex.ofReal_pow,sq]
  rw [normalizedHS_sq,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    sub_sub_eq_add_sub,sub_add_eq_add_sub,sub_sub,hp,sub_zero,hq,tauA_add,tauA_smul,
    Complex.add_re,Complex.re_ofReal_mul,normalizedHS_sq,normalizedHS_sq]

theorem skew_lower (ht : Tᴴ = T) (hγ : 0 ≤ γ)
    (hc : normalizedHS (T*Y)^2 = γ * normalizedHS Y^2)
    (he : T*X + (Complex.I*(δ:ℂ)) • X = (Complex.I*(δ:ℂ)) • Y) :
    δ^2 * normalizedHS Y^2 ≤ (γ+δ^2) * normalizedHS X^2 := by
  let Z := T*Y - (Complex.I*(δ:ℂ)) • Y
  have hh : normalizedHS Z^2 = (γ+δ^2)*normalizedHS Y^2 := by
    rw [show Z = _ from rfl,skew_norm_sq ht,hc,add_mul]
  have hz : Zᴴ * X = (Complex.I*(δ:ℂ)) • (Yᴴ * Y) := by
    unfold Z
    rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_mul,ht,Complex.star_def,
      map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_smul,sub_neg_eq_add,
      Matrix.add_mul,Matrix.mul_assoc,Matrix.smul_mul,← Matrix.mul_smul,
      ← Matrix.mul_add,he,Matrix.mul_smul]
  have hi : normalizedHS Zᴴ = normalizedHS Z := by rw [normalizedHS,normalizedHS,hn_adjoint]
  have h := norm_tauA_mul_le Zᴴ X
  rw [hi,hz,tauA_smul,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs] at h
  have hr : normalizedHS Y^2 ≤ ‖tauA (Yᴴ * Y)‖ := by
    rw [normalizedHS_sq]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h' := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hr (abs_nonneg δ)).trans h) 2
  rw [mul_pow,sq_abs,mul_pow,hh] at h'
  rcases (sq_nonneg (normalizedHS Y)).eq_or_lt with hy | hy
  · rw [←hy,mul_zero]; positivity
  apply le_of_mul_le_mul_left _ hy
  linear_combination h'

variable {A B U : Matrix ι ι ℂ} {u v s : ℝ}

/-- Testing the exchange identity before inverting it preserves a
lower bound even if the total spin has a zero eigenvalue. -/
theorem Exchange.lower (he : Exchange A B U u v) (hu : Uᴴ * U = 1)
    (ha : Aᴴ = A) (hb : Bᴴ = B) (hA : A*A = ((s:ℂ)^2) • 1) (hB : B*B = ((s:ℂ)^2) • 1)
    (hγ : 0 ≤ γ) (hc : normalizedHS (A*B-B*A)^2 = γ*normalizedHS (A-B)^2) :
    (u-v)^2*normalizedHS (A-B)^2 ≤ (γ+(u-v)^2)*normalizedHS (Uᴴ*A*U-B)^2 := by
  have h := he.equation hu hA hB
  rw [sub_self,zero_smul,zero_add] at h
  apply skew_lower (by rw [conjTranspose_add,ha,hb]) hγ _ h
  have hx : (A+B)*(A-B) = -(A*B-B*A) := by
    rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,hA,hB]
    abel
  rw [hx]
  rw [normalizedHS_sq,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  rw [normalizedHS_sq] at hc
  exact hc

end Kpz.Profile.Cut.Contact
