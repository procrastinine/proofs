module

public import Kpz.Profile.WaveSquareWindowBounds

/-!
# Bounds for the drift and the first increment

The averaged drift is a polynomial of degree two. Its Lipschitz constant
on a ball grows linearly with the radius, which allows one side to move
before the other in the derivative of the square.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] {A B f : R} {M h : ℝ}

lemma increment_bound (X : Rˣ) (ha : ‖A‖ ≤ M) (hm : 1 ≤ M)
    (hh : 0 ≤ h) (hb : h ≤ 1) (hu : ‖(↑X:R)-1‖ ≤ h*M)
    (hv : ‖1-(↑X⁻¹:R)‖ ≤ h*M) :
    ‖A-↑X*A*↑X⁻¹‖ ≤ 3*h*M^3 := by
  have hM := (norm_nonneg _).trans ha
  have he : A-↑X*A*↑X⁻¹ = A*(1-↑X⁻¹) - (↑X-1)*A + (↑X-1)*A*(1-↑X⁻¹) := by
    noncomm_ring
  rw [he]
  have hp := (norm_mul_le _ _).trans (mul_le_mul ha hv (norm_nonneg _) hM)
  have hq := (norm_mul_le _ _).trans (mul_le_mul hu ha (norm_nonneg _) (by positivity))
  have hj : h*M^2 ≤ h*M^3 := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hm (by decide)) hh
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hp hq))
    (triple hu ha hv)).trans ?_)
  linarith only [hj,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ h*M^3)]

lemma commutator_bound (A : R) (hf : ‖f‖ ≤ 2) :
    ‖A*f-f*A‖ ≤ 4*‖A‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hf (norm_nonneg A)]

variable [NormedAlgebra ℂ R]

lemma source_diff (n : ℕ) [NeZero n] (e : Bool)
    (hf : ‖f‖ ≤ 2) (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M) (hm : 1 ≤ M) :
    ‖source n e f A - source n e f B‖ ≤ 40*M*‖A-B‖ := by
  have hM := (norm_nonneg _).trans ha
  have hw : ‖weight n / 2‖ ≤ 1 := by
    have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hi := inv_le_one_of_one_le₀ hn
    rw [weight,norm_div,norm_pow,norm_inv,Complex.norm_natCast,Complex.norm_ofNat]
    nlinarith only [hi,inv_nonneg.mpr (by positivity : 0 ≤ (n:ℝ))]
  have h₁ : ‖A*f*A-B*f*B‖ ≤ 4*M*‖A-B‖ := by
    rw [show A*f*A-B*f*B = (A-B)*f*A + B*f*(A-B) by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (triple le_rfl hf ha) (triple hb hf le_rfl)).trans ?_)
    exact le_of_eq (by ring)
  have h₂ : ‖f*f*(A-B)-(A-B)*(f*f)‖ ≤ 8*‖A-B‖ := by
    rw [← mul_assoc (A-B)]
    refine (norm_sub_le _ _).trans
      ((add_le_add (triple hf hf le_rfl) (triple le_rfl hf hf)).trans ?_)
    exact le_of_eq (by ring)
  have h₃ : ‖principal f A - principal f B‖ ≤ 16*M*‖A-B‖+8*‖A-B‖ := by
    have he : principal f A - principal f B =
        (A*f*A-B*f*B)*f - f*(A*f*A-B*f*B) +
          (1/2:ℂ) • (f*f*(A-B)-(A-B)*(f*f)) := by
      simp only [principal,sub_mul,mul_sub,smul_sub]; abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ((commutator_bound _ hf).trans ?_) ?_)
    · linarith only [h₁]
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans h₂
  have h₄ : ‖small n f A - small n f B‖ ≤ 16*‖A-B‖ := by
    have he : small n f A - small n f B = (weight n/2) •
        (((A-B)*f-f*(A-B))*f - f*((A-B)*f-f*(A-B))) := by
      simp only [small,sub_mul,mul_sub,smul_sub]; abel
    rw [he,norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ((commutator_bound _ hf).trans ?_)
    linarith only [commutator_bound (A-B) hf]
  rw [source,source,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (b:=16*M*‖A-B‖+8*‖A-B‖) ?_ h₄).trans ?_)
  · cases e
    · exact h₃
    change ‖-principal f A - -principal f B‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev]; exact h₃
  linarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg (A-B))]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
