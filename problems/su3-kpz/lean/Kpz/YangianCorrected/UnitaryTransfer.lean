import Kpz.YangianCorrected.MarkedSize

/-!
# Passing the train relation to a unitary

Taking the Hermitian part of each end term preserves the train error
bound. This allows us to take end derivatives before the unitarization.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Window
variable {A : Type} [CStarAlgebra A]

def herm (X : A) : A := (2:ℂ)⁻¹ • (X + star X)

lemma herm_fixed (X : A) : star (herm X) = herm X := by
  simp [herm,star_smul,add_comm]

lemma herm_norm (X : A) : ‖herm X‖ ≤ ‖X‖ := by
  rw [herm,norm_smul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [norm_add_le X (star X),norm_star X]

lemma herm_add (X Y : A) : herm (X + Y) = herm X + herm Y := by
  rw [herm,herm,herm,star_add,add_add_add_comm,smul_add]

lemma herm_eq {X : A} (h : star X = X) : herm X = X := by
  rw [herm,h,← two_smul ℂ,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

lemma herm_train (U : unitary A) (X Y : A) :
    ‖(U:A) * herm X - herm Y * U‖ ≤ ‖(U:A) * X - Y * U‖ := by
  rw [← CStarRing.norm_mul_coe_unitary _ U⁻¹,
    ← CStarRing.norm_mul_coe_unitary ((U:A) * X - Y * U) U⁻¹]
  have he (Z W : A) :
      ((U:A) * Z - W * U) * (U⁻¹ : unitary A) = (U:A) * Z * star (U:A) - W := by
    rw [sub_mul,mul_assoc W,← Submonoid.coe_mul,mul_inv_cancel,Submonoid.coe_one,mul_one]
    rfl
  rw [he,he]
  refine le_trans (le_of_eq ?_) (herm_norm ((U:A) * X * star (U:A) - Y))
  congr 1
  simp only [herm,star_sub,star_mul,star_star,mul_smul_comm,smul_mul_assoc,← smul_sub]
  congr 1
  noncomm_ring

variable {X H P Q C E : A} {δ ε T : ℝ}

lemma approximate_train (U : unitary A) (hh : star H = H)
    (hx : (X : A) * (H+P) = (H+Q) * X)
    (hu : ‖(U:A) - X‖ ≤ δ) (hp : ‖P - C‖ ≤ ε) (hq : ‖Q - E‖ ≤ ε)
    (ht : ‖H+P‖ + ‖H+Q‖ ≤ T) :
    ‖(U:A) * (H+herm C) - (H+herm E) * U‖ ≤ δ*T + 2*ε := by
  have hu' := (norm_nonneg _).trans hu
  have he := herm_train U (H+C) (H+E)
  rw [herm_add,herm_add,herm_eq hh] at he
  refine he.trans ?_
  have h₁ : ‖(U:A) * (H+P) - (H+Q) * U‖ ≤ δ*T := by
    have hstep : (U:A) * (H+P) - (H+Q) * U =
        ((U:A) - X) * (H+P) - (H+Q) * ((U:A) - X) := by
      rw [sub_mul,mul_sub,hx]
      abel
    rw [hstep]
    refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    rw [mul_comm ‖H+Q‖,← mul_add]
    exact mul_le_mul hu ht (by positivity) hu'
  have h₂ : (U:A) * (H+C) - (H+E) * U =
      ((U:A) * (H+P) - (H+Q) * U) - ((U:A)*(P-C) - (Q-E)*(U:A)) := by noncomm_ring
  rw [h₂,two_mul]
  refine (norm_sub_le ..).trans (add_le_add h₁ ((norm_sub_le ..).trans ?_))
  rw [CStarRing.norm_coe_unitary_mul,CStarRing.norm_mul_coe_unitary]
  exact add_le_add hp hq

end Kpz.Yangian.Corrected.Window
