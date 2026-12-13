module

public import Squeezing.IsingDegree

@[expose] public section

/-!
# The number of bonds needed to sustain the slope
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

variable {d : Angles N} {V W h c : ℝ}
namespace Budget
variable (H : Budget d u v c h x a)
include H

theorem strength : h^2 ≤ d.strength := by
  rw [Angles.strength,le_div_iff₀ (Nat.cast_pos.mpr H.size : (0:ℝ)<N),mul_comm]
  exact H.mass_ge

theorem predicted :
    ∃ w : ℝ, w^2+v^2=1 ∧ w^2*d.strength+(w*(a*d.responseMean)+v)^2 ≤ (x*h)^2 := by
  obtain ⟨w,rfl,hw,hcost⟩ := H.projected
  refine ⟨w,hw,?_⟩
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (d.error (a*w) v)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    at ht
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr H.size
  have he : ∑ i, d.error (a*w) v i = N*((a*w)*d.responseMean+v) := by
    simp only [Angles.error,Angles.responseMean,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [he] at ht
  have hl : N*d.strength = d.mass := mul_div_cancel₀ _ hn.ne'
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  linarith only [ht,mul_le_mul_of_nonneg_left hcost hn.le,
    congrArg (fun a : ℝ => N*w^2*a) hl]

theorem determinant :
    1 ≤ (2 + a^2*d.degree*(1-d.strength))*x^2 := by
  have hp := H.pos
  have hs := (sq_pos_of_pos hp).trans_le H.strength
  let S := d.strength
  let B := a*d.responseMean
  obtain ⟨w,hw,hc⟩ := H.predicted
  have hl : w^2*S+(w*B+v)^2 ≤ x^2*S := by
    exact hc.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left H.strength (sq_nonneg _))
  have h₁ : S*v^2 ≤ (S+B^2)*(w^2*S+(w*B+v)^2) := by
    linarith only [sq_nonneg (w*S+B*(w*B+v))]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hl (add_nonneg hs.le (sq_nonneg _)))
  have h₃ : S+B^2 ≤ 1+a^2*d.degree*(1-S) := by
    rw [show B^2 = a^2*d.responseMean^2 from mul_pow _ _ _,mul_assoc (a^2)]
    exact add_le_add d.strength_le (mul_le_mul_of_nonneg_left (d.response_budget H.size) (sq_nonneg _))
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (mul_nonneg (sq_nonneg _) hs.le))
  have hu : w^2 ≤ x^2 := by
    apply le_of_mul_le_mul_right _ hs
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hl
  change 1 ≤ (2+a^2*d.degree*(1-S))*x^2
  apply le_of_mul_le_mul_left _ (show 0 < S from hs)
  linarith only [h₄,mul_le_mul_of_nonneg_left hu hs.le,congrArg (fun a : ℝ => S*a) hw]

end Budget

end Squeezing.Ising
