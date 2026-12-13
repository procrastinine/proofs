import Kpz.Profile.WaveInnovation

/-!
# Gram bounds for comparing two real rows

The difference of the two innovations has no correlations with its
nonzero translates. Its variance is controlled by that of the cut
difference and the change in the multiplier.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


structure Predicted (W : ℝ) (a : Hs d) : Prop where
  width : 1 ≤ W
  left : a ∈ HL (Iic 0)
  predict : ∀ y ∈ HL (Iic 0), (W:ℂ) * ⟪Sh (-1) y,a⟫_ℂ = ((W:ℂ)-1)*⟪y,a⟫_ℂ

namespace Predicted

variable {W V K : ℝ} {a b : Hs d}


lemma orthogonal (ha : Predicted W a) (hb : Predicted V b) (m : ℕ) (hm : 0 < m) :
    ⟪innovation W a,Sh (-(m:ℤ)) (innovation V b)⟫_ℂ = 0 :=
  innovation_shift (innovation_left _ hb.left) ha.predict hm

lemma orthogonal_sub (ha : Predicted W a) (hb : Predicted V b) (m : ℕ) (hm : 0 < m) :
    ⟪innovation W a - innovation V b,
      Sh (-(m:ℤ)) (innovation W a - innovation V b)⟫_ℂ = 0 := by
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,ha.orthogonal ha m hm,
    hb.orthogonal hb m hm,ha.orthogonal hb m hm,hb.orthogonal ha m hm]
  ring

lemma real_pair (ha : Predicted W a) (hb : Predicted V b) :
    (⟪innovation W a,innovation V b⟫_ℂ).re = (W+V-1)*(⟪a,b⟫_ℂ).re := by
  rw [innovation_pair ha.left hb.left ha.predict hb.predict, Complex.conj_ofReal,
    ← Complex.ofReal_add,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.re_ofReal_mul]

lemma variance (ha : Predicted W a) :
    ‖innovation W a‖^2 = (W+W-1)*‖a‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ) a]
  exact ha.real_pair ha

lemma variance_sub (ha : Predicted W a) (hb : Predicted V b) :
    ‖innovation W a - innovation V b‖^2 =
      (W+V-1)*‖a-b‖^2 + (W-V)*(‖a‖^2-‖b‖^2) := by
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),ha.variance,hb.variance]
  change _ - 2 * (⟪innovation W a,innovation V b⟫_ℂ).re + _ =
    _ * (_ - 2 * (⟪a,b⟫_ℂ).re + _) + _
  rw [ha.real_pair hb]
  ring

lemma cross_term (t : ℝ) {B : ℝ} (hB : B^2 ≤ K*V) (hV : 0 < V) (W : ℝ) :
    2*|W-V| *B*t ≤ K*(W-V)^2 + V*t^2 := by
  apply le_of_mul_le_mul_right _ hV
  have h := mul_le_mul_of_nonneg_left hB (sq_nonneg |W-V|)
  have h' := sq_nonneg (|W-V| *B - V*t)
  rw [sq_abs] at h
  have h'' : (|W-V| *B)^2 = (W-V)^2*B^2 := by rw [mul_pow,sq_abs]
  linarith [show 0 ≤ (|W-V| *B)^2 - 2*|W-V| *B*V*t + (V*t)^2 by linarith]

lemma variance_sub_le (ha : Predicted W a) (hb : Predicted V b) (hK : ‖b‖^2 ≤ K*V) :
    ‖innovation W a - innovation V b‖^2 ≤ 3*(W+V)*‖a-b‖^2 + K*(W-V)^2 := by
  have hw : 0 ≤ W := zero_le_one.trans ha.width
  have hv : 0 < V := zero_lt_one.trans_le hb.width
  have ht : |‖a‖-‖b‖| ≤ ‖a-b‖ := abs_norm_sub_norm_le _ _
  have ht' : ‖a‖+‖b‖ ≤ ‖a-b‖ + 2*‖b‖ := by linarith [(le_abs_self _).trans ht]
  have hd : |W-V| ≤ W+V := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₀ : (W-V)*(‖a‖^2-‖b‖^2) ≤ |W-V| * (‖a-b‖+2*‖b‖) * ‖a-b‖ := by
    rw [sq_sub_sq,← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖a‖+‖b‖)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht' (abs_nonneg _)) ht
      (abs_nonneg _) (by positivity)
  rw [ha.variance_sub hb]
  linarith [cross_term ‖a-b‖ hK hv W,
    mul_le_mul_of_nonneg_right hd (sq_nonneg ‖a-b‖),
    mul_nonneg hw (sq_nonneg ‖a-b‖),sq_nonneg ‖a-b‖]

end Predicted
end Kpz.Profile.Cut
