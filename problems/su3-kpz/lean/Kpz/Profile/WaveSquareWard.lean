module

public import Kpz.Profile.WaveSquareIncrement

/-!
# A Ward identity from finite unitary changes of variables

The two rotated projections have the same law. Their difference
is exactly a scalar multiple of a product with a fixed middle factor.
Cancelling the scalar leaves an error which tends to zero by the
third moments. No differentiation under a probability integral is
required.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → R}

structure Moments (A : Ω → R) (μ : Measure Ω) : Prop where
  finite : Integrable A μ
  third : Integrable (fun ω => ‖A ω‖^3) μ
  complement : Integrable (fun ω => ‖1 - A ω‖^3) μ

def Coupled (A : Ω → R) (P : R) (μ : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (z : ℂ) (σ τ : Ω ≃ᵐ Ω), z ≠ 0 ∧ ‖z‖ ≤ ε ∧
    MeasurePreserving σ μ μ ∧ MeasurePreserving τ μ μ ∧
    ∀ᵐ ω ∂μ, A (σ ω) - A (τ ω) = z • (A (σ ω) * P * (1 - A (τ ω)))

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] in
lemma Moments.product [IsFiniteMeasure μ] (h : Moments A μ) (P : R) :
    Integrable (fun ω => A ω * P * (1 - A ω)) μ := by
  have hm := h.finite.aestronglyMeasurable
  refine ((h.third.add (h.complement.add (integrable_const 1))).mul_const ‖P‖).mono'
    ((hm.mul_const P).mul (aestronglyMeasurable_const.sub hm)) ?_
  filter_upwards with ω
  have hy (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      s*t ≤ s^3+(t^3+1) := by
    have hr (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ x^3+1 := by
      linarith only [hx,mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+1 by linarith)]
    nlinarith only [sq_nonneg (s-t),hr s hs,hr t ht,pow_nonneg hs 3,pow_nonneg ht 3]
  apply (norm_mul_le _ _).trans
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hy _ _ (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] in
private lemma cross (C D P : R) :
    ‖C * P * (C * P * (1-D))‖ ≤ (‖C‖^3+‖1-D‖^3)*‖P‖^2 := by
  have hs (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : s^2*t ≤ s^3+t^3 := by
    rcases le_total s t with h|h
    · have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs h 2) ht
      linarith only [hp,pow_nonneg hs 3]
    have hp := mul_le_mul_of_nonneg_left h (sq_nonneg s)
    linarith only [hp,pow_nonneg ht 3]
  have he := norm_mul_le C P
  have hf := (norm_mul_le (C*P) (1-D)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  refine (norm_mul_le _ _).trans ((mul_le_mul he hf (norm_nonneg _) (by positivity)).trans ?_)
  exact (show ‖C‖ * ‖P‖ * (‖C‖ * ‖P‖ * ‖1-D‖) = ‖C‖^2 * ‖1-D‖ * ‖P‖^2 by ring).trans_le
    (mul_le_mul_of_nonneg_right (hs _ _ (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _))

variable [IsFiniteMeasure μ] {P : R}

omit [NormedAlgebra ℝ R] in
private lemma ward_bound (h : Moments A μ) {z : ℂ} {σ τ : Ω ≃ᵐ Ω} (hz : z ≠ 0)
    (hs : MeasurePreserving σ μ μ) (ht : MeasurePreserving τ μ μ)
    (he : ∀ᵐ ω ∂μ, A (σ ω) - A (τ ω) = z • (A (σ ω) * P * (1 - A (τ ω)))) :
    ‖∫ ω, A ω * P * (1-A ω) ∂μ‖ ≤ ‖z‖ *
      (((∫ ω, ‖A ω‖^3 ∂μ) + (∫ ω, ‖1-A ω‖^3 ∂μ)) * ‖P‖^2) := by
  let C := A ∘ σ
  let D := A ∘ τ
  have hi : Integrable (fun ω => C ω * P * (1-C ω)) μ :=
    hs.integrable_comp_of_integrable (h.product P)
  have hj := (hs.integrable_comp_of_integrable h.finite).sub'
    (ht.integrable_comp_of_integrable h.finite)
  have ht₁ : Integrable (fun ω => ‖C ω‖^3) μ := hs.integrable_comp_of_integrable h.third
  have ht₂ : Integrable (fun ω => ‖1-D ω‖^3) μ := ht.integrable_comp_of_integrable h.complement
  have hzero : (∫ ω, z⁻¹ • (C ω - D ω) ∂μ) = 0 := by
    rw [integral_smul,integral_sub (hs.integrable_comp_of_integrable h.finite)
      (ht.integrable_comp_of_integrable h.finite)]
    simp only [Function.comp_apply,hs.integral_comp',ht.integral_comp',sub_self,smul_zero]
  have hm : (∫ ω, A ω * P * (1-A ω) ∂μ) =
      ∫ ω, (C ω * P * (1-C ω) - z⁻¹ • (C ω - D ω)) ∂μ := by
    have hij : Integrable (fun ω => z⁻¹ • (C ω-D ω)) μ := hj.smul z⁻¹
    rw [integral_sub hi hij,hzero,sub_zero]
    exact (hs.integral_comp' (fun ω => A ω * P * (1-A ω))).symm
  rw [hm]
  have hh : Integrable (fun ω => ‖z‖ * ((‖C ω‖^3 + ‖1-D ω‖^3) * ‖P‖^2)) μ :=
    ((ht₁.add ht₂).mul_const _).const_mul _
  apply (norm_integral_le_of_norm_le hh ?_).trans_eq
  · rw [integral_const_mul,integral_mul_const,integral_add ht₁ ht₂]
    rw [show (∫ ω, ‖C ω‖^3 ∂μ) = ∫ ω, ‖A ω‖^3 ∂μ from
      hs.integral_comp' (fun ω => ‖A ω‖^3),show
      (∫ ω, ‖1-D ω‖^3 ∂μ) = ∫ ω, ‖1-A ω‖^3 ∂μ from
      ht.integral_comp' (fun ω => ‖1-A ω‖^3)]
  filter_upwards [he] with ω hω
  change C ω - D ω = z • (C ω * P * (1 - D ω)) at hω
  rw [hω,inv_smul_smul₀ hz,← mul_sub,sub_sub_sub_cancel_left,← neg_sub,
    hω,mul_neg,mul_smul_comm,norm_neg,norm_smul]
  exact mul_le_mul_of_nonneg_left (cross _ _ _) (norm_nonneg _)

omit [NormedAlgebra ℝ R] in
theorem Coupled.ward (hf : Coupled A P μ) (h : Moments A μ) :
    (∫ ω, A ω * P * (1-A ω) ∂μ) = 0 := by
  let B := ((∫ ω, ‖A ω‖^3 ∂μ) + (∫ ω, ‖1-A ω‖^3 ∂μ)) * ‖P‖^2
  let V := ∫ ω, A ω * P * (1-A ω) ∂μ
  by_contra hv
  have hp : 0 < ‖V‖ := norm_pos_iff.mpr hv
  have hb : 0 < |B|+1 := by positivity
  obtain ⟨z,σ,τ,hz,hz',hs,ht,he⟩ := hf (‖V‖ / (|B|+1)) (by positivity)
  have hu : ‖V‖ ≤ ‖z‖ * B := ward_bound h hz hs ht he
  have hx := mul_le_mul hz' (le_abs_self B) (show 0 ≤ B by
    unfold B; exact mul_nonneg (add_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity)) (sq_nonneg _)) (by positivity)
  have hy := mul_lt_mul_of_pos_left (show |B| < |B|+1 by linarith)
    (div_pos hp hb)
  rw [div_mul_cancel₀ _ hb.ne'] at hy
  exact (hu.trans hx).not_gt hy

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
