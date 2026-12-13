module

public import Kpz.Profile.WaveSquareIdeal
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Centering the random involution

The operator-valued expectations in the circle evolution only involve
quadratic polynomials. After subtracting the mean, the linear terms
integrate to zero. Both remaining errors belong to the Hilbert--Schmidt
ideal even when the involutions themselves do not.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.HilbertIdeal

open Schur

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] (I : HilbertIdeal E A)

/-- The Hilbert--Schmidt embedding is continuous for the operator norm. -/
def inclusion : E →L[ℝ] A :=
  I.op.mkContinuous 1 (fun X => by simpa using I.bound X)

@[simp]
theorem inclusion_apply (X : E) : I.inclusion X = I.op X := rfl

lemma left_bilin :
    IsBoundedBilinearMap ℝ (fun p : A × E => I.left p.1 p.2) where
  add_left _ _ _ := I.faithful (by simp only [I.op_left,map_add,add_mul])
  smul_left _ _ _ := I.faithful (by simp only [I.op_left,map_smul,smul_mul_assoc])
  add_right _ _ _ := I.faithful (by simp only [I.op_left,map_add,mul_add])
  smul_right _ _ _ := I.faithful (by simp only [I.op_left,map_smul,mul_smul_comm])
  bound := ⟨1,zero_lt_one,by simpa using I.norm_left⟩

lemma right_bilin :
    IsBoundedBilinearMap ℝ (fun p : A × E => I.right p.1 p.2) where
  add_left _ _ _ := I.faithful (by simp only [I.op_right,map_add,mul_add])
  smul_left _ _ _ := I.faithful (by simp only [I.op_right,map_smul,mul_smul_comm])
  add_right _ _ _ := I.faithful (by simp only [I.op_right,map_add,add_mul])
  smul_right _ _ _ := I.faithful (by simp only [I.op_right,map_smul,smul_mul_assoc])
  bound := ⟨1,zero_lt_one,fun S X => by simpa [mul_comm] using I.norm_right S X⟩

private def adMap (S : A) : E →L[ℝ] E :=
  I.left_bilin.toContinuousLinearMap S - I.right_bilin.toContinuousLinearMap S

private def sandwichMap (S : A) : E →L[ℝ] E :=
  (I.right_bilin.toContinuousLinearMap S).comp (I.left_bilin.toContinuousLinearMap S)

private def skewMap (Z : A) : E →L[ℝ] E :=
  (1/2:ℝ) • (I.sandwichMap Z - I.sandwichMap (star Z))

private lemma skewMap_apply (Z : A) (X : E) : I.skewMap Z X = I.skew Z X := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [CompleteSpace E] [CompleteSpace A] {Y : Ω → E} {F : ℝ}

/-- Squared Hilbert--Schmidt fluctuation of the random kernel around its mean. -/
structure Centered (Y : Ω → E) (μ : Measure Ω) (F : ℝ) : Prop where
  integrable : Integrable Y μ
  zero : ∫ ω, Y ω ∂μ = 0
  square : Integrable (fun ω => ‖Y ω‖ ^ 2) μ
  variance : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ F

private lemma expectation (hy : Centered Y μ F) (K : A) (q : A → A) (L : E →L[ℝ] E)
    (B : E → E) (hb : Continuous B) (C : ℝ) (hc : 0 ≤ C)
    (hbound : ∀ X, ‖B X‖ ≤ C*‖X‖^2)
    (hpoly : ∀ X, q (K + I.op X) = q K + I.op (L X) + I.op (B X)) :
    ∃ R, (∫ ω, q (K + I.op (Y ω)) ∂μ) = q K + I.op R ∧ ‖R‖ ≤ C*F := by
  have hi := hy.square.const_mul C
  have hb' : Integrable (fun ω => B (Y ω)) μ :=
    hi.mono' (hb.comp_aestronglyMeasurable hy.integrable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => hbound (Y ω))
  refine ⟨∫ ω, B (Y ω) ∂μ, ?_, ?_⟩
  · simp_rw [hpoly]
    have hi₁ := (I.inclusion.comp L).integrable_comp hy.integrable
    have hi₂ := I.inclusion.integrable_comp hb'
    have hi₃ : Integrable (fun ω => q K + (I.inclusion.comp L) (Y ω)) μ :=
      (integrable_const _).add hi₁
    change (∫ ω, q K + (I.inclusion.comp L) (Y ω) + I.inclusion (B (Y ω)) ∂μ) = _
    rw [integral_add hi₃ hi₂,integral_add (integrable_const _) hi₁,
      integral_const,(I.inclusion.comp L).integral_comp_comm hy.integrable,
      I.inclusion.integral_comp_comm hb',hy.zero,map_zero,add_zero]
    simp
  · apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono hb'.norm hi (fun ω => hbound (Y ω))).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hy.variance hc

/-- The failure of the mean operator to be an involution is controlled by
the variance of the fluctuation. -/
lemma defect (hy : Centered Y μ F) (K : A)
    (hk : (∫ ω, (K + I.op (Y ω)) * (K + I.op (Y ω)) ∂μ) = 1) :
    ∃ D, I.op D = K*K - 1 ∧ ‖D‖ ≤ F := by
  let L := I.left_bilin.toContinuousLinearMap K + I.right_bilin.toContinuousLinearMap K
  let B (X : E) := I.left (I.op X) X
  have hb : Continuous B := I.left_bilin.continuous.comp (I.inclusion.continuous.prodMk continuous_id)
  have hn (X : E) : ‖B X‖ ≤ 1*‖X‖^2 := by
    rw [one_mul,pow_two]
    exact (I.norm_left _ _).trans (mul_le_mul_of_nonneg_right (I.bound X) (norm_nonneg _))
  have he (X : E) : (K + I.op X) * (K + I.op X) = K*K + I.op (L X) + I.op (B X) := by
    change _ = K*K + I.op (I.left K X + I.right K X) + I.op (I.left (I.op X) X)
    rw [map_add,I.op_left,I.op_left,I.op_right]
    noncomm_ring
  obtain ⟨R,hR,hb⟩ := I.expectation hy K (fun T => T*T) L B hb 1 zero_le_one hn he
  refine ⟨-R,?_,by simpa using hb⟩
  rw [map_neg,← hk,hR]
  abel

/-- The quadratic fluctuation in the averaged evolution costs at most
twice its variance. -/
lemma pressure (hy : Centered Y μ F) (K Z : A) (hz : ‖Z‖ ≤ 1) (hz' : ‖star Z‖ ≤ 1) :
    ∃ R, (∫ ω, flow Z (K + I.op (Y ω)) ∂μ) = flow Z K + I.op R ∧ ‖R‖ ≤ 2*F := by
  let L := (I.adMap K).comp (I.skewMap Z) - I.adMap (rotation Z K)
  let B (X : E) := I.ad (I.op X) (I.skew Z X)
  have hb : Continuous B :=
    (I.left_bilin.continuous.comp
       (I.inclusion.continuous.prodMk (I.skewMap Z).continuous)).sub
      (I.right_bilin.continuous.comp (I.inclusion.continuous.prodMk (I.skewMap Z).continuous))
  have hn (X : E) : ‖B X‖ ≤ 2*‖X‖^2 := by
    apply (norm_sub_le _ _).trans
    have hl := (I.norm_left (I.op X) (I.skew Z X)).trans
      (mul_le_mul (I.bound X) (I.skew_norm Z X hz hz') (norm_nonneg _) (norm_nonneg _))
    have hr := (I.norm_right (I.op X) (I.skew Z X)).trans
      (mul_le_mul (I.skew_norm Z X hz hz') (I.bound X) (norm_nonneg _) (norm_nonneg _))
    linarith only [hl,hr]
  apply I.expectation hy K (flow Z) L B hb 2 (by norm_num) hn
  intro X
  change flow Z (K + I.op X) = flow Z K +
    I.op (I.ad K (I.skew Z X) - I.ad (rotation Z K) X) +
    I.op (I.ad (I.op X) (I.skew Z X))
  rw [map_sub,I.op_ad,I.op_ad,I.op_ad,I.op_skew,flow_bracket,flow_bracket]
  simp only [bracket,rotation,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,
    mul_add,add_mul,smul_add,smul_sub]
  abel

end Kpz.Profile.UniformColour.Certificate.Square.HilbertIdeal
