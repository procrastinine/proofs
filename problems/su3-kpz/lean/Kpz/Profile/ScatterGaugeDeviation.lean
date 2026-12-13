import Kpz.Profile.ScatterGaugeSampled

/-!
# Relative costs of successive approximations

For contractions a and b the square roots of 1−Re a, 1−Re b and
1−Re(ab) satisfy the triangle inequality. We use its weighted square
so the factor paid on the finer approximation stays close to one.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N C x t k K : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]

def deviation (A : ℝ × Ω → ℂ) (p : ℝ × Ω) := (1 - (A p).re) / Dk p.1^2

def expense (κ : Kernel ℝ Ω) (N : ℝ) (A : ℝ × Ω → ℂ) :=
  (∫ p, deviation A p ∂brillouin ⊗ₘ κ) / N^2

lemma meanProduct_bound (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (hu : ∀ p x, ‖F p x‖ = 1) (p : ℝ × Ω) : ‖meanProduct r ν F p‖ ≤ 1 :=
  (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
    (.of_forall fun s => (norm_sampleProduct (hu p) s).le)).trans_eq (by simp)

lemma loss_upper {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖1-z‖^2 ≤ 2*(1-z.re) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    one_mul,Complex.conj_re]
  nlinarith only [hz,norm_nonneg z]

lemma loss_pair {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    1-(a*b).re ≤ 2*((1-a.re)+(1-b.re)) ∧
    1-a.re ≤ 17*(1-(a*b).re)+(17/16)*(1-b.re) := by
  have he : ((1-a)*(1-b)).re = 1-a.re-b.re+(a*b).re := by
    rw [show (1-a)*(1-b) = 1-a-b+a*b by ring,Complex.add_re,Complex.sub_re,
      Complex.sub_re,Complex.one_re]
  have h := Complex.abs_re_le_norm ((1-a)*(1-b))
  rw [he,norm_mul,abs_le] at h
  constructor
  · nlinarith only [h.1,loss_upper ha,loss_upper hb,sq_nonneg (‖1-a‖-‖1-b‖)]
  · nlinarith only [h.2,loss_upper ha,loss_upper hb,sq_nonneg (16*‖1-a‖-17*‖1-b‖)]

theorem expense_pair {A B : ℝ × Ω → ℂ}
    (ha : ∀ p, ‖A p‖ ≤ 1) (hb : ∀ p, ‖B p‖ ≤ 1)
    (hi : Integrable (deviation A) (brillouin ⊗ₘ κ))
    (hj : Integrable (deviation B) (brillouin ⊗ₘ κ))
    (hk : Integrable (deviation (A*B)) (brillouin ⊗ₘ κ)) (N : ℝ) :
    expense κ N (A*B) ≤ 2*(expense κ N A+expense κ N B) ∧
    expense κ N A ≤ 17*expense κ N (A*B)+(17/16)*expense κ N B := by
  have h₁ : deviation (A*B) ≤ fun p => 2*(deviation A p+deviation B p) := by
    intro p
    simp only [deviation,Pi.mul_apply]
    rw [←add_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (loss_pair (ha p) (hb p)).1 (sq_nonneg _)
  have h₂ : deviation A ≤ fun p => 17*deviation (A*B) p+(17/16)*deviation B p := by
    intro p
    simp only [deviation,Pi.mul_apply]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (loss_pair (ha p) (hb p)).2 (sq_nonneg _)
  unfold expense
  constructor
  · rw [←add_div,←mul_div_assoc,←integral_add hi hj,←integral_const_mul]
    exact div_le_div_of_nonneg_right (integral_mono hk ((hi.add hj).const_mul _) h₁) (sq_nonneg _)
  · rw [←mul_div_assoc,←mul_div_assoc,←add_div,←integral_const_mul,←integral_const_mul,
      ←integral_add (hk.const_mul _) (hj.const_mul _)]
    exact div_le_div_of_nonneg_right (integral_mono hi
      ((hk.const_mul _).add (hj.const_mul _)) h₂) (sq_nonneg _)

lemma expected_cost (hf : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (p : ℝ × Ω) :
    (∫ s, productCost F s p ∂sampleLaw r ν) = deviation (meanProduct r ν F) p := by
  have hm : Measurable (F p) := hf.comp measurable_prodMk_left
  unfold productCost deviation meanProduct
  rw [integral_div,poisson_cost r ν hm (hu p),poisson_product r ν hm (hu p),Complex.exp_re]
  let w := ∫ v, F p v ∂ν
  have hre : ((r:ℂ)*(w-1)).re = -poissonLoss r ν (F p) := by
    simp [w,poissonLoss,Complex.mul_re]
    ring
  have him : ((r:ℂ)*(w-1)).im = (r:ℝ)*w.im := by simp [Complex.mul_im]
  rw [hre,him]

theorem expense_law (h : RowBound N C κ F) (r : ℝ≥0) (ν : Measure X)
    [IsProbabilityMeasure ν] :
    Integrable (deviation (meanProduct r ν F)) (brillouin ⊗ₘ κ) ∧
    expense κ N (meanProduct r ν F) = (∫ s, quantumCost N κ F s ∂sampleLaw r ν) := by
  have hi := h.joint_integrable r ν
  have he : deviation (meanProduct r ν F) =
      (fun p => ∫ s, productCost F s p ∂sampleLaw r ν) :=
    (funext (expected_cost h.measurable h.unit r ν)).symm
  unfold expense quantumCost
  rw [he,integral_div]
  exact ⟨hi.integral_prod_right,congrArg (· /N^2)
    ((integral_prod_symm _ hi).symm.trans (integral_prod _ hi))⟩

lemma relative_deviation (h : PhaseCoordinates r ν κ F Z x t)
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p j, ‖F p j‖ = 1) (N : ℝ) :
    relativeCost Z N x t =ᵐ[brillouin ⊗ₘ κ] deviation
      (fun p => Angle.unit (-chargeAngle N x t p.1 (Z p))*meanProduct r ν F p) := by
  filter_upwards [h.2] with p hp
  let a := chargeAngle N x t p.1 (Z p)
  let w := ∫ v, F p v ∂ν
  have hf : Measurable (F p) := hm.comp measurable_prodMk_left
  have hre : ((((-a:ℝ):ℂ)*Complex.I)+(r:ℂ)*(w-1)).re = -poissonLoss r ν (F p) := by
    simp [w,poissonLoss,Complex.mul_re]
    ring
  have him : ((((-a:ℝ):ℂ)*Complex.I)+(r:ℂ)*(w-1)).im = -(a-(r:ℝ)*w.im) := by
    simp [Complex.mul_im]
    ring
  simp only [relativeCost,errorAngle,deviation,meanProduct,Angle.unit,bandAngle]
  rw [poisson_product r ν hf (hu p),←Complex.exp_add,Complex.exp_re,hre,him,cos_neg,hp.1,hp.2]

end Kpz.Profile.Gauge
