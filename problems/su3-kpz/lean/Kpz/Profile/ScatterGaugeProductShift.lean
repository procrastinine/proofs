import Kpz.Profile.ScatterGaugeLoss

/-!
# Products representing a deterministic displacement

At small momentum a finite product of signed rows on separated scales
acts on the conserved charge approximately as a translation. The bound
is quantitative in the number of scales, the total variation at each
scale and the largest spectral denominator.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

variable [IsMarkovKernel κ] {r : Fin m → α → ℤ} {U : ℝ}

lemma raw_integrable (h : Scales x c D B ρ) (hU : 0 ≤ U)
    (hw : ∀ i j, markDenom (x i j) ≤ U) (p : ℝ) :
    Integrable (fun z => ‖raw J x c (p,z)‖^2) (κ p) := by
  have hr := ((h.inPhase_ok p).total_integrable J p).const_mul 4
  have hi := ((h.quadrature_ok p).total_integrable J p).const_mul 4
  have hb := integrable_const (μ := κ p) (2*(m*B*U*Dk p^2)^2)
  refine ((hr.add hi).add hb).mono' ?_ (.of_forall fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    simp_rw [raw_eq]
    have hm (a : Mark d) := deviation_measurable J p a
    unfold totalDeviation
    fun_prop
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h.raw_bound J hU hw (p,z)

lemma amount_bound (h : Scales x (weights x r) D B ρ) : |amount x r| ≤ m*B := by
  calc
    _ ≤ ∑ _i : Fin m, B := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (h.variation i))
    _ = _ := by simp

def translationError (d n m : ℕ) (D B ρ U p : ℝ) :=
  (12*d*D*U*(m*B)+128*π*(m*B^2*(D+6*m*ρ)*n))*Dk p^2 +
    8*(m*B*U*Dk p^2)^2 + 4*(m*B*p^2)^2

theorem integer_product (h : Scales x (weights x r) D B ρ) (hU : 0 ≤ U)
    (hw : ∀ i j, markDenom (x i j) ≤ U) (k : Fin n)
    (A : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ) :
    ∀ᵐ p ∂brillouin, |p| ≤ 1 →
      (∫ z, ‖multiplier A x r (p,z) - Abel.phase (amount x r * p)‖^2 ∂κ p) ≤
        translationError d n m D B ρ U p := by
  have hl := h.loss_scaled A hU hw (S.V.herm k) (S.V.trace_T k)
    (basis_charge S k).2
  filter_upwards [h.translation hU hw k A,hl] with p hp hL hp'
  have h₁ := (loss_integrable A x r p).const_mul 4
  have h₂ := (h.raw_integrable A hU hw p).const_mul 4
  have h₃ := integrable_const (μ := κ p) (4*(amount x r*p^2)^2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((h₁.add h₂).add h₃) (.of_forall fun z => error_square A x r (p := (p,z)) hp')).trans ?_
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have ha : (amount x r*p^2)^2 ≤ (m*B*p^2)^2 := by
    rw [← sq_abs (amount x r*p^2),abs_mul,abs_of_nonneg (sq_nonneg p)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h.amount_bound
      (sq_nonneg _)) _
  unfold translationError
  linarith only [hL,hp _ h,ha]

end Scales
end Kpz.Profile.Cut.Contact
