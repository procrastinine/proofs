import Kpz.Profile.ScatterGaugePhase

/-!
# Quantum translations by separated collections of marks

The conditional mean square error has two contributions. At small
momentum the first is proportional to the number of scales, while
the second is suppressed by two further powers of the momentum.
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

lemma raw_bound {U : ℝ} (h : Scales x c D B ρ) (hU : 0 ≤ U)
    (hw : ∀ i j, markDenom (x i j) ≤ U) (p : ℝ × Ω) :
    ‖raw J x c p‖^2 ≤
      4*‖totalDeviation J x (inPhase x c p.1) p‖^2 +
      4*‖totalDeviation J x (quadrature x c p.1) p‖^2 +
      2*(m*B*U*Dk p.1^2)^2 := by
  rw [raw_eq]
  have he (a b u : ℂ) {M : ℝ} (hu : ‖u‖ ≤ M) :
      ‖a + Complex.I*b + u‖^2 ≤ 4*‖a‖^2 + 4*‖b‖^2 + 2*M^2 := by
    have h₀ := norm_add_le (a+Complex.I*b) u
    have h₁ := norm_add_le a (Complex.I*b)
    rw [norm_mul,Complex.norm_I,one_mul] at h₁
    refine (pow_le_pow_left₀ (norm_nonneg _) (h₀.trans (add_le_add h₁ hu)) 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ + ‖b‖ - M),sq_nonneg (‖a‖ - ‖b‖)]
  exact he _ _ _ (h.offset_bound hU hw _)

variable [IsMarkovKernel κ]

theorem translation {U : ℝ} (h : Scales x c D B ρ) (hU : 0 ≤ U)
    (hw : ∀ i j, markDenom (x i j) ≤ U) (k : Fin n)
    (A : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ) :
    ∀ᵐ p ∂brillouin, ∀ a : Fin m → α → ℝ, Scales x a D B ρ →
      (∫ z, ‖raw A x a (p,z)‖^2 ∂κ p) ≤
        32*π*(m*B^2*(D+6*m*ρ)*n)*Dk p^2 + 2*(m*B*U*Dk p^2)^2 := by
  filter_upwards [h.simultaneous k A] with p hp
  intro a ha
  have h₀ := ha.inPhase_ok p
  have h₁ := ha.quadrature_ok p
  have hr := (h₀.total_integrable A p).const_mul 4
  have hi := (h₁.total_integrable A p).const_mul 4
  have hb := integrable_const (μ := κ p) (2*(m*B*U*Dk p^2)^2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hr.add hi).add hb) (.of_forall fun z => raw_bound A ha hU hw (p,z))).trans ?_
  rw [integral_add' (hr.add hi) hb,integral_add' hr hi,integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  linarith [hp _ h₀,hp _ h₁]

end Scales
end Kpz.Profile.Cut.Contact
