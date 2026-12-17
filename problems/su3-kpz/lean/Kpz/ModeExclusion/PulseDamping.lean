import Kpz.ModeExclusion.PulseZone

/-!
# The time factor in the low-momentum estimate

In a short interval both the phase defect and the real damping
are proportional to its duration. No additive constant is paid per
time subdivision.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}

open JointRows
variable {k : ℝ} {X : Type*} [MeasurableSpace X]
    {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {F : ℝ × Ω → X → ℂ}

lemma time_loss (hk : J.Good k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ ε*N) (hn : 1 ≤ N)
    (hf : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (he : ∀ p, poissonLoss r ν (F p) ≤
      |(0:ℝ)| * N^2 * J.damping C 0 (ε*N) p + |t| * N^3 * J.damping C 1 (ε*N) p) :
    Integrable (fun z => poissonLoss r ν (F (k,z))) (κ k) ∧
    (∫ z, poissonLoss r ν (F (k,z)) ∂κ k) ≤
      H*|t| *N^4*ε*Dk k^2 := by
  obtain ⟨h,h'⟩ := poisson_control hk hb hc hm hn hf hu he
  exact ⟨h,h'.trans_eq (by rw [abs_zero];ring)⟩

theorem time_discrepancy (g : J.Derivative C L (ε*N) N k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hk : J.Regular k) (hm : 4 ≤ ε*N) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) (he : 0 < ε)
    (hf : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (hr : ∀ p, poissonLoss r ν (F p) ≤
      |(0:ℝ)| * N^2 * J.damping C 0 (ε*N) p + |t| * N^3 * J.damping C 1 (ε*N) p) :
    |conditionalError κ (J.coordinates C (ε*N) N r ν F) N 0 t k| ≤
      2*H*|t| *N^4*ε*log (2*N)^7*Dk k^2 + H*|t| *N^(-120:ℝ) := by
  obtain ⟨hi,hb'⟩ := g.scaled_time hb hc hk hm hn hl
  obtain ⟨hj,he'⟩ := time_loss hk.1 hb hc hm hn hf hu hr
  rw [conditionalError_eq (J.coordinates_measurable C (ε*N) N hf),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi.const_mul |t|).add hj) (.of_forall fun z => ?_)).trans ?_
  · have ha := angle_bounds (a:=t*(N^3*J.ω (k,z))) (b:=t*(N^3*J.band C 1 (ε*N) (k,z)))
      (poissonLoss_nonneg r ν (hu (k,z)))
    simp only [errorAngle,chargeAngle,bandAngle,coordinates,zero_mul,zero_add,Pi.add_apply]
    rw [Real.norm_of_nonneg ha.1]
    refine ha.2.2.2.1.trans_eq ?_
    rw [←mul_sub,abs_mul,mul_comm (J.ω _)]
  rw [integral_add' (hi.const_mul _) hj,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb' (abs_nonneg t)) he').trans ?_
  have hh := hc.one
  have he₁ := le_mul_of_one_le_right
    (show 0 ≤ H*|t| *N^4*ε*Dk k^2 by positivity) (one_le_pow₀ hl (n:=7))
  linarith only [he₁]

end Kpz.ModeExclusion
