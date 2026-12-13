import Kpz.Profile.WaveDerivative

/-!
# Integrating the real Poisson exponent

The bound uses only the absolute values of the sampling weights.
In particular a rapidity cutoff can only decrease this upper bound.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell
open scoped NNReal

variable {C : Cutoff} {B M N U x t L k α ε H : ℝ}

namespace JointRows

variable {J : JointRows hS q Q κ}

variable [IsMarkovKernel κ] {X : Type*} [MeasurableSpace X]
  {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν] {F : ℝ × Ω → X → ℂ}

theorem poisson_control (hk : J.Good k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ M) (hn : 1 ≤ N)
    (hf : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (he : ∀ p, poissonLoss r ν (F p) ≤
      |x| * N^2 * J.damping C 0 M p + |t| * N^3 * J.damping C 1 M p) :
    Integrable (fun z => poissonLoss r ν (F (k,z))) (κ k) ∧
    (∫ z, poissonLoss r ν (F (k,z)) ∂κ k) ≤
      H * Dk k^2 * (|x| * N^2 * M^2 + |t| * N^3 * M) := by
  obtain ⟨ha,ha'⟩ := J.damping_mean hk hb hm 0
  obtain ⟨hb,hb'⟩ := J.damping_mean hk hb hm 1
  simp only [Fin.val_zero,pow_zero,div_one] at ha'
  simp only [Fin.val_one,pow_one] at hb'
  have hm' := positive_scale hm
  have hv : Measurable (fun p => ∫ y, F p y ∂ν) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hv' : Measurable (fun z => poissonLoss r ν (F (k,z))) :=
    (measurable_const.mul (measurable_const.sub hv.re)).comp measurable_prodMk_left
  have hi := (ha.const_mul (|x| * N^2)).add (hb.const_mul (|t| * N^3))
  have hi' : Integrable (fun z => poissonLoss r ν (F (k,z))) (κ k) := by
    refine hi.mono' hv'.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (poissonLoss_nonneg r ν (hu _))]
    exact he _
  refine ⟨hi',(integral_mono hi' hi (fun z => he _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ |x| * N^2))
    (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ |t| * N^3))).trans
  calc
    _ = densityConstant d B * windowConstant d ^ 2 * Dk k^2 *
        (|x| * N^2 * M^2 + |t| * N^3 * M) := by field_simp
    _ ≤ _ := by gcongr; exact hc.loss

lemma low_loss_bound (hc : 1 ≤ H) (he : 0 < ε) (hu : ε < 1/4) (hn : 1 ≤ N)
    (x t k : ℝ) :
    H * Dk k^2 * (|x| * N^2 * (ε*N)^2 + |t| * N^3 * (ε*N)) ≤
      H*(1+|x|+|t|) * Dk k^2 * N^4 * ε := by
  calc
    _ = H * Dk k^2 * N^4 * ε * (ε*|x|+|t|) := by ring
    _ ≤ H * Dk k^2 * N^4 * ε * (1+|x|+|t|) := by
      gcongr
      nlinarith [abs_nonneg x]
    _ = _ := by ring

end JointRows

end Kpz.Profile.Cut
