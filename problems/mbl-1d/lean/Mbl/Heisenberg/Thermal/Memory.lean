module

public import Mbl.Heisenberg.Thermal.Gibbs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Memory from a nearly conserved observable in finite volume

The bound below needs only an operator norm estimate for the trial
observable and its commutator. Its overlap with the probe uses the actual
Gibbs state at the specified inverse temperature. Pointwise convergence
of the connected correlation then passes the bound to the line.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Mbl.Memory Mbl.Limits Mbl.Counting Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology

variable {K : Type*} [Fintype K] [DecidableEq K] {G X A : Matrix K K ℂ}
variable {β T f R d : ℝ}

/-- The trial may depend on both the sample and the observation scale. -/
def Trial (G : Matrix K K ℂ) (β : ℝ) (X : Matrix K K ℂ) (f R d : ℝ) : Prop :=
  ∃ A : Matrix K K ℂ, ‖A‖ ≤ R ∧ ‖G * A - A * G‖ ≤ d ∧
    f ≤ ‖gibbs G β (star A * centered G β X)‖

theorem Trial.memory [Nonempty K] (h : Trial G β X f R d)
    (hG : IsSelfAdjoint G) (hX : IsSelfAdjoint X) (hx : ‖X‖ ≤ 1)
    (hf : 0 < f) (hR : 0 < R) (hT : 0 < T) (hsmall : 4 * d * T ≤ f) :
    f^2 / (4 * R^2) ≤ triangular (correlation G β X) T := by
  obtain ⟨A,hA,hd,ho⟩ := h
  rw [correlation_eq hG hX, Block.triangular_mean]
  refine Dynamics.slow_mean (vector_derivative hG β A) hT hf (by positivity)
    (pow_le_pow_left₀ (norm_nonneg _) ((vector_norm_le G β A).trans hA) 2) ?_ ?_
  · rwa [vector_inner hG]
  have hv : ‖vector G β (Complex.I • (G * A - A * G))‖ ≤ d := by
    apply (vector_norm_le _ _ _).trans
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hd
  have hz := (vector_norm_le G β _).trans (centered_norm_le hG β hx)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hv hT.le) hz (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hd) hT.le)).trans (by linarith)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {Λ : ι → Finset ℤ} {W : ℝ} {ω : ℤ → ℝ} {c : ℝ → ℝ}

/-- Real connected thermal spin correlation in a box. -/
def finite (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :=
  correlation (H Λ W ω) β (Z Λ 0)

theorem triangular_tendsto
    (h : ∀ t, Tendsto (fun j => finite (Λ j) W ω β t) l (𝓝 (c t))) (T : ℝ) :
    Tendsto (fun j => triangular (finite (Λ j) W ω β) T) l (𝓝 (triangular c T)) := by
  have hw : Continuous (fun t : ℝ => 2*(T-t)/T^2) := by fun_prop
  have hc (j : ι) : Continuous (finite (Λ j) W ω β) :=
    continuous_correlation (H_selfAdjoint _ _ _) (Z_selfAdjoint _ _) _
  unfold triangular
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => |2*(T-t)/T^2| * 4)
    (Eventually.of_forall fun j => (hw.mul (hc j)).aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun t _ => ?_)
    ((hw.abs.mul continuous_const).intervalIntegrable _ _) (Eventually.of_forall fun t _ => ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (correlation_bound (H_selfAdjoint _ _ _)
      (Z_selfAdjoint _ _) β (Z_norm_le _ _) t) (abs_nonneg _)
  · exact tendsto_const_nhds.mul (h t)

theorem limit_memory [l.NeBot]
    (h : ∀ t, Tendsto (fun j => finite (Λ j) W ω β t) l (𝓝 (c t)))
    (htrial : ∀ᶠ j in l, Trial (H (Λ j) W ω) β (Z (Λ j) 0) f R d)
    (hf : 0 < f) (hR : 0 < R) (hT : 0 < T) (hsmall : 4 * d * T ≤ f) :
    f^2 / (4 * R^2) ≤ triangular c T := by
  apply ge_of_tendsto (triangular_tendsto h T)
  filter_upwards [htrial] with j hj
  exact hj.memory (H_selfAdjoint _ _ _) (Z_selfAdjoint _ _) (Z_norm_le _ _) hf hR hT hsmall

end Mbl.Heisenberg.Thermal
