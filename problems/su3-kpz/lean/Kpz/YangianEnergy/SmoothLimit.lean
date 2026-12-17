module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Differentiating limits with uniform directional estimates

A uniform bound on all unit vectors controls the operator norm
of a derivative. When successive errors decay geometrically,
these derivatives converge locally uniformly and may be passed
through the limit.
-/
@[expose] public section
noncomputable section

open Filter Set Topology Metric

namespace Kpz.Yangian.Thermodynamic



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative_limit {f : ℕ → E → ℝ} {u : E → ℝ}
    (hf : ∀ n, Differentiable ℝ (f n))
    (hu : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hg : ∀ R : ℝ, 0 < R → ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧
      ∀ᶠ n in atTop, ∀ x v : E, ‖x‖ ≤ R → ‖v‖ ≤ 1 →
        |fderiv ℝ (f (n+1)) x v - fderiv ℝ (f n) x v| ≤ C*q^n) :
    Differentiable ℝ u ∧
      ∀ x v : E, Tendsto (fun n => fderiv ℝ (f n) x v) atTop (𝓝 (fderiv ℝ u x v)) := by
  let G := fun n => fderiv ℝ (f n)
  let D := fun n x => G (n+1) x - G n x
  let g := fun x => (∑' n, D n x) + G 0 x
  have main (x : E) : HasFDerivAt u (g x) x ∧ Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
    let R := ‖x‖+1
    obtain ⟨C,q,hc,hp,hr,he⟩ := hg R (by unfold R; positivity)
    have hx : x ∈ ball (0:E) R := mem_ball_zero_iff.mpr (lt_add_one _)
    have hd : ∀ᶠ n : ℕ in atTop, ∀ z ∈ ball (0:E) R, ‖D n z‖ ≤ C*q^n := by
      filter_upwards [he] with n hn z hz
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
      intro v hv
      rw [Real.norm_eq_abs]
      exact hn z v (mem_ball_zero_iff.mp hz).le hv.le
    have hv := tendstoUniformlyOn_tsum_nat_eventually
      ((summable_geometric_of_lt_one hp.le hr).mul_left C) hd
    have ht : TendstoUniformlyOn G g atTop (ball (0:E) R) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε] with n hn z hz
      have h := hn z hz
      rw [show ∑ i ∈ Finset.range n, D i z = G n z - G 0 z from
        Finset.sum_range_sub (fun i => G i z) n, dist_eq_norm] at h
      rw [dist_eq_norm]
      unfold g
      convert h using 2
      abel
    refine ⟨hasFDerivAt_of_tendstoUniformlyOn isOpen_ball ht
      (fun n z _ => (hf n z).hasFDerivAt) (fun z _ => hu z) hx, ht.tendsto_at hx⟩
  refine ⟨fun x => (main x).1.differentiableAt,?_⟩
  intro x v
  rw [(main x).1.fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp (main x).2

end Kpz.Yangian.Thermodynamic
