module

public import Mbl.Limits.Frequency
public import Mbl.Limits.Escape

/-!
# Trace memory and the order of limits

For a tested vector, pointwise-in-time convergence of the finite
orbits gives weak convergence of the frequency laws. The amount of
mass escaping from exactly zero frequency is then measured by two
punctured-window limits and by the displacement of the conserved
components.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

/-- The frequency window contains strictly positive absolute
frequencies below w. -/
abbrev band (ν : ProbabilityMeasure ℝ) (w : ℝ) : ℝ := window 0 ν w

lemma band_eq (ν : ProbabilityMeasure ℝ) (w : ℝ) :
    band ν w = (ν : Measure ℝ).real {x | 0 < |x| ∧ |x| < w} := by
  unfold band window
  congr 1
  ext x
  simp [Metric.mem_ball, abs_pos, and_comm]

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : ℕ → Dynamics E} {D : Dynamics E} {x : E}
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

/-- The three loss formulas and both tests for equality of limits.
All projections here are onto the invariant subspaces. -/
structure MemoryLimits (F : ℕ → Dynamics E) (D : Dynamics E) (x : E)
    (μ : ℕ → ProbabilityMeasure ℝ) : Prop where
  identity : Tendsto (fun n => ‖(F n).conserved x - D.conserved x‖ ^ 2 -
    (D.memory x - (F n).memory x)) atTop (𝓝 0)
  upper : Tendsto (fun w => limsup (fun n => band (μ n) w) atTop) (𝓝[>] 0)
    (𝓝 (D.memory x - liminf (fun n => (F n).memory x) atTop))
  lower : Tendsto (fun w => liminf (fun n => band (μ n) w) atTop) (𝓝[>] 0)
    (𝓝 (D.memory x - limsup (fun n => (F n).memory x) atTop))
  uniform : Tendsto (fun w => ⨆ n, band (μ n) w) (𝓝[>] 0)
    (𝓝 (D.memory x - liminf (fun n => (F n).memory x) atTop))
  projection : Tendsto (fun n => (F n).memory x) atTop (𝓝 (D.memory x)) ↔
    Tendsto (fun n => (F n).conserved x) atTop (𝓝 (D.conserved x))
  no_escape : Tendsto (fun n => (F n).memory x) atTop (𝓝 (D.memory x)) ↔
    Tendsto (fun w => ⨆ n, band (μ n) w) (𝓝[>] 0) (𝓝 0)

/-- An arbitrary sequence of strongly continuous unitary groups
with convergence only on the orbit under test. -/
theorem Converges.memory_limits (h : Converges F D x) (hf : ∀ n, (F n).HasLaw x (μ n))
    (hd : D.HasLaw x ν) : MemoryLimits F D x μ := by
  have hw := h.weak hf hd
  refine ⟨h.loss_identity, ?_, ?_, ?_, h.memory_iff_conserved, ?_⟩ <;>
    simp_rw [hd.memory_eq_atom, fun n => (hf n).memory_eq_atom]
  · exact loss_sup hw 0
  · exact loss_inf hw 0
  · exact loss_uniform hw 0
  · exact mass_iff_uniform hw 0

end Dynamics

end Mbl.Limits
