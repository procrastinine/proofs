module

public import Mbl.Limits.LocalSpectrumMeasure
public import Mbl.Transport.Dynamics

/-!
# Divergence of the exponentially damped real correlation

The Laplace transform is positive on a closed spectral window even
when the time correlation changes sign. The power and logarithmic
lower bound on the window implies divergence as the damping tends
to zero through positive values.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

open Slow Mbl.Transport

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {η B w : ℝ}

/-- The Lorentzian is at least 1/(2w) throughout [−w,w]. -/
theorem regularized_window (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) (hw : 0 < w) :
    μ.real (Set.Icc (-w) w) * (1 / (2*w)) ≤ regularized D x w := by
  unfold regularized
  simp_rw [hμ]
  rw [laplace_transform μ hw]
  have hi : Integrable (fun ω => w / (w^2 + ω^2)) μ := by
    have h := (laplace_integrable μ hw).integral_prod_right
    simpa only [laplace_phase hw] using h
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Icc (-w) w) hi
    (Eventually.of_forall fun ω => by positivity))
  rw [← smul_eq_mul]
  refine setIntegral_ge_of_const_le measurableSet_Icc (measure_ne_top _ _) ?_ hi.integrableOn
  intro ω hω
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hω.1,hω.2]

theorem SlowWindows.regularized_lower (h : D.SlowWindows x η B μ)
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) (hw : 0 < w) (hw1 : w ≤ 1) :
    w⁻¹ * (B / loss η w⁻¹) * (1/2) ≤ regularized D x w := by
  have hb := h.band w⁻¹ ((one_le_inv₀ hw).mpr hw1)
  rw [inv_inv] at hb
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ 1 / (2*w))).trans (regularized_window hμ hw))

/-- Sign cancellation in the real correlation cannot keep its
exponentially regularized integral bounded. -/
theorem SlowWindows.regularized_diverges (h : D.SlowWindows x η B μ)
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) (hη : 0 ≤ η) (he : η < 1) :
    Tendsto (regularized D x) (𝓝[>] 0) atTop := by
  have ht := ((Slow.diverges hη he h.time.pos).atTop_mul_const
    (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with w hw
  exact h.regularized_lower hμ hw.1 hw.2.le

end Dynamics

end Mbl.Limits
