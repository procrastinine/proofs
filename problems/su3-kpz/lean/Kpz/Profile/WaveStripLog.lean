module

public import Kpz.Profile.WaveStripPrimitive
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The normalized logarithm of a strip multiplier

The choice of branch is made at rapidity zero. We normalize its
value there by the principal argument, and integrate the logarithmic
derivative throughout the strip.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

def quotientStep (n : ℕ) : ℂ := 1 / ((n:ℂ)+1)

def pathDerivative (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder atTop (fun n => (quotientStep n)⁻¹ • (f (z + quotientStep n) - f z))

theorem pathDerivative_eq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    pathDerivative f z = deriv f z := by
  have ht : Tendsto quotientStep atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => ?_⟩
    change 1 / ((n:ℂ)+1) ≠ 0
    exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt).comp ht).limUnder_eq

def stripLog (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  log (f 0) + wedgeIntegral 0 z (fun w => pathDerivative f w / f w)

def stripPhase (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (-I) * stripLog f z

@[simp] lemma stripLog_zero (f : ℂ → ℂ) : stripLog f 0 = log (f 0) := by
  simp [stripLog,wedgeIntegral]

structure PhasePath (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f strip
  reflection : ∀ z ∈ strip, f z * conj (f (conj z)) = 1
  lift : AnalyticOnNhd ℂ (stripPhase f) strip
  exponential : ∀ z ∈ strip, exp (I * stripPhase f z) = f z
  real : ∀ u : ℝ, (stripPhase f u).im = 0
  normalized : ‖stripPhase f 0‖ ≤ Real.pi

variable {f : ℂ → ℂ}

lemma stripLog_deriv (hf : AnalyticOnNhd ℂ f strip) (hn : ∀ z ∈ strip, f z ≠ 0)
    {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (stripLog f) (deriv f z / f z) z := by
  have he : EqOn (fun w => deriv f w / f w)
      (fun w => pathDerivative f w / f w) strip := by
    intro w hw
    simp only [pathDerivative_eq (hf w hw).differentiableAt]
  have hd := (hf.deriv.differentiableOn.div hf.differentiableOn hn).congr he.symm
  have h := (strip_primitive hd hz).const_add (log (f 0))
  rw [pathDerivative_eq (hf z hz).differentiableAt] at h
  exact h

theorem stripLog_exp (hf : AnalyticOnNhd ℂ f strip) (hn : ∀ z ∈ strip, f z ≠ 0)
    {z : ℂ} (hz : z ∈ strip) : exp (stripLog f z) = f z := by
  let g := fun z => exp (stripLog f z) / f z
  have hd (w : ℂ) (hw : w ∈ strip) : HasDerivAt g 0 w := by
    convert (stripLog_deriv hf hn hw).cexp.div (hf _ hw).differentiableAt.hasDerivAt
      (hn w hw) using 1
    field_simp [hn w hw]
    ring
  have he : g z = g 0 := strip_open.is_const_of_deriv_eq_zero strip_preconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz strip_zero
  unfold g at he
  rw [stripLog_zero,exp_log (hn 0 strip_zero),div_self (hn 0 strip_zero)] at he
  exact (div_eq_one_iff_eq (hn z hz)).mp he

theorem phase_path (hf : AnalyticOnNhd ℂ f strip)
    (hu : ∀ t : ℚ, ‖f (t : ℝ)‖ = 1) : PhasePath f := by
  have h := strip_reflection hf hu
  have hn (z : ℂ) (hz : z ∈ strip) : f z ≠ 0 := by
    intro he
    simpa [he] using h z hz
  have hU (u : ℝ) : ‖f u‖ = 1 := by
    have he := h _ (strip_real u)
    rw [conj_ofReal,mul_conj,normSq_eq_norm_sq] at he
    have hs : ‖f u‖ ^ 2 = 1 := by exact_mod_cast he
    nlinarith [norm_nonneg (f u)]
  have hd : AnalyticOnNhd ℂ (stripLog f) strip := by
    apply DifferentiableOn.analyticOnNhd _ strip_open
    exact fun z hz => (stripLog_deriv hf hn hz).differentiableAt.differentiableWithinAt
  have he (z : ℂ) (hz : z ∈ strip) : exp (I * stripPhase f z) = f z := by
    rw [stripPhase,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul,stripLog_exp hf hn hz]
  refine ⟨hf,h,analyticOnNhd_const.mul hd,he,fun u => ?_,?_⟩
  · have hu' := congrArg norm (he _ (strip_real u))
    rw [norm_exp,hU,Real.exp_eq_one_iff,mul_re,I_re,I_im] at hu'
    linarith
  · have h₀ : ‖f 0‖ = 1 := by simpa using hU 0
    have hlog : log (f 0) = (arg (f 0):ℂ)*I := by
      apply Complex.ext <;> simp [log_re,log_im,h₀]
    rw [stripPhase,stripLog_zero,hlog,norm_mul,norm_neg,norm_I,one_mul,
      norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]
    exact abs_arg_le_pi _

end Kpz.Profile.Cut
