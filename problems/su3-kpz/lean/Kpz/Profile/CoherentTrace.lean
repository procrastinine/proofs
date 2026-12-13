import Kpz.Profile.CoherentFrame
import Kpz.Experiment.MomentInequalities

/-!
# Testing a transported observable against a second generator

The target is a correlation under the classical law. The trace of the
first quantization against an arbitrary matrix gives its exact coherent
expectation. The second register therefore only costs its original
coherent vector error, independently of the number of interchanges.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Lax Kpz.CurrentBound Kpz.Rows.Gate

namespace Kpz.Profile.Coherent

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} (C : Coherent ι X μ)

/-- Error in the action of an operator on the coherent line, independent
of the phase chosen to represent the line. -/
def residual (A : Matrix ι ι ℂ) (a : X → ℂ) (x : X) : Matrix ι ι ℂ :=
  A * C.proj x - a x • C.proj x

lemma cont_residual (A : Matrix ι ι ℂ) {a : X → ℂ} (ha : Continuous a) :
    Continuous (C.residual A a) :=
  (continuous_const.matrix_mul C.cont).sub (ha.smul C.cont)

/-- Integrated squared coherent vector error, with no dimension factor. -/
def errorSq (A : Matrix ι ι ℂ) (a : X → ℂ) : ℝ :=
  ∫ x, hn (C.residual A a x) ^ 2 ∂μ

lemma norm_symbol_sub (A : Matrix ι ι ℂ) (a : X → ℂ) (x : X) :
    ‖trace (C.proj x * A) - a x‖ ≤ hn (C.residual A a x) := by
  have he : trace ((C.proj x)ᴴ * C.residual A a x) = trace (C.proj x * A) - a x := by
    rw [C.herm, residual, Matrix.mul_sub, Matrix.mul_smul, C.idem, trace_sub, trace_smul,
      C.tr, smul_eq_mul, mul_one, ← Matrix.mul_assoc, trace_mul_cycle, C.idem]
  have h₁ : hn (C.proj x) = 1 := by
    nlinarith [C.hn_proj_sq x, hn_nonneg (C.proj x)]
  rw [← he]
  simpa only [hr_eq_hn, h₁, one_mul] using norm_trace_le (C.proj x) (C.residual A a x)

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

lemma symbol_error (A : Matrix ι ι ℂ) {a : X → ℂ} (ha : Continuous a) :
    (∫ x, ‖trace (C.proj x * A) - a x‖ ^ 2 ∂μ) ≤ C.errorSq A a :=
  integral_mono (integrable_cont (((C.cont_symbol A).sub ha).norm.pow 2))
    (integrable_cont (continuous_hn_sq (C.cont_residual A ha)))
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (C.norm_symbol_sub A a x) _)

lemma normalizedHS_quant_error {f : X → ℝ} (hf : Continuous f) (A : Matrix ι ι ℂ)
    {r : ℝ} (hr : 0 ≤ r) (he : C.errorSq A (fun x => (f x : ℂ)) ≤ r ^ 2) :
    normalizedHS (A - C.quant f) ≤ r :=
  (pow_le_pow_iff_left₀ (normalizedHS_nonneg _) hr two_ne_zero).mp ((C.quant_error hf A).trans he)

lemma normalizedHS_le {f : X → ℝ} (hf : Continuous f) (A : Matrix ι ι ℂ)
    {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hf₂ : (∫ x, f x ^ 2 ∂μ) ≤ b ^ 2)
    (he : C.errorSq A (fun x => (f x : ℂ)) ≤ r ^ 2) :
    normalizedHS A ≤ b + r := by
  have hq := (pow_le_pow_iff_left₀ (normalizedHS_nonneg _) hb two_ne_zero).mp
    ((C.quant_contraction hf).trans hf₂)
  have h := normalizedHS_add_le (C.quant f) (A - C.quant f)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add hq (C.normalizedHS_quant_error hf A hr he))

/-- A quantized observable tested against a matrix, with the error estimated
by Cauchy–Schwarz on the space of coherent states. -/
lemma quant_correlation {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (A : Matrix ι ι ℂ) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hf₂ : (∫ x, f x ^ 2 ∂μ) ≤ b ^ 2)
    (he : C.errorSq A (fun x => (g x : ℂ)) ≤ r ^ 2) :
    ‖tauA (C.quant f * A) - ((∫ x, f x * g x ∂μ : ℝ) : ℂ)‖ ≤ b * r := by
  have h₁ : Continuous fun x => (f x : ℂ) := Complex.continuous_ofReal.comp hf
  have h₂ : Continuous fun x => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  have h₃ : Continuous fun x => (f x : ℂ) * trace (C.proj x * A) := h₁.mul (C.cont_symbol A)
  have h₄ : Continuous fun x => (f x : ℂ) * (g x : ℂ) := h₁.mul h₂
  have h₅ : Continuous fun x => ‖trace (C.proj x * A) - (g x : ℂ)‖ :=
    ((C.cont_symbol A).sub h₂).norm
  have hcs := Kpz.Experiment.integral_mul_sq_le μ (f := fun x => |f x|)
    (g := fun x => ‖trace (C.proj x * A) - (g x : ℂ)‖)
    (integrable_cont (hf.abs.pow 2)) (integrable_cont (h₅.pow 2)) (integrable_cont (hf.abs.mul h₅))
  simp only [sq_abs] at hcs
  rw [C.tauA_quant_mul hf, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  rw [← integral_sub (integrable_cont h₃) (integrable_cont h₄)]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (pow_le_pow_iff_left₀ (integral_nonneg fun _ => by positivity)
    (mul_nonneg hb hr) two_ne_zero).mp
  rw [mul_pow]
  exact hcs.trans (mul_le_mul hf₂ ((C.symbol_error A h₂).trans he)
    (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _))

/-- A normalized trace with two distinct sources of error. The quantity
`e` includes all interchanges applied to the first observable. -/
theorem correlation_error {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (A H : Matrix ι ι ℂ) {b r e : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hf₂ : (∫ x, f x ^ 2 ∂μ) ≤ b ^ 2) (hg₂ : (∫ x, g x ^ 2 ∂μ) ≤ b ^ 2)
    (ha : normalizedHS (A - C.quant f) ≤ e)
    (hh : C.errorSq H (fun x => (g x : ℂ)) ≤ r ^ 2) :
    ‖tauA (A * H) - ((∫ x, f x * g x ∂μ : ℝ) : ℂ)‖ ≤ e * (b + r) + b * r := by
  have h := (norm_tauA_mul_le (A - C.quant f) H).trans
    (mul_le_mul ha (C.normalizedHS_le hg H hb hr hg₂ hh) (normalizedHS_nonneg _)
      ((normalizedHS_nonneg _).trans ha))
  rw [Matrix.sub_mul, tauA_sub] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (tauA (C.quant f * H)) _).trans
    (add_le_add h (C.quant_correlation hf hg H hb hr hf₂ hh))

end Kpz.Profile.Coherent
