import Kpz.Lax.Rect
import Kpz.Rows.Gate

/-!
# Quantization by coherent states

When a unit vector is specified only up to phase, its orthogonal projector
is still unambiguous. We use this projector throughout, so continuity of
a choice of phases is unnecessary. The resolution of the identity is
expressed by testing against an arbitrary matrix via the trace.

The variance identity below compares the action of an observable on each
coherent state with its proposed classical value. It implies both the
contraction in normalized Hilbert–Schmidt norm and the approximation of
the observable by quantization of the proposed value.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset MeasureTheory Kpz.Lax Kpz.CurrentBound Kpz.Rows.Gate
open scoped ComplexConjugate

namespace Kpz.Profile

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Hilbert–Schmidt norm for the normalized trace on a finite register. -/
def normalizedHS (A : Matrix ι ι ℂ) : ℝ := hn A / Real.sqrt (Fintype.card ι)

lemma normalizedHS_eq_nrmA {d r : ℕ} [NeZero d] (A : Matrix (Cfg d r) (Cfg d r) ℂ) :
    normalizedHS A = nrmA A := by
  rw [normalizedHS, Kpz.Rows.card_Cfg, nrmA_eq]

lemma normalizedHS_nonneg (A : Matrix ι ι ℂ) : 0 ≤ normalizedHS A :=
  div_nonneg (hn_nonneg _) (Real.sqrt_nonneg _)

lemma tauA_re (A : Matrix ι ι ℂ) : (tauA A).re = (trace A).re / (Fintype.card ι : ℝ) := by
  unfold tauA
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]

lemma normalizedHS_sq (A : Matrix ι ι ℂ) : normalizedHS A ^ 2 = (tauA (Aᴴ * A)).re := by
  rw [normalizedHS, div_pow, Real.sq_sqrt (by positivity), hn_sq, tauA_re]

lemma normalizedHS_add_le (A B : Matrix ι ι ℂ) :
    normalizedHS (A + B) ≤ normalizedHS A + normalizedHS B := by
  unfold normalizedHS
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hn_add_le _ _) (Real.sqrt_nonneg _)

lemma normalizedHS_conj {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (A : Matrix ι ι ℂ) :
    normalizedHS (Uᴴ * A * U) = normalizedHS A := by
  unfold normalizedHS
  rw [hn_mul_unitary_right hU, hn_mul_unitary_left hU]

lemma norm_tauA_mul_le (A B : Matrix ι ι ℂ) :
    ‖tauA (A * B)‖ ≤ normalizedHS A * normalizedHS B := by
  have h := norm_trace_le Aᴴ B
  rw [conjTranspose_conjTranspose, hr_conjTranspose, hr_eq_hn, hr_eq_hn] at h
  rw [tauA, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, normalizedHS,
    normalizedHS, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma hn_adjoint (A : Matrix ι ι ℂ) : hn Aᴴ = hn A := hr_conjTranspose A

lemma continuous_hn_sq {Y : Type} [TopologicalSpace Y] {A : Y → Matrix ι ι ℂ}
    (hA : Continuous A) : Continuous fun y => hn (A y) ^ 2 := by
  simp_rw [hn_sq]
  exact Complex.continuous_re.comp ((hA.matrix_conjTranspose.matrix_mul hA).matrix_trace)

lemma hn_sub_sq (A B : Matrix ι ι ℂ) :
    hn (A - B) ^ 2 = hn A ^ 2 - 2 * (trace (Bᴴ * A)).re + hn B ^ 2 := by
  unfold hn
  rw [map_sub, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), inner_hsEquiv, RCLike.re_to_complex]
  ring

lemma normalizedHS_sub_sq (A B : Matrix ι ι ℂ) :
    normalizedHS (A - B) ^ 2 =
      normalizedHS A ^ 2 - 2 * (tauA (Bᴴ * A)).re + normalizedHS B ^ 2 := by
  simp only [normalizedHS, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), hn_sub_sq, tauA_re]
  ring

/-- A family of pure states with a resolution of the identity relative to `μ`. -/
structure Coherent (ι X : Type) [Fintype ι] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  proj : X → Matrix ι ι ℂ
  cont : Continuous proj
  herm : ∀ x, (proj x)ᴴ = proj x
  idem : ∀ x, proj x * proj x = proj x
  tr : ∀ x, trace (proj x) = 1
  resolve : ∀ A : Matrix ι ι ℂ, (∫ x, trace (proj x * A) ∂μ) = tauA A

namespace Coherent

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  (C : Coherent ι X μ)

/-- Quantization of a real-valued observable on the space of states. -/
def quant (f : X → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (Fintype.card ι : ℂ) * ∫ x, (f x : ℂ) * C.proj x i j ∂μ

lemma quant_herm (f : X → ℝ) : (C.quant f)ᴴ = C.quant f := by
  ext i j
  simp only [quant, Matrix.conjTranspose_apply, of_apply, Complex.conj_natCast,
    Complex.star_def, ← integral_conj, map_mul, Complex.conj_ofReal]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h : conj (C.proj x j i) = C.proj x i j := congrArg (fun M => M i j) (C.herm x)
  exact congrArg ((f x : ℂ) * ·) h

/-- Restricting to the ray removes one projector from a squared norm. -/
lemma hn_sq_mul_proj (A : Matrix ι ι ℂ) (x : X) :
    hn (A * C.proj x) ^ 2 = (trace (C.proj x * (Aᴴ * A))).re := by
  rw [hn_sq, conjTranspose_mul, C.herm, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    C.idem, Matrix.mul_assoc]

lemma hn_proj_sq (x : X) : hn (C.proj x) ^ 2 = 1 := by
  rw [hn_sq, C.herm, C.idem, C.tr, Complex.one_re]

lemma residual_sq (A : Matrix ι ι ℂ) (x : X) (v : ℝ) :
    hn (A * C.proj x - (v : ℂ) • C.proj x) ^ 2 =
      (trace (C.proj x * (Aᴴ * A))).re - 2 * ((v : ℂ) * trace (C.proj x * A)).re + v ^ 2 := by
  rw [hn_sub_sq, C.hn_sq_mul_proj, conjTranspose_smul, C.herm, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, trace_smul, smul_eq_mul,
    ← Matrix.mul_assoc (C.proj x) A, trace_mul_cycle (C.proj x) A, C.idem, hn_smul, mul_pow, C.hn_proj_sq, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

lemma integrable_cont {Y E : Type} [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → E} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma cont_symbol (A : Matrix ι ι ℂ) : Continuous fun x => trace (C.proj x * A) :=
  (C.cont.matrix_mul continuous_const).matrix_trace

lemma integral_hn_sq_mul_proj (A : Matrix ι ι ℂ) :
    (∫ x, hn (A * C.proj x) ^ 2 ∂μ) = normalizedHS A ^ 2 := by
  simp_rw [C.hn_sq_mul_proj]
  rw [normalizedHS_sq, ← C.resolve]
  exact integral_re (integrable_cont (C.cont_symbol _))

variable [Nonempty ι]

/-- The lower symbol of a matrix is dual to quantization under the normalized trace. -/
lemma tauA_quant_mul {f : X → ℝ} (hf : Continuous f) (A : Matrix ι ι ℂ) :
    tauA (C.quant f * A) = ∫ x, (f x : ℂ) * trace (C.proj x * A) ∂μ := by
  have hi (i j : ι) : Continuous fun x => ((f x : ℂ) * C.proj x i j) * A j i :=
    ((Complex.continuous_ofReal.comp hf).mul (C.cont.matrix_elem i j)).mul continuous_const
  simp only [tauA, Matrix.trace, diag_apply, Matrix.mul_apply, quant, of_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_cont (continuous_finsetSum _
    (fun j _ => by simpa only [mul_assoc] using hi i j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_cont (by simpa only [mul_assoc] using hi i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul, integral_mul_const]


lemma tauA_quant_mul_re {f : X → ℝ} (hf : Continuous f) (A : Matrix ι ι ℂ) :
    (tauA (C.quant f * A)).re = ∫ x, f x * (trace (C.proj x * A)).re ∂μ := by
  rw [C.tauA_quant_mul hf]
  have hi : Integrable (fun x => (f x : ℂ) * trace (C.proj x * A)) μ :=
    integrable_cont ((Complex.continuous_ofReal.comp hf).mul (C.cont_symbol A))
  have hh := integral_re hi
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hh
  exact hh.symm

/-- Mean squared error of the scalar approximation on individual states. -/
lemma variance {f : X → ℝ} (hf : Continuous f) (A : Matrix ι ι ℂ) :
    (∫ x, hn (A * C.proj x - (f x : ℂ) • C.proj x) ^ 2 ∂μ) =
      normalizedHS (A - C.quant f) ^ 2 + (∫ x, f x ^ 2 ∂μ) - normalizedHS (C.quant f) ^ 2 := by
  have ha : Integrable (fun x => (trace (C.proj x * (Aᴴ * A))).re) μ :=
    integrable_cont (Complex.continuous_re.comp (C.cont_symbol (Aᴴ * A)))
  have hb : Integrable (fun x => (f x : ℂ) * trace (C.proj x * A)) μ :=
    integrable_cont ((Complex.continuous_ofReal.comp hf).mul (C.cont_symbol A))
  have hc : Integrable (fun x => 2 * ((f x : ℂ) * trace (C.proj x * A)).re) μ :=
    integrable_cont (continuous_const.mul
      (Complex.continuous_re.comp ((Complex.continuous_ofReal.comp hf).mul (C.cont_symbol A))))
  have hd : Integrable (fun x => f x ^ 2) μ := integrable_cont (hf.pow 2)
  have h₁ := integral_re (integrable_cont (ν := μ) (C.cont_symbol (Aᴴ * A)))
  have h₂ := integral_re hb
  simp only [RCLike.re_to_complex] at h₁ h₂
  simp_rw [C.residual_sq]
  rw [integral_add (ha.sub' hc) hd, integral_sub ha hc, integral_const_mul, h₁, h₂,
    C.resolve, ← normalizedHS_sq, ← C.tauA_quant_mul hf, normalizedHS_sub_sq, C.quant_herm]
  ring

theorem quant_contraction {f : X → ℝ} (hf : Continuous f) :
    normalizedHS (C.quant f) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h : 0 ≤ ∫ x, hn (C.quant f * C.proj x - (f x : ℂ) • C.proj x) ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [C.variance hf, sub_self, show normalizedHS (0 : Matrix ι ι ℂ) = 0 by
    simp [normalizedHS, hn]] at h
  linarith

theorem quant_error {f : X → ℝ} (hf : Continuous f) (A : Matrix ι ι ℂ) :
    normalizedHS (A - C.quant f) ^ 2 ≤
      ∫ x, hn (A * C.proj x - (f x : ℂ) • C.proj x) ^ 2 ∂μ := by
  rw [C.variance hf]
  linarith [C.quant_contraction hf]

end Coherent
end Kpz.Profile
