import Kpz.Profile.CoherentFrame

/-!
# A coupling for a quantum interchange

A unitary matrix `U` gives a density on pairs of coherent states. Both
marginals are exactly the original law. The mixed moment of two real
observables is a trace of their quantizations, without approximation.
The resulting mean square comparison permits a different test function
on the two sides, as required when one is pulled back by a classical map.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound Kpz.Rows.Gate

namespace Kpz.Profile.Coherent

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} (C : Coherent ι X μ)

/-- The dimension factor used in the resolution of the identity. -/
def weight (A : Matrix ι ι ℂ) : ℝ := (Fintype.card ι : ℝ) * hn A ^ 2

lemma weight_nonneg (A : Matrix ι ι ℂ) : 0 ≤ weight A := by
  unfold weight
  positivity

lemma continuous_weight {Y : Type} [TopologicalSpace Y] {A : Y → Matrix ι ι ℂ}
    (hA : Continuous A) : Continuous fun y => weight (A y) :=
  continuous_const.mul (continuous_hn_sq hA)

/-- The density `D |⟨y|U|x⟩|²` relative to the independent coherent states. -/
def density (U : Matrix ι ι ℂ) (p : X × X) : ℝ :=
  weight (C.proj p.2 * U * C.proj p.1)

lemma cont_density (U : Matrix ι ι ℂ) : Continuous (C.density U) :=
  continuous_weight (((C.cont.comp continuous_snd).matrix_mul continuous_const).matrix_mul
    (C.cont.comp continuous_fst))

/-- Integral of a test against the coupling with input `p.1` and output `p.2`. -/
def coupled (U : Matrix ι ι ℂ) (F : X × X → ℝ) : ℝ :=
  ∫ p, C.density U p * F p ∂μ.prod μ

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

lemma integral_weight_mul_proj (A : Matrix ι ι ℂ) :
    (∫ x, weight (A * C.proj x) ∂μ) = hn A ^ 2 := by
  simp only [weight]
  rw [integral_const_mul, C.integral_hn_sq_mul_proj, normalizedHS, div_pow,
    Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]

lemma integral_weight_proj_mul (A : Matrix ι ι ℂ) :
    (∫ y, weight (C.proj y * A) ∂μ) = hn A ^ 2 := by
  have h := C.integral_weight_mul_proj Aᴴ
  have he (y : X) : weight (Aᴴ * C.proj y) = weight (C.proj y * A) := by
    rw [weight, ← hn_adjoint, conjTranspose_mul, C.herm, conjTranspose_conjTranspose, weight]
  simpa only [he, hn_adjoint] using h

lemma integral_density_in {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (y : X) :
    (∫ x, C.density U (x, y) ∂μ) = 1 := by
  change (∫ x, weight (C.proj y * U * C.proj x) ∂μ) = 1
  rw [C.integral_weight_mul_proj, hn_mul_unitary_right hU, C.hn_proj_sq]

lemma integral_density_out {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (x : X) :
    (∫ y, C.density U (x, y) ∂μ) = 1 := by
  change (∫ y, weight (C.proj y * U * C.proj x) ∂μ) = 1
  simp_rw [Matrix.mul_assoc]
  rw [C.integral_weight_proj_mul, C.hn_sq_mul_proj, mul_eq_one_comm.mp hU, Matrix.mul_one,
    C.tr, Complex.one_re]

lemma integral_weight_symbol {f : X → ℝ} (hf : Continuous f) (A : Matrix ι ι ℂ) :
    (∫ y, weight (C.proj y * A) * f y ∂μ) =
      (trace (C.quant f * (A * Aᴴ))).re := by
  have he (y : X) : weight (C.proj y * A) * f y =
      (Fintype.card ι : ℝ) * (f y * (trace (C.proj y * (A * Aᴴ))).re) := by
    rw [weight, ← hn_adjoint, conjTranspose_mul, C.herm, C.hn_sq_mul_proj,
      conjTranspose_conjTranspose]
    ring
  simp_rw [he]
  rw [integral_const_mul, ← C.tauA_quant_mul_re hf, tauA_re, mul_div_cancel₀ _ (by positivity)]

lemma conditional_symbol (U : Matrix ι ι ℂ) {f : X → ℝ} (hf : Continuous f) (x : X) :
    (∫ y, C.density U (x, y) * f y ∂μ) =
      (trace (C.proj x * (Uᴴ * C.quant f * U))).re := by
  change (∫ y, weight (C.proj y * U * C.proj x) * f y ∂μ) = _
  simp_rw [Matrix.mul_assoc (C.proj _) U]
  rw [C.integral_weight_symbol hf, conjTranspose_mul, C.herm,
    ← Matrix.mul_assoc (U * C.proj x), Matrix.mul_assoc U (C.proj x), C.idem,
    ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

variable [SecondCountableTopology X]

lemma integrable_density (U : Matrix ι ι ℂ) {F : X × X → ℝ} (hF : Continuous F) :
    Integrable (fun p => C.density U p * F p) (μ.prod μ) :=
  integrable_cont ((C.cont_density U).mul hF)

lemma coupled_add (U : Matrix ι ι ℂ) {F G : X × X → ℝ} (hF : Continuous F) (hG : Continuous G) :
    C.coupled U (fun p => F p + G p) = C.coupled U F + C.coupled U G := by
  simp only [coupled, mul_add]
  exact integral_add (C.integrable_density U hF) (C.integrable_density U hG)

lemma coupled_sub (U : Matrix ι ι ℂ) {F G : X × X → ℝ} (hF : Continuous F) (hG : Continuous G) :
    C.coupled U (fun p => F p - G p) = C.coupled U F - C.coupled U G := by
  simp only [coupled, mul_sub]
  exact integral_sub (C.integrable_density U hF) (C.integrable_density U hG)

lemma coupled_const_mul (U : Matrix ι ι ℂ) (b : ℝ) (F : X × X → ℝ) :
    C.coupled U (fun p => b * F p) = b * C.coupled U F := by
  simp only [coupled, mul_left_comm (C.density U _) b]
  exact integral_const_mul _ _

lemma coupled_mono (U : Matrix ι ι ℂ) {F G : X × X → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ p, F p ≤ G p) : C.coupled U F ≤ C.coupled U G :=
  integral_mono (C.integrable_density U hF) (C.integrable_density U hG)
    (fun p => mul_le_mul_of_nonneg_left (h p) (weight_nonneg _))

lemma coupled_fst {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) {g : X → ℝ} (hg : Continuous g) :
    C.coupled U (fun p => g p.1) = ∫ x, g x ∂μ := by
  unfold coupled
  rw [integral_prod _ (C.integrable_density U (F := fun p => g p.1) (hg.comp continuous_fst))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ y, C.density U (x, y) * g x ∂μ) = g x
  rw [integral_mul_const, C.integral_density_out hU, one_mul]

lemma coupled_snd {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) {f : X → ℝ} (hf : Continuous f) :
    C.coupled U (fun p => f p.2) = ∫ y, f y ∂μ := by
  unfold coupled
  rw [integral_prod_symm _ (C.integrable_density U (F := fun p => f p.2) (hf.comp continuous_snd))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (∫ x, C.density U (x, y) * f y ∂μ) = f y
  rw [integral_mul_const, C.integral_density_in hU, one_mul]

/-- Both quantizations are retained in the exact mixed trace. -/
lemma coupled_mixed (U : Matrix ι ι ℂ) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    C.coupled U (fun p => f p.2 * g p.1) =
      (tauA (C.quant g * (Uᴴ * C.quant f * U))).re := by
  have hi : Continuous fun p : X × X => f p.2 * g p.1 :=
    (hf.comp continuous_snd).mul (hg.comp continuous_fst)
  rw [coupled, integral_prod _ (C.integrable_density U hi), C.tauA_quant_mul_re hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ y, C.density U (x, y) * (f y * g x) ∂μ) = _
  simp_rw [← mul_assoc (C.density U _)]
  rw [integral_mul_const, C.conditional_symbol U hf, mul_comm]


lemma coupled_loss {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    C.coupled U (fun p => (f p.2 - g p.1) ^ 2) =
      (∫ y, f y ^ 2 ∂μ) - 2 * (tauA (C.quant g * (Uᴴ * C.quant f * U))).re +
      ∫ x, g x ^ 2 ∂μ := by
  have hf₂ : Continuous fun p : X × X => f p.2 ^ 2 := (hf.comp continuous_snd).pow 2
  have hg₂ : Continuous fun p : X × X => g p.1 ^ 2 := (hg.comp continuous_fst).pow 2
  have hfg : Continuous fun p : X × X => 2 * (f p.2 * g p.1) :=
    continuous_const.mul ((hf.comp continuous_snd).mul (hg.comp continuous_fst))
  have hf' : Continuous fun y => f y ^ 2 := hf.pow 2
  have hg' : Continuous fun x => g x ^ 2 := hg.pow 2
  have hsub : Continuous fun p : X × X => f p.2 ^ 2 - 2 * (f p.2 * g p.1) := hf₂.sub hfg
  have he : (fun p : X × X => (f p.2 - g p.1) ^ 2) =
      fun p => f p.2 ^ 2 - 2 * (f p.2 * g p.1) + g p.1 ^ 2 := by
    funext p
    ring
  rw [he, C.coupled_add U hsub hg₂, C.coupled_sub U hf₂ hfg, C.coupled_const_mul,
    C.coupled_mixed U hf hg, C.coupled_snd hU hf', C.coupled_fst hU hg']

/-- The one-step comparison for quantum and classical pullbacks. Taking
`g = f ∘ T` gives the error in the coupling of the classical interchange
`T` with its quantum counterpart `U`. -/
theorem comparison {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    normalizedHS (Uᴴ * C.quant f * U - C.quant g) ^ 2 ≤
      C.coupled U (fun p => (f p.2 - g p.1) ^ 2) := by
  rw [C.coupled_loss hU hf hg, normalizedHS_sub_sq, normalizedHS_conj hU, C.quant_herm]
  exact add_le_add (sub_le_sub (C.quant_contraction hf) le_rfl) (C.quant_contraction hg)

end Kpz.Profile.Coherent
