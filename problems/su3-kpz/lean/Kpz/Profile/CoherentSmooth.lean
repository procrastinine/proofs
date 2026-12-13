import Kpz.Profile.CoherentCoupling

/-!
# From a coupling distance to an observable error

For an observable pulled back through a later permutation the derivatives
can be large. A smooth approximation only needs a small mean square cost
and a Lipschitz bound. The two cost terms are integrated under the original
law, using the marginals of the coupling and invariance of the classical map.
This avoids estimating the Lipschitz constant of a composition.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound Kpz.Rows.Gate

namespace Kpz.Profile

/-- A unitary on the quantum register and a law-preserving classical update.
Both act on the labels in their original indexing. -/
structure Interchange (ι X : Type) [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) where
  U : Matrix ι ι ℂ
  unitary : U * Uᴴ = 1
  T : X → X
  cont : Continuous T
  invariant : MeasurePreserving T μ μ

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]

lemma Interchange.integral (J : Interchange ι X μ) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f (J.T x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map J.invariant.measurable.aemeasurable hf.aestronglyMeasurable,
    J.invariant.map_eq]

namespace Coherent

variable (C : Coherent ι X μ) (J : Interchange ι X μ)

/-- Expected squared discrepancy between the output of the coupling and
the deterministic classical output. It suffices that `D` is continuous. -/
def displacement (D : X × X → ℝ) : ℝ :=
  C.coupled J.U fun p => D (J.T p.1, p.2) ^ 2

private lemma three_terms (a b c d : ℝ) :
    (a - d) ^ 2 ≤ 3 * ((a - b) ^ 2 + (d - c) ^ 2 + (b - c) ^ 2) := by
  nlinarith only [sq_nonneg ((a - b) - (c - d)), sq_nonneg ((c - d) - (b - c)),
    sq_nonneg ((a - b) - (b - c))]

/-- Comparison through an arbitrary continuous approximation `g`. -/
theorem comparison_smooth {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {D : X × X → ℝ} (hD : Continuous D) {L : ℝ}
    (hL : ∀ x y, |g y - g x| ≤ L * D (x, y)) :
    normalizedHS (J.Uᴴ * C.quant f * J.U - C.quant (f ∘ J.T)) ^ 2 ≤
      3 * (2 * (∫ x, (f x - g x) ^ 2 ∂μ) + L ^ 2 * C.displacement J D) := by
  have h₁ : Continuous fun y => (f y - g y) ^ 2 := (hf.sub hg).pow 2
  have h₂ : Continuous fun x => (f (J.T x) - g (J.T x)) ^ 2 := h₁.comp J.cont
  have ha : Continuous fun p : X × X => (f p.2 - g p.2) ^ 2 := h₁.comp continuous_snd
  have hb : Continuous fun p : X × X => (f (J.T p.1) - g (J.T p.1)) ^ 2 :=
    h₂.comp continuous_fst
  have hab : Continuous fun p : X × X =>
      (f p.2 - g p.2) ^ 2 + (f (J.T p.1) - g (J.T p.1)) ^ 2 := ha.add hb
  have hc : Continuous fun p : X × X => L ^ 2 * D (J.T p.1, p.2) ^ 2 :=
    continuous_const.mul ((hD.comp ((J.cont.comp continuous_fst).prodMk continuous_snd)).pow 2)
  refine (C.comparison J.unitary hf (hf.comp J.cont)).trans ?_
  calc
    _ ≤ C.coupled J.U (fun p => 3 * ((f p.2 - g p.2) ^ 2 +
        (f (J.T p.1) - g (J.T p.1)) ^ 2 + L ^ 2 * D (J.T p.1, p.2) ^ 2)) := by
      refine C.coupled_mono _
        (((hf.comp continuous_snd).sub ((hf.comp J.cont).comp continuous_fst)).pow 2)
        (continuous_const.mul (hab.add hc)) ?_
      intro p
      have he := pow_le_pow_left₀ (abs_nonneg _) (hL (J.T p.1) p.2) 2
      rw [sq_abs, mul_pow] at he
      exact (three_terms _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num))
    _ = _ := by
      rw [C.coupled_const_mul, C.coupled_add _ hab hc, C.coupled_add _ ha hb,
        C.coupled_snd J.unitary h₁, C.coupled_fst J.unitary h₂, J.integral h₁,
        C.coupled_const_mul, displacement, two_mul]

end Coherent

/-- At smoothing radius `δ²`, only an integrated approximation and one
Lipschitz estimate are required of the test function. -/
def Approximable (μ : Measure X) (D : X × X → ℝ) (B δ : ℝ) (f : X → ℝ) : Prop :=
  ∃ g : X → ℝ, Continuous g ∧
    (∫ x, (f x - g x) ^ 2 ∂μ) ≤ B * δ ^ 2 ∧
    ∀ x y, |g y - g x| ≤ (B / δ ^ 2) * D (x, y)

/-- For a squared displacement on scale `δ⁶`, smoothing at scale `δ²`
gives Hilbert–Schmidt error on scale `δ`. The coefficient is polynomial
in the common bound `B`. -/
theorem Coherent.comparison_rate (C : Coherent ι X μ) (J : Interchange ι X μ)
    {D : X × X → ℝ} (hD : Continuous D) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ)
    {f : X → ℝ} (hf : Continuous f) (ha : Approximable μ D B δ f)
    (hd : C.displacement J D ≤ B * δ ^ 6) :
    normalizedHS (J.Uᴴ * C.quant f * J.U - C.quant (f ∘ J.T)) ≤ 3 * B ^ 2 * δ := by
  obtain ⟨g, hg, he, hL⟩ := ha
  have h₀ : 0 ≤ B := by linarith
  apply (pow_le_pow_iff_left₀ (normalizedHS_nonneg _) (by positivity) two_ne_zero).mp
  refine (C.comparison_smooth J hf hg hD hL).trans ?_
  calc
    _ ≤ 3 * (2 * (B * δ ^ 2) + (B / δ ^ 2) ^ 2 * (B * δ ^ 6)) := by
      gcongr
    _ = 3 * (2 * B + B ^ 3) * δ ^ 2 := by field_simp
    _ ≤ 3 * (2 * B ^ 4 + B ^ 4) * δ ^ 2 := by
      have h₁ : B ≤ B ^ 4 := by simpa using pow_le_pow_right₀ hB (show 1 ≤ 4 by decide)
      have h₂ := pow_le_pow_right₀ hB (show 3 ≤ 4 by decide)
      gcongr
    _ = _ := by ring

end Kpz.Profile
