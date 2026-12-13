import Kpz.Headline.TraceAnchorLimit

/-!
# A spatial phase and the mean of a marked product

For a unit test vector on the circle, the squared distance from the
phase of a mean is at most twice the mean squared distance. This estimate
also works for infinite momentum measure, since the nonnegative mean
discrepancy itself is integrable.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Anchor

open Kpz.Profile.Cut.JointRows

private lemma discrepancy {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z-w‖^2 = 2*(1-(z*conj w).re) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hz,hw]
  ring

omit [Nonempty X] in
lemma average {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℂ} {a : ℝ}
    {z w : ℂ} (hm : Measurable g) (hu : ∀ x, ‖g x‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (ha : 0 ≤ a) (he : (∫ x, g x ∂μ) = (exp (-a) : ℝ) * z) :
    ‖z-w‖^2 ≤ 2*(∫ x, ‖g x-w‖^2 ∂μ) := by
  have hi : Integrable g μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun x => (hu x).le)
  have hj := hi.mul_const (conj w)
  have hjr : Integrable (fun x => (g x * conj w).re) μ := hj.re
  have hr : (∫ x, (g x * conj w).re ∂μ) = (∫ x, g x * conj w ∂μ).re :=
    integral_re hj
  simp_rw [fun x => discrepancy (hu x) hw]
  rw [discrepancy hz hw,integral_const_mul,integral_sub (integrable_const _) hjr,
    integral_const,probReal_univ,one_smul,hr,integral_mul_const,he,mul_assoc,
    Complex.re_ofReal_mul]
  have h₁ : |(z*conj w).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul,hz,Complex.norm_conj,hw,one_mul])
  rcases le_total 0 (z*conj w).re with h|h
  · have hl := mul_le_of_le_one_left h (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    linarith only [hl,(abs_le.mp h₁).2]
  linarith only [(abs_le.mp h₁).1,mul_nonpos_of_nonneg_of_nonpos (exp_pos (-a)).le h]

omit [MeasurableSpace Ω] in
lemma word_unit (hu : ∀ y i z, ‖F y i z‖ = 1) (B : Board d) (y : Ω) :
    ‖word B F y‖ = 1 := signal_unit (fun y z => hu y 0 z) _ _ _

theorem cost_control [SFinite D.ν]
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (h : Measurement u F A P T) (B : Board d)
    (hf : ∀ᵐ s ∂sampleLaw u.ρ.mass u.ρ.normalize,
      Integrable (fun y => ‖sampleProduct (h.G y) s-word B F y‖^2) D.ν)
    (hg : Integrable (cost D.ν F h B) (sampleLaw u.ρ.mass u.ρ.normalize))
    {V : Ω → ℂ} (hv : Measurable V) {a : ℝ}
    (hb : ∀ y, ‖V y-word B F y‖^2 ≤
      a*(∫ s, ‖sampleProduct (h.G y) s-word B F y‖^2 ∂sampleLaw u.ρ.mass u.ρ.normalize)) :
    MemLp (V-word B F) 2 D.ν ∧
    lpNorm (V-word B F) 2 D.ν ^ 2 ≤
      a*(∫ s, cost D.ν F h B s ∂sampleLaw u.ρ.mass u.ρ.normalize) := by
  let μ := sampleLaw u.ρ.mass (u.ρ.normalize : Measure X)
  let f := fun z : Sample X × Ω => ‖sampleProduct (h.G z.2) z.1-word B F z.2‖^2
  have hj : Integrable f (μ.prod D.ν) := by
    refine (integrable_prod_iff (joint hm h B).aestronglyMeasurable).mpr ⟨hf,?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg
  let H := V-word B F
  have hm' : Measurable H := hv.sub (word_measurable hm B)
  have hj' := hj.integral_prod_right.const_mul a
  have hI : Integrable (fun y => ‖H y‖^2) D.ν := by
    refine hj'.mono' (hm'.norm.pow_const 2).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb y
  have hL := (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr hI
  refine ⟨hL,?_⟩
  rw [second_norm hL]
  refine (integral_mono hI hj' hb).trans_eq ?_
  rw [integral_const_mul,←integral_prod_symm _ hj,integral_prod _ hj]
  rfl

theorem mean_bound [SFinite D.ν]
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hi : Isometry D F Q)
    (h : Measurement u F A 0 T) (ht : Measurable T) (B : Board d)
    (hf : ∀ᵐ s ∂sampleLaw u.ρ.mass u.ρ.normalize,
      Integrable (fun y => ‖sampleProduct (h.G y) s-word B F y‖^2) D.ν)
    (hg : Integrable (cost D.ν F h B) (sampleLaw u.ρ.mass u.ρ.normalize)) :
    MemLp ((UniformColour.phase ∘ T)-word B F) 2 D.ν ∧
    lpNorm ((UniformColour.phase ∘ T)-word B F) 2 D.ν ^ 2 ≤
      2*(∫ s, cost D.ν F h B s ∂sampleLaw u.ρ.mass u.ρ.normalize) := by
  have hphase : Continuous UniformColour.phase := by unfold UniformColour.phase; fun_prop
  refine cost_control hm h B hf hg (hphase.measurable.comp ht) ?_
  intro y
  let μ := sampleLaw u.ρ.mass (u.ρ.normalize : Measure X)
  obtain ⟨L⟩ := h.lists hi
  have ha := L.average.1
  have hm' : Measurable (h.G y) := h.joint.comp measurable_prodMk_left
  have he : (∫ s, sampleProduct (h.G y) s ∂μ) =
      (exp (-(A y)):ℝ) * UniformColour.phase (T y) := by
    rw [h.exponent,Complex.exp_add,UniformColour.phase,Complex.ofReal_exp,
      Complex.ofReal_neg,Pi.zero_apply,Complex.ofReal_zero,sub_zero,mul_comm Complex.I]
  exact average (measurable_sampleProduct hm') (norm_sampleProduct (h.unit y))
    (Complex.norm_exp_I_mul_ofReal _) (word_unit hu B y) (ha y) he

end Anchor

end Kpz.Headline.Static
