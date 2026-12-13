import Kpz.Profile.ScatterGaugeFourth

/-!
# Multilinear expansions on one observation slice

A sum of words and all its linear projections are finite sums of
multilinear tests. The deterministic bound is convenient for
differentiating at fixed size, while the fourth moment bound is
uniform in the number of underlying spins.
-/

noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Finset
namespace Kpz.Profile.Gauge

variable {α ι Ω E V : Type} [Fintype α] [DecidableEq α] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {b B : ℝ}

abbrev Words (α ι E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := (α → ι) → Form α E V

def expansion (W : Words α ι E V) (x : ι → E) := ∑ f, W f (fun a => x (f a))

lemma expansion_continuous (W : Words α ι E V) : Continuous (expansion W) :=
  continuous_finsetSum _ fun f _ => (W f).cont.comp
    (continuous_pi fun a => continuous_apply (f a))

lemma expansion_norm {W : Words α ι E V} (hW : ∀ f, ‖W f‖ ≤ B)
    (_hb : 0 ≤ b) (hB : 0 ≤ B) {x : ι → E} (hx : ∀ i, ‖x i‖ ≤ b) :
    ‖expansion W x‖ ≤ Fintype.card (α → ι) * (B*b^(Fintype.card α)) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← card_univ,← nsmul_eq_mul]
  apply sum_le_card_nsmul _ _ _ (fun f _ => ?_)
  refine ((W f).le_opNorm _).trans (mul_le_mul (hW _) ?_ (by positivity) hB)
  simpa using prod_le_prod₀ (s := (univ : Finset α)) (fun a _ => norm_nonneg _)
    (fun a _ => hx (f a))

def project (e : V →L[ℝ] ℝ) (W : Words α ι E V) : Words α ι E ℝ :=
  fun f => e.compContinuousMultilinearMap (W f)

lemma project_expansion (e : V →L[ℝ] ℝ) (W : Words α ι E V) (x : ι → E) :
    expansion (project e W) x = e (expansion W x) := by rw [expansion,expansion,map_sum];rfl

lemma project_bound {W : Words α ι E V} (e : V →L[ℝ] ℝ) (hW : ∀ f, ‖W f‖ ≤ B)
    (f : α → ι) : ‖project e W f‖ ≤ ‖e‖*B := by
  exact (e.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hW f) (norm_nonneg _))

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → E}

lemma Spins.expansion_integrable {w : ι → ℝ} (h : Spins μ X w) (hu : ∀ i, w i ≤ 1)
    {W : Words α ι E V} (hB : 0 ≤ B) (hW : ∀ f, ‖W f‖ ≤ B) (n : ℕ) :
    Integrable (fun z => ‖expansion W (fun i => X i z)‖ ^ n) μ := by
  have he : Measurable (fun z i => X i z) := measurable_pi_iff.mpr h.measurable
  apply (integrable_const ((Fintype.card (α → ι) * (B*(1:ℝ)^(Fintype.card α)))^n)).mono'
  · exact (((expansion_continuous W).norm.pow n).measurable.comp he).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (expansion_norm hW zero_le_one hB (fun i => (h.bound i z).trans (hu i))) n

end Kpz.Profile.Gauge
