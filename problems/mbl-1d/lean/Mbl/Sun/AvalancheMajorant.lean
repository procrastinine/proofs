module

public import Mbl.Sun.Summable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform bounds from square-integrable increments

Each increment may depend on the earlier ones. Minkowski's inequality
controls the expected square of every partial sum. Truncation at two,
the largest possible loss of a sign autocorrelation, gives a measurable
upper bound even on samples on which the series diverges.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {B : ℕ → ℝ}

private lemma norm_square {Y : Ω → ℝ} (hn : ∀ x, 0 ≤ Y x)
    (hi : Integrable (fun x => (Y x)^2) μ) :
    eLpNorm Y 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, (Y x)^2 ∂μ)) := by
  simpa only [Real.sqrt_sq (hn _)] using root_moment (fun x => sq_nonneg _) hi

theorem sum_square (hn : ∀ j x, 0 ≤ X j x) (hm : ∀ j, Measurable (X j))
    (hi : ∀ j, Integrable (fun x => (X j x)^2) μ)
    (hb : ∀ j, (∫ x, (X j x)^2 ∂μ) ≤ B j) (S : Finset ℕ) :
    Integrable (fun x => (∑ j ∈ S, X j x)^2) μ ∧
    (∫ x, (∑ j ∈ S, X j x)^2 ∂μ) ≤ (∑ j ∈ S, Real.sqrt (B j))^2 := by
  have hs := (memLp_finsetSum S (f := X) fun j _ =>
    (memLp_two_iff_integrable_sq (hm j).aestronglyMeasurable).mpr (hi j)).integrable_sq
  refine ⟨hs, (Real.sqrt_le_iff.mp ?_).2⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg (B j)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.sqrt_nonneg _),
    ← norm_square (Y := fun x => ∑ j ∈ S, X j x)
      (fun x => Finset.sum_nonneg fun j _ => hn j x) hs]
  have hl := eLpNorm_sum_le (μ := μ) (f := X) (s := S) (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  rw [show (∑ j ∈ S, X j) = (fun x => ∑ j ∈ S, X j x) by
    funext x; rw [Finset.sum_apply]] at hl
  refine hl.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_square (hn j) (hi j)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hb j))

def partialLoss (X : ℕ → Ω → ℝ) (k n : ℕ) (x : Ω) :=
  min 2 (2 * (∑ j ∈ Finset.Ico k (n+1), X j x)^2)

/-- The same random variable controls every finite endpoint after k. -/
def majorant (X : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) := ⨆ n, partialLoss X k n x

omit [MeasurableSpace Ω] in
lemma partialLoss_mem (X : ℕ → Ω → ℝ) (k n : ℕ) (x : Ω) :
    partialLoss X k n x ∈ Set.Icc (0:ℝ) 2 :=
  ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩

lemma partialLoss_measurable (hm : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (partialLoss X k n) := by
  unfold partialLoss
  fun_prop

omit [MeasurableSpace Ω] in
lemma partialLoss_bdd (X : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) :
    BddAbove (Set.range fun n => partialLoss X k n x) :=
  ⟨2, by rintro _ ⟨n,rfl⟩; exact (partialLoss_mem X k n x).2⟩

omit [MeasurableSpace Ω] in
lemma partialLoss_le (X : ℕ → Ω → ℝ) (k n : ℕ) (x : Ω) :
    partialLoss X k n x ≤ majorant X k x :=
  le_ciSup (partialLoss_bdd X k x) n

omit [MeasurableSpace Ω] in
lemma partialLoss_order (hn : ∀ j x, 0 ≤ X j x) {k l n m : ℕ} (hk : l ≤ k)
    (hnm : n ≤ m) (x : Ω) : partialLoss X k n x ≤ partialLoss X l m x := by
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun j _ => hn j x) ?_ _) (by norm_num))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico hk (Nat.succ_le_succ hnm)) (fun j _ _ => hn j x)

omit [MeasurableSpace Ω] in
lemma majorant_mem (X : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) :
    majorant X k x ∈ Set.Icc (0:ℝ) 2 :=
  ⟨(partialLoss_mem X k 0 x).1.trans (partialLoss_le X k 0 x),
    ciSup_le fun n => (partialLoss_mem X k n x).2⟩

omit [MeasurableSpace Ω] in
lemma majorant_antitone (hn : ∀ j x, 0 ≤ X j x) (x : Ω) :
    Antitone (fun k => majorant X k x) :=
  fun _ _ hk => ciSup_le fun n => (partialLoss_order hn hk le_rfl x).trans
    (partialLoss_le X _ n x)

lemma majorant_measurable (hm : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable (majorant X k) :=
  Measurable.iSup (partialLoss_measurable hm k)

lemma majorant_integrable [IsFiniteMeasure μ] (hm : ∀ j, Measurable (X j)) (k : ℕ) :
    Integrable (majorant X k) μ :=
  Integrable.of_bound (majorant_measurable hm k).aestronglyMeasurable 2
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (majorant_mem X k x).1).trans_le
      (majorant_mem X k x).2)

theorem majorant_average [IsFiniteMeasure μ] (hn : ∀ j x, 0 ≤ X j x)
    (hm : ∀ j, Measurable (X j)) (hi : ∀ j, Integrable (fun x => (X j x)^2) μ)
    (hb : ∀ j, (∫ x, (X j x)^2 ∂μ) ≤ B j) {k : ℕ} {L : ℝ}
    (hs : ∀ n, (∑ j ∈ Finset.Ico k (n+1), Real.sqrt (B j)) ≤ L) :
    (∫ x, majorant X k x ∂μ) ≤ 2 * L^2 := by
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (f := majorant X k)
    (F := partialLoss X k) (fun _ => 2)
    (fun n => (partialLoss_measurable hm k n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (partialLoss_mem X k n x).1).trans_le (partialLoss_mem X k n x).2)
    (Eventually.of_forall fun x => tendsto_atTop_ciSup
      (fun _ _ h => partialLoss_order hn le_rfl h x) (partialLoss_bdd X k x))
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  obtain ⟨hI,hu⟩ := sum_square hn hm hi hb (Finset.Ico k (n+1))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => (partialLoss_mem X k n x).1)
    (hI.const_mul 2) (Eventually.of_forall fun x => min_le_right _ _)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hu.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _) (hs n) 2)) (by norm_num)

omit [MeasurableSpace Ω] in
theorem majorant_zero (hn : ∀ j x, 0 ≤ X j x) {x : Ω} (h : Summable fun j => X j x) :
    Tendsto (fun k => majorant X k x) atTop (𝓝 0) := by
  have ht := (tendsto_sum_nat_add (fun j => X j x)).pow 2
  have hz := ht.const_mul (2:ℝ)
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero] at hz
  refine squeeze_zero (fun k => (majorant_mem X k x).1) (fun k => ciSup_le fun n =>
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hn j x) ?_ _) (by norm_num))) hz
  rw [Finset.sum_Ico_eq_sum_range]
  have hh := (summable_nat_add_iff k).mpr h
  rw [show (fun i => X (k+i) x) = (fun i => X (i+k) x) by funext i; rw [Nat.add_comm]]
  exact hh.sum_le_tsum _ (fun j _ => hn _ x)

theorem majorant_ae (hn : ∀ j x, 0 ≤ X j x)
    (hi : ∀ j, Integrable (fun x => (X j x)^2) μ)
    (hb : ∀ j, (∫ x, (X j x)^2 ∂μ) ≤ B j)
    (hs : Summable fun j => Real.sqrt (B j)) :
    ∀ᵐ x ∂μ, Tendsto (fun k => majorant X k x) atTop (𝓝 0) := by
  filter_upwards [summable_sqrt_ae (fun _ _ => sq_nonneg _) hi hb hs] with x hx
  apply majorant_zero hn
  simpa only [Real.sqrt_sq (hn _ _)] using hx

end Mbl.Sun.Avalanche
