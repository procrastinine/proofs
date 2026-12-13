module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A signed tail formula

Integrating a test derivative from the origin to a random endpoint
gives a signed integral of the two tails. The same calculation with
norms proves integrability before interchanging the two integrals.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped Topology Pointwise

namespace Kpz.Profile.Schur

def tail (μ : Measure ℝ) (x : ℝ) := if x < 0 then -cdf μ x else 1 - cdf μ x

lemma measurable_tail (μ : Measure ℝ) : Measurable (tail μ) := by
  have h := (cdf μ).mono.measurable
  exact Measurable.ite measurableSet_Iio h.neg (measurable_const.sub h)

lemma tail_integrable_bound (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k * exp (-|x|)) := by
  have hp : IntegrableOn (fun x : ℝ => |x|^k * exp (-|x|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_rpow_mul_exp_neg_rpow (show -1 < (k:ℝ) by linarith)
      (show (0:ℝ) < 1 by norm_num)).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos hx,rpow_one,rpow_natCast]
  have hn := hp.comp_neg
  simp only [Set.neg_Ici,neg_zero,abs_neg] at hn
  exact integrableOn_univ.mp (by simpa only [Iic_union_Ici] using hn.union hp)

namespace Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {f g : ℝ → E} (μ : Measure ℝ) [IsProbabilityMeasure μ]

private def window (g : ℝ → E) (x s : ℝ) :=
  if x < 0 then (Iic x).indicator (fun _ => -g x) s
  else (Ioi x).indicator (fun _ => g x) s

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
private lemma measurable (hg : Continuous g) : Measurable (Function.uncurry (window g)) := by
  change Measurable (fun p : ℝ × ℝ => window g p.1 p.2)
  simp only [window,Set.indicator,mem_Iic,mem_Ioi]
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hg.measurable.comp measurable_fst).neg measurable_const)
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hg.measurable.comp measurable_fst) measurable_const)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma terminal (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) (s : ℝ) :
    (∫ x, window g x s) = f s - f 0 := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hg.intervalIntegrable _ _)]
  rcases le_total 0 s with hs|hs
  · rw [intervalIntegral.integral_of_le hs,← integral_Ico_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [window,indicator,mem_Ico,mem_Iic,mem_Ioi]
    split_ifs <;> first | rfl | grind
  rw [intervalIntegral.integral_of_ge hs,← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico,← integral_neg]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [window,indicator,mem_Ico,mem_Iic,mem_Ioi]
  split_ifs <;> grind

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma direct (g : ℝ → E) (x : ℝ) :
    (∫ s, window g x s ∂μ) = tail μ x • g x ∧
    (∫ s, ‖window g x s‖ ∂μ) = |tail μ x| * ‖g x‖ := by
  by_cases hx : x < 0
  · simp only [window,tail,hx,ite_true,norm_indicator_eq_indicator_norm,
      integral_indicator measurableSet_Iic,setIntegral_const,norm_neg,neg_smul,abs_neg,
      cdf_eq_real,smul_eq_mul,smul_neg,abs_of_nonneg measureReal_nonneg,and_self]
  have h : μ.real (Ioi x) = 1-cdf μ x := by
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,cdf_eq_real]
  simp only [window,tail,hx,ite_false,norm_indicator_eq_indicator_norm,
    integral_indicator measurableSet_Ioi,setIntegral_const,h,
    abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μ x)),smul_eq_mul,and_self]

theorem formula (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    (hi : Integrable (fun x => |tail μ x| * ‖g x‖)) :
    Integrable f μ ∧ (∫ s, f s ∂μ) = f 0 + ∫ x, tail μ x • g x := by
  have ht : Integrable (Function.uncurry (window g)) (volume.prod μ) := by
    refine (integrable_prod_iff (measurable hg).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine .of_forall fun x => ?_
      simp only [Function.uncurry,window]
      split
      · exact (integrable_const _).indicator measurableSet_Iic
      · exact (integrable_const _).indicator measurableSet_Ioi
    simpa only [Function.uncurry,fun x => (direct μ g x).2] using hi
  have hp : Integrable (fun s => f s - f 0) μ := by
    simpa only [Function.uncurry,terminal hg hd] using ht.integral_prod_right
  have hf : Integrable f μ := by
    exact (hp.add (integrable_const (f 0))).congr (.of_forall fun _ => sub_add_cancel _ _)
  have he := integral_integral_swap ht
  simp only [fun x => (direct μ g x).1,terminal hg hd,
    integral_sub hf (integrable_const _),integral_const,probReal_univ,one_smul] at he
  exact ⟨hf, by rw [he]; abel⟩

end Tail

end Kpz.Profile.Schur
