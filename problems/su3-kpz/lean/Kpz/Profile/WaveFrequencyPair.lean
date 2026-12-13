import Kpz.Profile.WaveFrequencyCoefficient

/-!
# Two independent frequencies

For a symmetric frequency law and an independent copy, the moment
of their sum can be bounded on both sides by the moment of their
larger magnitude. The comparison uses subadditivity in one direction
and concavity in the other. Both inequalities apply at every order
in the interval from zero to one.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Nonlinear

/-- The law of the sum of two independent frequencies. -/
def pairLaw (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(μ : Measure ℝ) ∗ μ,inferInstance⟩

/-- The p-th moment of the larger absolute value in a pair of
independent samples from the same probability law. -/
def maxMoment (μ : ProbabilityMeasure ℝ) (p : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, (max |z.1| |z.2|)^p ∂(μ : Measure ℝ).prod μ

private lemma abs_pair_of_le (x y : ℝ) (h : |y| ≤ |x|) :
    |x+y| + |x-y| = 2*|x| := by
  rcases abs_cases x with ⟨hx,hx'⟩ | ⟨hx,hx'⟩
  · rw [hx] at h ⊢
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [abs_of_nonneg (show 0 ≤ x+y by linarith),abs_of_nonneg (show 0 ≤ x-y by linarith)]
    ring
  rw [hx] at h ⊢
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [abs_of_nonpos (show x+y ≤ 0 by linarith),abs_of_nonpos (show x-y ≤ 0 by linarith)]
  ring

lemma abs_pair (x y : ℝ) : |x+y| + |x-y| = 2 * max |x| |y| := by
  rcases le_total |y| |x| with h|h
  · rw [max_eq_left h,abs_pair_of_le _ _ h]
  rw [max_eq_right h,add_comm x y,abs_sub_comm,abs_pair_of_le _ _ h]

lemma pair_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) :
    2^p * (max |x| |y|)^p ≤ |x+y|^p + |x-y|^p ∧
    |x+y|^p + |x-y|^p ≤ 2 * (max |x| |y|)^p := by
  constructor
  · have he := Real.rpow_add_le_add_rpow (abs_nonneg (x+y)) (abs_nonneg (x-y)) hp hp'
    rwa [abs_pair, Real.mul_rpow (by norm_num) (by positivity)] at he
  have he := (Real.concaveOn_rpow hp hp').2
    (mem_Ici.mpr (abs_nonneg (x+y))) (mem_Ici.mpr (abs_nonneg (x-y)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at he
  rw [← mul_add _ |x+y|,abs_pair,show (1:ℝ)/2 * (2*max |x| |y|) = max |x| |y| by ring] at he
  linarith

variable {p : ℝ}

lemma integrable_max (hp : 0 ≤ p)
    (hi : Integrable (fun x => |x|^p) (μ : Measure ℝ)) :
    Integrable (fun z : ℝ × ℝ => (max |z.1| |z.2|)^p) ((μ : Measure ℝ).prod μ) := by
  simp_rw [Real.rpow_max (abs_nonneg _) (abs_nonneg _) hp]
  exact (hi.comp_fst (μ : Measure ℝ)).sup (hi.comp_snd (μ : Measure ℝ))

lemma pair_integrable (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hi : Integrable (fun x => |x|^p) (μ : Measure ℝ)) :
    Integrable (fun z : ℝ × ℝ => |z.1+z.2|^p) ((μ : Measure ℝ).prod μ) ∧
    Integrable (fun z : ℝ × ℝ => |z.1-z.2|^p) ((μ : Measure ℝ).prod μ) := by
  have hm := (integrable_max hp hi).const_mul (2:ℝ)
  constructor
  · refine hm.mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |z.1+z.2|^p)]
    exact (le_add_of_nonneg_right (by positivity)).trans (pair_bounds hp hp' z.1 z.2).2
  refine hm.mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |z.1-z.2|^p)]
  exact (le_add_of_nonneg_left (by positivity)).trans (pair_bounds hp hp' z.1 z.2).2

lemma pair_moment (μ : ProbabilityMeasure ℝ) (p : ℝ) :
    freqMoment (pairLaw μ) p =
      ∫ z : ℝ × ℝ, |z.1+z.2|^p ∂(μ : Measure ℝ).prod μ := by
  rw [freqMoment,show (pairLaw μ : Measure ℝ) = ((μ : Measure ℝ) ∗ μ) from rfl,Measure.conv]
  rw [integral_map (by fun_prop)
    (show Measurable fun x : ℝ => |x|^p from by fun_prop).aestronglyMeasurable]

lemma symmetric_moment (hs : (μ : Measure ℝ).map (fun x => -x) = μ) :
    freqMoment (pairLaw μ) p =
      ∫ z : ℝ × ℝ, |z.1-z.2|^p ∂(μ : Measure ℝ).prod μ := by
  have he := Measure.map_prod_map (μ : Measure ℝ) (μ : Measure ℝ)
    measurable_id (show Measurable (fun x : ℝ => -x) by fun_prop)
  rw [Measure.map_id,hs] at he
  rw [pair_moment]
  have hmf : Measurable (fun z : ℝ × ℝ => |z.1+z.2|^p) := by fun_prop
  conv_lhs => rw [he,integral_map (by fun_prop) hmf.aestronglyMeasurable]
  simp [sub_eq_add_neg]

/-- Bounds in terms of the expected maximum, before normalization. -/
theorem pair_moment_bounds (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hi : Integrable (fun x => |x|^p) (μ : Measure ℝ))
    (hs : (μ : Measure ℝ).map (fun x => -x) = μ) :
    2^p * maxMoment μ p ≤ 2 * freqMoment (pairLaw μ) p ∧
    2 * freqMoment (pairLaw μ) p ≤ 2 * maxMoment μ p := by
  obtain ⟨ha,hb⟩ := pair_integrable hp hp' hi
  have hm := integrable_max hp hi
  have he : 2 * freqMoment (pairLaw μ) p =
      ∫ z : ℝ × ℝ, |z.1+z.2|^p + |z.1-z.2|^p ∂(μ : Measure ℝ).prod μ := by
    rw [integral_add ha hb,← pair_moment,← symmetric_moment hs,two_mul]
  rw [he,maxMoment,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hm.const_mul _) (ha.add hb) fun z => (pair_bounds hp hp' z.1 z.2).1,
    integral_mono (ha.add hb) (hm.const_mul _) fun z => (pair_bounds hp hp' z.1 z.2).2⟩

end Nonlinear
end Kpz.Profile
