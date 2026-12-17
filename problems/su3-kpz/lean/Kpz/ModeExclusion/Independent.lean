import Kpz.ModeExclusion.Moments

/-!
# Independent fourth cumulants

A finite sum of independent centered variables has additive variance
and additive fourth cumulant. Both identities will be used to control
the fourth mean of every tail of a countable sum.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

structure Centered (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  fourth : MemLp X 4 μ
  mean : ∫ ω, X ω ∂μ = 0

namespace Centered

variable (hx : Centered μ X) (hy : Centered μ Y)

omit [IsProbabilityMeasure μ] in
lemma zero (μ : Measure Ω) : Centered μ 0 :=
  ⟨MemLp.zero, by simp⟩

include hx

omit [IsProbabilityMeasure μ] in
lemma scale (a : ℝ) : Centered μ (a • X) := by
  exact ⟨hx.fourth.const_smul a, by simp [integral_const_mul,hx.mean]⟩

lemma integrable : Integrable X μ := hx.fourth.integrable (by norm_num)

include hy

lemma add : Centered μ (X + Y) :=
  ⟨hx.fourth.add hy.fourth, by simp only [Pi.add_apply,integral_add hx.integrable hy.integrable,
      hx.mean,hy.mean,add_zero]⟩

omit [IsProbabilityMeasure μ] in
lemma factor (h : IndepFun X Y μ) (a b : ℕ) :
    joint μ X Y a b = raw μ X a * raw μ Y b := by
  have h' := h.comp (by fun_prop : Measurable (fun t : ℝ => t^a))
    (by fun_prop : Measurable (fun t : ℝ => t^b))
  exact h'.integral_mul_eq_mul_integral (hx.fourth.aemeasurable.pow_const a).aestronglyMeasurable
    (hy.fourth.aemeasurable.pow_const b).aestronglyMeasurable

lemma second_add (h : IndepFun X Y μ) :
    raw μ (X+Y) 2 = raw μ X 2 + raw μ Y 2 := by
  rw [raw2_add hx.fourth hy.fourth,hx.factor hy h]
  simp [raw,hx.mean]

lemma cumulant_add (h : IndepFun X Y μ) :
    cumulant μ (X+Y) = cumulant μ X + cumulant μ Y := by
  have ex : raw μ X 1 = 0 := by simpa [raw] using hx.mean
  have ey : raw μ Y 1 = 0 := by simpa [raw] using hy.mean
  rw [cumulant,cumulant,cumulant,hx.second_add hy h,raw4_add hx.fourth hy.fourth,
    hx.factor hy h,hx.factor hy h,hx.factor hy h,ex,ey]
  ring

end Centered

variable {ι : Type*} {Z : ι → Ω → ℝ}

theorem centered_sum (hz : ∀ i, Centered μ (Z i)) (s : Finset ι) :
    Centered μ (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Centered.zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact (hz i).add ih

theorem independent_sum (hz : ∀ i, Centered μ (Z i)) (hi : iIndepFun Z μ) (s : Finset ι) :
    raw μ (∑ i ∈ s, Z i) 2 = (∑ i ∈ s, raw μ (Z i) 2) ∧
    cumulant μ (∑ i ∈ s, Z i) = (∑ i ∈ s, cumulant μ (Z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cumulant,raw]
  | @insert i s h ih =>
    have hs := centered_sum hz s
    have e := (hi.indepFun_finsetSum_of_notMem₀ (fun i => (hz i).fourth.aemeasurable) h).symm
    rw [sum_insert h,(hz i).second_add hs e,(hz i).cumulant_add hs e,
      sum_insert h,sum_insert h,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

omit [IsProbabilityMeasure μ] in
lemma independent_scale (hz : ∀ i, Centered μ (Z i)) (hi : iIndepFun Z μ) (a : ι → ℝ) :
    iIndepFun (fun i => a i • Z i) μ :=
  hi.comp₀ (fun i x => a i * x) (fun i => (hz i).fourth.aemeasurable)
    (fun i => (by fun_prop : Measurable (fun x : ℝ => a i * x)).aemeasurable)

end Kpz.ModeExclusion
