module

public import Kpz.Profile.WaveProjectionSumResolvent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Joint convexity of relative entropy

Integrating the quadratic maxima to a finite cutoff gives a convex
quantity at each cutoff. Its limit is relative entropy, by the scalar
formula for the difference of two logarithms.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

open MeasureTheory Set Filter
open scoped Topology Interval

private structure Limit (f : ℝ → ℝ) (z : ℝ) : Prop where
  continuous : ContinuousOn f (Ici 0)
  limit : Tendsto (fun R => ∫ t in (0:ℝ)..R, f t) atTop (𝓝 z)

namespace Limit

variable {f g : ℝ → ℝ} {z w R : ℝ}

private lemma integrable (hf : Limit f z) (hr : 0 ≤ R) :
    IntervalIntegrable f volume 0 R :=
  ContinuousOn.intervalIntegrable_of_Icc hr (hf.continuous.mono Icc_subset_Ici_self)

private lemma scale (hf : Limit f z) (d : ℝ) : Limit (fun t => d*f t) (d*z) := by
  refine ⟨continuousOn_const.mul hf.continuous,?_⟩
  simp only [intervalIntegral.integral_const_mul]
  exact hf.limit.const_mul _

private lemma add (hf : Limit f z) (hg : Limit g w) : Limit (fun t => f t+g t) (z+w) := by
  refine ⟨hf.continuous.add hg.continuous,(hf.limit.add hg.limit).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with R hr
  exact (intervalIntegral.integral_add (hf.integrable hr) (hg.integrable hr)).symm

private lemma sum {ι : Type*} {F : ι → ℝ → ℝ} {Z : ι → ℝ} (s : Finset ι)
    (h : ∀ i, Limit (F i) (Z i)) : Limit (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨continuousOn_const,by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private lemma mono (hf : Limit f z) (hg : Limit g w) (h : ∀ r, 0 ≤ r → f r ≤ g r) :
    z ≤ w := by
  apply le_of_tendsto_of_tendsto hf.limit hg.limit
  filter_upwards [eventually_ge_atTop 0] with R hr
  exact intervalIntegral.integral_mono_on hr (hf.integrable hr) (hg.integrable hr)
    fun r h' => h r h'.1

end Limit

private lemma cost_limit {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    Limit (cost b x) (x*(Real.log x - Real.log b)) := by
  have hc : ContinuousOn (cost b x) (Ici 0) := by
    unfold cost
    fun_prop (disch:=intro t ht; have : 0 ≤ t := ht; positivity)
  refine ⟨hc,?_⟩
  have hl : Tendsto (fun t => x+(b-x)/(1+t)) atTop (𝓝 x) := by
    have h := tendsto_const_nhds (x:=b-x) |>.div_atTop
      (tendsto_atTop_add_const_left _ 1 (tendsto_id (α:=ℝ)))
    simpa using h.const_add x
  refine (((hl.log hx.ne').sub_const (Real.log b)).const_mul x).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
  let F := fun t => x * (Real.log (b+t*x) - Real.log (1+t))
  have hd : ∀ t ∈ uIcc 0 R, HasDerivAt F (cost b x t) t := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    have h := ht.1
    have hd := (((hasDerivAt_id' t).mul_const x).const_add b).log (by positivity)
    have he := ((hasDerivAt_id' t).const_add 1).log (by positivity)
    refine ((hd.sub he).const_mul x).congr_deriv ?_
    unfold cost
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable_of_Icc hr (hc.mono Icc_subset_Ici_self)),
    show x+(b-x)/(1+R) = (b+R*x)/(1+R) by field_simp; ring,
    Real.log_div (by positivity) (by positivity)]
  simp [F]
  ring

variable {B X C Y : Operator n} (hb : B.PosDef) (hx : X.PosDef)

private theorem kernel_limit : Limit (kernel hb hx) (entropy X B) := by
  rw [entropy_eq hb.isHermitian hx.isHermitian]
  unfold kernel
  exact Limit.sum _ fun i => Limit.sum _ fun j =>
    (cost_limit (hb.eigenvalues_pos i) (hx.eigenvalues_pos j)).scale _

lemma convex_positive : Convex ℝ {X : Operator n | X.PosDef} := by
  intro X hX Y hY a b ha hb hab
  change X.PosDef at hX
  change Y.PosDef at hY
  change (a • X + b • Y).PosDef
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simpa using hY.smul (show 0 < b by linarith)
  exact (hX.smul ha).add_posSemidef (hY.posSemidef.smul hb)

include hb hx

theorem joint_convex (hc : C.PosDef) (hy : Y.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (he : a+b=1) :
    entropy (a • X+b • Y) (a • B+b • C) ≤ a*entropy X B + b*entropy Y C := by
  have h₁ : (a • B+b • C).PosDef := convex_positive hb hc ha hb' he
  have h₂ : (a • X+b • Y).PosDef := convex_positive hx hy ha hb' he
  exact (kernel_limit h₁ h₂).mono
    (((kernel_limit hb hx).scale a).add ((kernel_limit hc hy).scale b))
    fun _ ht => kernel_mixture hb hx hc hy ha hb' h₁ h₂ ht

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
