module

public import Kpz.Profile.WaveSchurProbability

/-!
# The limiting distribution and convergence of its moments

The normalized product is monotone with endpoints zero and one. It
therefore determines a probability law. The convergence below permits
both the offset and the mesh to vary along the sequence.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve

private def originMesh := Rectangle.zoom (x:=0) (by norm_num)
  (Ultrafilter.of Rectangle.toward) (Ultrafilter.of_le Rectangle.toward)

variable (T : Tilt)

def distributionFunction (y : ℝ) : StieltjesFunction ℝ where
  toFun := T.P |y|
  mono' := by
    have hp := T.pair (abs_nonneg y)
    intro a b hab
    apply Painleve.growing hab
    intro x _
    have := T.scalar.positive x
    exact ⟨_,hp.product x, by positivity⟩
  right_continuous' x :=
    ((T.pair (abs_nonneg y)).product x).continuousAt.continuousWithinAt

lemma distribution_left (y : ℝ) :
    Tendsto (distributionFunction T y) atBot (𝓝 0) := by
  have ht := tendsto_exp_atBot.const_mul (exp 9)
  rw [mul_zero] at ht
  have hp := T.pair (abs_nonneg y)
  refine squeeze_zero (fun x => mul_nonneg (hp.left x) (hp.right x)) (fun x => ?_) ht
  apply le_of_tendsto (originMesh.sample_limit T (tendsto_const_nhds (x:=y)) x)
  exact .of_forall fun i => (originMesh.grid i).sample_left y x

lemma distribution_right (y : ℝ) :
    Tendsto (distributionFunction T y) atTop (𝓝 1) :=
  (T.pair (abs_nonneg y)).normal

def edgeLaw (y : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(distributionFunction T y).measure,⟨by
    rw [StieltjesFunction.measure_univ _ (distribution_left T y) (distribution_right T y),
      sub_zero, ENNReal.ofReal_one]⟩⟩

lemma edge_cdf (y x : ℝ) : cdf (edgeLaw T y) x = T.P |y| x := by
  change cdf (distributionFunction T y).measure x = _
  rw [cdf_measure_stieltjesFunction _ (distribution_left T y) (distribution_right T y)]
  rfl

lemma edge_bound {K y : ℝ} (hy : |y| ≤ K) :
    Tail.Bound (edgeLaw T y) (Mesh.tailBound K) := by
  have hh := originMesh.fine.const_mul (K+1)
  rw [mul_zero] at hh
  intro x
  have hx := originMesh.sample_limit T (tendsto_const_nhds (x:=y)) x
  rw [← edge_cdf T y x] at hx
  have he : Tendsto (fun i => tail ((originMesh.grid i).sample y) x) originMesh.U
      (𝓝 (tail (edgeLaw T y) x)) := by
    by_cases hi : x < 0
    · simpa only [tail,hi,ite_true] using hx.neg
    simpa only [tail,hi,ite_false] using hx.const_sub 1
  apply le_of_tendsto he.abs
  filter_upwards [hh.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi
  exact (originMesh.grid i).sample_bound hy hi.le x

theorem edge_integrable (y : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (edgeLaw T y : Measure ℝ) :=
  (edge_bound T (le_refl |y|)).integrable k

variable {M : ℕ → Mesh} {y : ℝ} {b : ℕ → ℝ}

lemma sample_convergence (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 y)) (x : ℝ) :
    Tendsto (fun i => cdf ((M i).sample (b i)) x) atTop (𝓝 (cdf (edgeLaw T y) x)) := by
  rw [edge_cdf, Filter.tendsto_iff_ultrafilter]
  intro U hu
  let A : Zoom ℕ := ⟨U,M,hm.mono_left hu⟩
  exact A.sample_limit T (hb.mono_left hu) x

lemma sample_envelope (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 y)) :
    ∀ᶠ i in atTop, Tail.Bound ((M i).sample (b i)) (Mesh.tailBound (|y|+1)) := by
  have hh := hm.const_mul (|y|+1+1)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hb.abs.eventually_lt_const (lt_add_one _)] with i hi hj
  exact (M i).sample_bound hj.le hi.le

theorem weak_limit (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun i => (M i).sample (b i)) atTop (𝓝 (edgeLaw T y)) :=
  Tail.weak (sample_envelope hm hb) (sample_convergence T hm hb)

theorem power_limit (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 y)) (k : ℕ) :
    Tendsto (fun i => ∫ x, x^k ∂((M i).sample (b i) : Measure ℝ)) atTop
      (𝓝 (∫ x, x^k ∂(edgeLaw T y : Measure ℝ))) :=
  Tail.moment (sample_envelope hm hb) (sample_convergence T hm hb) k

end Kpz.Profile.Schur
