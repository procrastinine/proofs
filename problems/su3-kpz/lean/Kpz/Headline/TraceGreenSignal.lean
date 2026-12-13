import Kpz.Headline.TraceGreenSecant
import Kpz.Headline.TraceErrors
import Kpz.Headline.TracePhaseBounds

/-!
# Testing the finite phase at a prescribed momentum

A single bounded real observable tests all the windows in a linear
combination. Taking the sign of the resulting error then gives its
first absolute moment.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace Kpz.Headline.Static.Comparison.Green
open Correlation Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Cut.Jet
open Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Transport Kpz.LaxFamily

variable {Y : Type*} [MeasurableSpace Y] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {Q q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}
  {C : Cutoff} {B k M N e : ℝ} {ν : Measure Y}

/-- A test of the phase against one real spectral observable. -/
structure Testing (ν : Measure Y) (f : Y → ℝ) (T : Test Y → ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f ν
  value : ∀ Z : Test Y, (∫ y, Z.z y*f y ∂ν) = T Z

namespace Testing

variable {f g : Y → ℝ} {T U : Test Y → ℝ}

lemma add (hf : Testing ν f T) (hg : Testing ν g U) :
    Testing ν (fun y => f y+g y) (fun z => T z+U z) := by
  refine ⟨hf.measurable.add hg.measurable,hf.integrable.add hg.integrable,?_⟩
  intro z
  simp_rw [mul_add]
  rw [integral_add (z.integrable hf.integrable) (z.integrable hg.integrable),hf.value,hg.value]

lemma sub (hf : Testing ν f T) (hg : Testing ν g U) :
    Testing ν (fun y => f y-g y) (fun z => T z-U z) := by
  refine ⟨hf.measurable.sub hg.measurable,hf.integrable.sub hg.integrable,?_⟩
  intro z
  simp_rw [mul_sub]
  rw [integral_sub (z.integrable hf.integrable) (z.integrable hg.integrable),hf.value,hg.value]

lemma mul (hf : Testing ν f T) (a : ℝ) :
    Testing ν (fun y => a*f y) (fun z => a*T z) := by
  refine ⟨measurable_const.mul hf.measurable,hf.integrable.const_mul a,?_⟩
  intro z
  simp_rw [mul_left_comm (z.z _) a]
  rw [integral_const_mul,hf.value]

lemma abs_le (hf : Testing ν f T) {E : ℝ} (he : ∀ z, |T z| ≤ E) :
    (∫ y, |f y| ∂ν) ≤ E := by
  let z := signTest hf.measurable
  have hv : (∫ y, |f y| ∂ν) = T z := by
    rw [←hf.value]
    exact integral_congr_ae (.of_forall fun y => (signTest_mul hf.measurable y).symm)
  exact hv.trans_le ((le_abs_self _).trans (he z))

end Testing

def formula (p : Response d) (C : Cutoff) (N e x t b : ℝ) :=
  x*N^2*testedFlux (move p (N*b)) C 0 (e*N) +
    t*N^3*testedFlux (move p (N*b)) C 1 (e*N)

lemma band_test (J : JointRows hS q Q κ)
    (hb : UniformBounds C d B) (hm : 4 ≤ M) (j : Fin 2) (k s : ℝ) :
    Testing (κ k) (fun y => displacedBand J C j M s (k,y))
      (fun Z => testedFlux (move (J.response k Z) s) C j M) := by
  let F := fun (y : Y) (r : RowIndex d × ℝ) => J.phase (k,y) (r.1,r.2+s)
  have hi := density_integrable hb hm j
  have hf : Measurable (Function.uncurry F) :=
    (J.measurable_phase_at k).comp (measurable_fst.prodMk ((row_slide d s).measurable.comp
      measurable_snd))
  have h := weighted_mean (μ := κ k) hi hf (fun y r => J.phase_bound (k,y) (r.1,r.2+s))
  refine ⟨(measurable_displacedBand J C j M s).comp measurable_prodMk_left,h.1,?_⟩
  intro Z
  let U := fun y r => Z.z y*F y r
  have hu : Measurable (Function.uncurry U) := (Z.measurable.comp measurable_fst).mul hf
  have ht := weighted_mean (μ := κ k) hi hu
    (fun y r => J.tested_bound k Z y (r.1,r.2+s))
  have hw (y : Y) : Z.z y * displacedBand J C j M s (k,y) =
      weighted (rowMeasure d) (Cut.density C j M) U y := by
    rw [displacedBand,Cut.weighted,←integral_const_mul]
    refine integral_congr_ae (.of_forall fun r => ?_)
    exact mul_left_comm _ _ _
  simp_rw [hw]
  exact ht.2.1.trans ((move (J.response k Z) s).band_eq j C hm ht.2.2)

lemma read_test (J : JointRows hS q Q κ)
    (hb : UniformBounds C d B) (hm : 4 ≤ e*N) (k x t b : ℝ) :
    Testing (κ k) (fun y => read J C N e x t b (k,y))
      (fun Z => formula (J.response k Z) C N e x t b) :=
  ((band_test J hb hm 0 k (N*b)).mul (x*N^2)).add
    ((band_test J hb hm 1 k (N*b)).mul (t*N^3))

omit [NeZero d] in
lemma move_zero (p : Response d) : move p 0 = p := by
  cases p
  simp [move]

lemma flux_size (p : Response d) (hc : Derivatives C)
    (hd : 100*(d:ℝ) ≤ M) (j : Fin 2) :
    |testedFlux p C j M| ≤ 36000000/M^(2+j.val) := by
  obtain ⟨hi,hᵢ⟩ := moment hd hc j (p:=0) (by decide)
  simp only [pow_zero,mul_one,Nat.sub_zero] at hi hᵢ
  have hp : Measurable (fun z : RowIndex d × ℝ => p.p z.1 z.2) :=
    measurable_from_prod_countable_right p.measurable
  have hq : ∀ z : RowIndex d × ℝ,
      |Cut.density C j M z * p.p z.1 z.2| ≤ |Cut.density C j M z| := fun z =>
    (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (p.bound _ _))
  have hu := hi.mono' ((measurable_density C j M).mul hp).aestronglyMeasurable
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (hq z))
  rw [testedFlux,←p.band_eq j C (by linarith [wide_lower hd]) hu,Response.average]
  exact abs_integral_le_integral_abs.trans ((integral_mono hu.abs hi hq).trans hᵢ)

end Kpz.Headline.Static.Comparison.Green
