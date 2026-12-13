import Kpz.Profile.JetBand

/-!
# Testing a rectangular row against a bounded observable

The test must be the same for every row. It can depend on all
rapidities and on the physical frequency. In particular one may
take its value to be the sign of the error of a band approximation.
-/

noncomputable section

open Real Filter Set MeasureTheory ProbabilityTheory Matrix
namespace Kpz.Profile.Cut

open Kpz.LaxFamily Scatter.Cell

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {C : Cutoff} {B M N k : ℝ}

namespace Jet

structure Test (Ω : Type*) [MeasurableSpace Ω] where
  z : Ω → ℝ
  measurable : Measurable z
  bound : ∀ t, |z t| ≤ 1

def signTest {f : Ω → ℝ} (hf : Measurable f) : Test Ω where
  z x := if 0 ≤ f x then 1 else -1
  measurable := Measurable.ite (measurableSet_le measurable_const hf)
    measurable_const measurable_const
  bound x := by split <;> norm_num

lemma signTest_mul {f : Ω → ℝ} (hf : Measurable f) (x : Ω) :
    (signTest hf).z x * f x = |f x| := by
  by_cases h : 0 ≤ f x
  · simp [signTest, h, abs_of_nonneg h]
  · simp [signTest, h, abs_of_neg (lt_of_not_ge h)]

lemma Test.integrable {μ : Measure Ω} {f : Ω → ℝ} (Z : Test Ω) (hf : Integrable f μ) :
    Integrable (fun z => Z.z z * f z) μ := by
  refine hf.norm.mono' (Z.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [norm_mul,Real.norm_eq_abs (Z.z z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Z.bound _)

end Jet

namespace JointRows

open Jet

variable (J : JointRows hS q Q κ)

def tested (k : ℝ) (Z : Test Ω) (z : Ω) (r : RowIndex d × ℝ) :=
  Z.z z * J.phase (k,z) r

omit [IsMarkovKernel κ] in
lemma tested_measurable (k : ℝ) (Z : Test Ω) :
    Measurable (Function.uncurry (J.tested k Z)) :=
  (Z.measurable.comp measurable_fst).mul (J.measurable_phase_at k)

omit [IsMarkovKernel κ] in
lemma tested_bound (k : ℝ) (Z : Test Ω) (z : Ω) (r : RowIndex d × ℝ) :
    |J.tested k Z z r| ≤ 1 := by
  rw [tested, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Z.bound z)).trans (J.phase_bound _ _)

def response (k : ℝ) (Z : Test Ω) : Response d where
  p i u := ∫ z, J.tested k Z z (i,u) ∂κ k
  measurable i := by
    have he : Measurable (fun r : RowIndex d × ℝ => ∫ z, J.tested k Z z r ∂κ k) :=
      (J.tested_measurable k Z).stronglyMeasurable.integral_prod_left'.measurable
    exact he.comp measurable_prodMk_left
  bound i u := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have h := integral_mono_of_nonneg (μ := κ k)
      (.of_forall fun z => norm_nonneg (J.tested k Z z (i,u))) (integrable_const (1:ℝ))
      (.of_forall fun z => (Real.norm_eq_abs _).le.trans (J.tested_bound k Z z (i,u)))
    simpa using h

omit [IsMarkovKernel κ] in
lemma tested_weight (C : Cutoff) (k M : ℝ) (j : Fin 2) (Z : Test Ω) (z : Ω) :
    weighted (rowMeasure d) (density C j M) (J.tested k Z) z = Z.z z * J.band C j M (k,z) := by
  rw [band, weighted, weighted, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  change density C j M r * (Z.z z * J.phase (k,z) r) = Z.z z * (density C j M r * J.phase (k,z) r)
  ring

theorem band_flux (hb : UniformBounds C d B) (hm : 4 ≤ M) (j : Fin 2)
    (k : ℝ) (Z : Test Ω) :
    (∫ z, Z.z z * J.band C j M (k,z) ∂κ k) =
    ∑ m ∈ Finset.range ⌊3*M⌋₊, mask C M m * divergence ((J.response k Z).flux j) m := by
  have ht := weighted_mean (μ := κ k) (density_integrable hb hm j)
    (J.tested_measurable k Z) (J.tested_bound k Z)
  simp_rw [← J.tested_weight]
  exact ht.2.1.trans ((J.response k Z).band_eq j C hm ht.2.2)

end JointRows
end Kpz.Profile.Cut
