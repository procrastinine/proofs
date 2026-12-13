module

public import Mbl.LateTime.Deleted

/-!
# Rotations preserving time averages

A random phase shift that fixes every zero-frequency character
does not change the long-time average of any continuous function.
In particular, if all relations have constant coefficients within
sectors, the shifts may be arbitrary differences along the cycles
of a permutation preserving the sectors.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Finset

namespace Mbl.LateTime

open Nonresonance

variable {ι κ : Type*} [Fintype ι] (E : ι → ℝ)
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [CompactSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {v : α → UnitAddTorus ι}

theorem invariant_shifts (hv : Continuous v)
    (h : ∀ c : ι → ℤ, frequency E c = 0 → ∀ u, mFourier c (v u) = 1)
    {f : UnitAddTorus ι → ℂ} (hf : Continuous f) :
    HasMean (fun t => f (phases E t) - ∫ u, f (phases E t + v u) ∂μ) 0 := by
  let P : C(ℝ × α, UnitAddTorus ι) := ⟨fun z => phases E z.1 + v z.2,
    ((phases_continuous E).comp continuous_fst).add (hv.comp continuous_snd)⟩
  have hc (c : ι → ℤ) : HasMean (fun t => observation (haar ι) (phasePath E) (mFourier c) t -
      observation μ P (mFourier c) t) 0 := by
    simp_rw [phasePath_observation]
    change HasMean (fun t => mFourier c (phases E t) -
      ∫ u, mFourier c (phases E t + v u) ∂μ) 0
    simp_rw [character_add, integral_const_mul, character_phases]
    by_cases hz : frequency E c = 0
    · simp_rw [h c hz, integral_const, probReal_univ, one_smul, mul_one, sub_self]
      exact HasMean.const 0
    have hh : HasMean (phase (-frequency E c)) 0 := by
      simpa only [ite_eq_right (neg_ne_zero.mpr hz)] using phase_mean (-frequency E c)
    simpa only [zero_mul, sub_zero] using! hh.sub (hh.mul_const (∫ u, mFourier c (v u) ∂μ))
  have hh := same_average (haar ι) (phasePath E) μ P hc ⟨f,hf⟩
  simp_rw [phasePath_observation] at hh
  exact hh

theorem invariant_real_shifts (hv : Continuous v)
    (h : ∀ c : ι → ℤ, frequency E c = 0 → ∀ u, mFourier c (v u) = 1)
    {f : UnitAddTorus ι → ℝ} (hf : Continuous f) :
    HasMean (fun t => f (phases E t) - ∫ u, f (phases E t + v u) ∂μ) 0 := by
  have hh := (invariant_shifts E μ hv h (Complex.continuous_ofReal.comp hf)).map Complex.reCLM
  simpa only [Function.comp_apply, Complex.reCLM_apply, integral_complex_ofReal,
    Complex.sub_re, Complex.ofReal_re, Complex.zero_re] using! hh

variable (p : Equiv.Perm ι)

/-- Uniform independent phases yield a product-one tuple on each cycle. -/
def differences (p : Equiv.Perm ι) (u : UnitAddTorus ι) : UnitAddTorus ι :=
  u - u ∘ p

omit [Fintype ι] in
lemma differences_continuous : Continuous (differences p) := by
  exact continuous_id.sub (continuous_pi fun i => continuous_apply (p i))

lemma character_differences (c : ι → ℤ) (h : ∀ i, c (p i) = c i) (u : UnitAddTorus ι) :
    mFourier c (differences p u) = 1 := by
  have hn : mFourier c (u ∘ p) ≠ 0 := norm_ne_zero_iff.mp (by
    simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
      prod_const_one, one_ne_zero, ne_eq, not_false_eq_true])
  apply mul_right_cancel₀ hn
  rw [← character_add, differences, sub_add_cancel, one_mul]
  simp only [mFourier, ContinuousMap.coe_mk, Function.comp_apply]
  exact (Fintype.prod_equiv p (fun i => fourier (c i) (u (p i)))
    (fun i => fourier (c i) (u i)) (fun i => by rw [h])).symm

variable {s : ι → κ}

/-- Haar averaging over a translate of the subgroup of phase differences. -/
def cosetMean (p : Equiv.Perm ι) (f : UnitAddTorus ι → ℝ) (x : UnitAddTorus ι) :=
  ∫ u, f (x + differences p u) ∂haar ι

theorem coset_invariant (h : TraceRelations s E) (hp : ∀ i, s (p i) = s i)
    {f : UnitAddTorus ι → ℝ} (hf : Continuous f) :
    HasMean (fun t => f (phases E t) - cosetMean p f (phases E t)) 0 :=
  invariant_real_shifts E (haar ι) (differences_continuous p)
    (fun c hc => character_differences p c fun i => h c hc _ _ (hp i)) hf

end Mbl.LateTime
