import Kpz.ModeExclusion.HeightScale

/-!
# Stationary Gaussian block snapshots and endpoint control

A single square-integrable height increment at the origin, together
with Brownian spatial increments and the two-time scaling law, gives
the needed bound on height changes at all positions.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → ℝ → ℝ} {x y δ η : ℝ}

namespace Height

variable {H : ℝ → Ω → ℝ → ℝ} {a τ w t : ℝ}

namespace Scaling

variable (h : Scaling μ H)
include h

omit [IsProbabilityMeasure μ] in
lemma white (ha : 0 < a) (hτ : 0 < τ) (w : ℝ) (ht : 0 ≤ t) :
    WhiteNoise μ (slope H a τ w t) 1 := by
  have hB := h.brownian (τ*t) (mul_nonneg hτ.le ht)
  refine ⟨fun x => hB.standardized _ ha,?_,?_⟩
  · intro x y hxy
    rw [NNReal.coe_one] at hxy
    rcases le_abs.mp hxy with hy|hx
    · exact (hB.ordered (x:=a*(y-w*t)) (y:=a*(x-w*t)) ha ha
        (by nlinarith [mul_le_mul_of_nonneg_left hy ha.le])).symm
    · exact hB.ordered ha ha (by nlinarith [mul_le_mul_of_nonneg_left hx ha.le])
  · filter_upwards [hB.paths] with ω hω
    unfold slope increment
    fun_prop

lemma gaussian (ha : 0 < a) (hτ : 0 < τ) (w : ℝ) :
    GaussianSnapshot μ (slope H a τ w) :=
  fun _ ht _ _ => (h.brownian _ (mul_nonneg hτ.le ht)).normal _ _ ha ha

omit [IsProbabilityMeasure μ] in
lemma stationary (ha : 0 < a) (hτ : 0 < τ) (w : ℝ) :
    Stationary μ (slope H a τ w) 1 := by
  refine ⟨fun _ ht => h.white ha hτ w ht,?_⟩
  intro t ht x y
  have he := h.observe ha hτ w ht (x-y) 0
  rw [sub_zero] at he
  have hs := he.trans (h.observe ha hτ w ht x y).symm
  exact hs.comp (u := fun z => z.1-z.2) (measurable_fst.sub measurable_snd)

omit [IsProbabilityMeasure μ] in
lemma location (h₀ : MemLp (fun ω => H 1 ω 0-H 0 ω 0) 2 μ) (x : ℝ) :
    MemLp (fun ω => H 1 ω x-H 0 ω 0) 2 μ := by
  have hb := h.brownian 1 one_pos.le
  rcases le_total 0 x with hx|hx
  · have hu := Normal.finite (hb.law _ _ hx) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    simpa only [Pi.add_def,sub_add_sub_cancel] using hu.add h₀
  · have hu := Normal.finite (hb.law _ _ hx) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    simpa only [Pi.sub_def,sub_sub_sub_cancel_left] using h₀.sub hu

omit [IsProbabilityMeasure μ] in
lemma control (ha : 0 < a) (hτ : 0 < τ) (w : ℝ)
    (h₀ : MemLp (fun ω => H 1 ω 0-H 0 ω 0) 2 μ) : HeightControl μ (slope H a τ w) := by
  intro t ht
  let u := width (τ*t)
  let z := -(a*w*t)*u⁻¹
  let r := (Real.sqrt (2*a))⁻¹
  let D := fun (n : ℕ) ω => r * (H (τ*t) ω (a*((n:ℝ)-w*t)) - H 0 ω (a*n))
  let X := fun ω => r * (Real.sqrt u * (H 1 ω z - H 0 ω 0))
  have hD (n : ℕ) : IdentDistrib (D n) X μ μ := by
    have g := h.scale _ (mul_pos hτ ht) (a*((n:ℝ)-w*t)) (a*n) a ha
    rw [show a*((n:ℝ)-w*t)-a*n = -(a*w*t) by ring] at g
    exact (g.comp measurable_fst).const_mul r
  have hx : MemLp X 2 μ := ((h.location h₀ z).const_smul (Real.sqrt u)).const_smul r
  refine ⟨raw μ X 2,D,fun n => (hD n).memLp_iff.mpr hx,fun n => ?_,fun n => ?_⟩
  · exact ((hD n).comp (u := fun x => x^2) (by fun_prop)).integral_eq.le
  · filter_upwards with ω
    simp only [D,slope,increment,Pi.sub_apply,Nat.cast_add,Nat.cast_one,mul_zero,sub_zero,r]
    rw [show a*((n:ℝ)+1-w*t) = a*((n:ℝ)-w*t)+a by ring,
      show a*((n:ℝ)+1) = a*n+a by ring]
    ring

theorem growth (ha : 0 < a) (hτ : 0 < τ) (w : ℝ)
    (h₀ : MemLp (fun ω => H 1 ω 0-H 0 ω 0) 2 μ)
    (hu : UnitLaw (unitKernel μ H)) : GrowthMode μ (slope H a τ w) :=
  growth_of_kpz w (div_pos (width_pos hτ) ha) (h.stationary ha hτ w)
    (h.gaussian ha hτ w) (h.control ha hτ w h₀) hu
    (fun _ ht => h.covariance ha hτ w ht)

end Scaling
end Height
end Kpz.ModeExclusion
