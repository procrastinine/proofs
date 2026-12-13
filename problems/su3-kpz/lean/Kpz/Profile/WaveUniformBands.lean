module

public import Kpz.Profile.WaveUniformExit

/-!
# Integrating the band and exit estimates

The pathwise estimates use two time integrals. Their first moments
follow from bounds at each time against the original cut measure.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d h M e a : ℝ}

/-- A bound on the mean at each time. Measurability in both arguments
allows integration over the time variable. -/
structure Marginal (ν : Measure Ω) (q : ℝ → Ω → ℝ) (A : ℝ) : Prop where
  measurable : Measurable (Function.uncurry q)
  integrable : ∀ t, Integrable (q t) ν
  bound : ∀ t, (∫ y, q t y ∂ν) ≤ A

theorem Marginal.accumulated {ν : Measure Ω} [SFinite ν]
    {q : ℝ → Ω → ℝ} {A : ℝ} (H : Marginal ν q A)
    (hq : ∀ t y, 0 ≤ q t y) (hh : 0 ≤ h) :
    (∀ᵐ y ∂ν, IntegrableOn (fun t => q t y) (Icc 0 h)) ∧
    Integrable (fun y => ∫ t in Icc 0 h, q t y) ν ∧
    (∫ y, ∫ t in Icc 0 h, q t y ∂volume ∂ν) ≤ h*A := by
  have hi : Integrable (Function.uncurry q) ((volume.restrict (Icc 0 h)).prod ν) := by
    apply (integrable_prod_iff H.measurable.aestronglyMeasurable).mpr
    refine ⟨.of_forall H.integrable,?_⟩
    have hm := H.measurable.stronglyMeasurable.norm.integral_prod_right' (ν := ν)
    refine (integrable_const A).mono' hm.aestronglyMeasurable (.of_forall fun t => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs,abs_of_nonneg (hq _ _)]
    rw [abs_of_nonneg (integral_nonneg (hq t))]
    exact H.bound t
  refine ⟨hi.prod_left_ae,hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_left (integrable_const A) H.bound).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hh,smul_eq_mul]

def tail (D : Cut Ω) (M : ℝ) (y : Ω) : ℝ :=
  if |D.p 0 y| ≤ M/2 then 0 else 1

def crossing (D : Cut Ω) (w : ℝ → Ω → ℝ) (M t : ℝ) (y : Ω) :=
  shell M (fun b => D.p b y) (fun b => w b y) t

def cost (D : Cut Ω) (w : ℝ → Ω → ℝ) (r s : ℝ → ℝ → Ω → ℝ)
    (M e t : ℝ) (y : Ω) :=
  deficit M e (fun b => D.p b y) (fun b => w b y) (fun b => r e b y) (fun b => s e b y) t

/-- Band estimates for the velocity and its smoothed approximants.
The approximants are indexed by width and time, in that order. -/
structure Data (D : Cut Ω) (d : ℝ) where
  w : ℝ → Ω → ℝ
  r : ℝ → ℝ → Ω → ℝ
  s : ℝ → ℝ → Ω → ℝ
  finite : SFinite D.ν
  initial : w 0 = D.ω
  path : ∀ᵐ y ∂D.ν, Primitive (fun b => D.p b y) (fun b => w b y)
  smooth : ∀ e, 0 < e → e ≤ 1/4 → ∀ᵐ y ∂D.ν,
    Primitive (fun b => r e b y) (fun b => s e b y)
  outside : ∀ M, 1 ≤ M → Integrable (tail D M) D.ν ∧ (∫ y, tail D M y ∂D.ν) ≤ 4/M
  shellMean : ∀ M, 1 ≤ M →
    Marginal D.ν (crossing D w M) (10^10 * d * √M * log (2*d)^2)
  bandMean : ∀ M, 1 ≤ M → ∀ e, 0 < e → e*√M ≤ 1/4 →
    Marginal D.ν (cost D w r s M e) ((6*10^12) * d * M * log (2*d/e)^3)

def inside (D : Cut Ω) (M h : ℝ) (y : Ω) := ∀ t ∈ Icc 0 h, |D.p t y| ≤ M

namespace Data

variable (H : Data D d)
include H

theorem exceptional (hM : 1 ≤ M) (hh : 0 ≤ h) :
    ∃ E : Ω → ℝ, Integrable E D.ν ∧ (∀ y, 0 ≤ E y) ∧
      (∀ᵐ y ∂D.ν, ¬inside D M h y → 1 ≤ E y) ∧
      (∫ y, E y ∂D.ν) ≤ 4/M + (2/M)*(h*(10^10 * d * √M * log (2*d)^2)) := by
  let _ := H.finite
  have hm : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨hi,hi'⟩ := H.outside _ hM
  obtain ⟨ha,hb,hc⟩ := (H.shellMean _ hM).accumulated
    (fun _ _ => shell_nonneg _ _ _ _) hh
  let C := fun y => ∫ t in Icc 0 h, crossing D H.w M t y
  have hz (y) : 0 ≤ 2/M * C y := mul_nonneg (by positivity)
    (integral_nonneg (fun _ => shell_nonneg _ _ _ _))
  refine ⟨fun y => tail D M y + 2/M * C y, hi.add (hb.const_mul _),?_,?_,?_⟩
  · intro y
    exact add_nonneg (by unfold tail; split <;> norm_num) (hz y)
  · filter_upwards [ha,H.path] with y hy hy'
    intro he
    unfold tail
    split_ifs with h₀
    · rw [zero_add,div_mul_eq_mul_div,le_div_iff₀ hm]
      unfold inside at he
      push Not at he
      have ht : M/2 ≤ C y := exit hy' hm h₀ he hy
      linarith only [ht]
    · exact le_add_of_nonneg_right (hz _)
  · rw [integral_add hi (hb.const_mul _),integral_const_mul]
    exact add_le_add hi' (mul_le_mul_of_nonneg_left hc (by positivity))

theorem short (hM : 1 ≤ M) (he : 0 < e) (he' : e*√M ≤ 1/4) :
    ∃ E : Ω → ℝ, Integrable E D.ν ∧ (∀ y, 0 ≤ E y) ∧
      (∀ᵐ y ∂D.ν, inside D M e y →
        ∀ a ∈ Icc (e/2) e, |D.slope a y - D.ω y| ≤ E y) ∧
      (∫ y, E y ∂D.ν) ≤ 4*e*((6*10^12) * d * M * log (2*d/e)^3) := by
  let _ := H.finite
  let q := cost D H.w H.r H.s M e
  have hz (t y) : 0 ≤ q t y := deficit_nonneg M he _ _ _ _ _
  have A := H.bandMean M hM e he he'
  obtain ⟨ha,hb,hc⟩ := A.accumulated hz he.le
  have hi := A.integrable 0
  have hu : e ≤ 1/4 := (le_mul_of_one_le_right he.le (Real.one_le_sqrt.mpr hM)).trans he'
  refine ⟨fun y => e*q 0 y + 3 * ∫ t in Icc 0 e, q t y,
    (hi.const_mul _).add (hb.const_mul _),?_,?_,?_⟩
  · intro y
    exact add_nonneg (mul_nonneg he.le (hz _ _))
      (mul_nonneg (by norm_num) (integral_nonneg fun t => hz t y))
  · filter_upwards [ha,H.path,H.smooth e he hu] with y hy hp hr
    intro h a h'
    rw [← H.initial]
    exact local_slope hp hr he h' h hy
  · rw [integral_add (hi.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (A.bound 0) he.le)
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3))).trans_eq ?_
    ring

end Data

end Clock

end Kpz.Profile.UniformColour.Certificate
