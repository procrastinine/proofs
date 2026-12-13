module

public import Kpz.Profile.WaveAngleLogBound
public import Kpz.Profile.WaveAngleHolomorphic
public import Kpz.Profile.WaveStripMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First moments of lifted phases along radial segments

The analytic path starts with a principal argument of absolute value at
most π. Integrating a derivative estimate from there controls the lift,
including its winding number. Measurability away from the strip uses a
fixed sequence of difference quotients.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℂ → ℂ} {c : ℂ} {B n t : ℝ}


attribute [local irreducible] pathDerivative

lemma measurable_path (hm : Measurable (Function.uncurry f)) :
    Measurable (fun p : Ω × ℂ => pathDerivative (f p.1) p.2) := by
  have h : Measurable (fun p : ℂ × Ω => f p.2 p.1) := hm.comp measurable_swap
  exact (strip_derivative h).comp measurable_swap

lemma measurable_derivative (hm : Measurable (Function.uncurry f))
    (ha : ∀ ω, AnalyticOnNhd ℂ (f ω) strip) (hc : c ∈ strip) :
    Measurable (fun ω => deriv (f ω) c) := by
  have he : (fun ω => deriv (f ω) c) = (fun ω => pathDerivative (f ω) c) :=
    funext fun ω => (pathDerivative_eq (ha ω c hc).differentiableAt).symm
  rw [he]
  exact (measurable_path hm).comp measurable_prodMk_right

lemma radial_coordinates {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (c : ℂ) :
    |((s:ℂ)*c).re| ≤ |c.re| ∧ |((s:ℂ)*c).im| ≤ |c.im| := by
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,abs_mul,abs_of_nonneg hs.1]
  exact ⟨mul_le_of_le_one_left (abs_nonneg _) hs.2,
    mul_le_of_le_one_left (abs_nonneg _) hs.2⟩

lemma radial_mem (hc : c ∈ strip) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (s:ℂ)*c ∈ strip :=
  (radial_coordinates hs c).2.trans_lt hc

lemma segment_ineq {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g strip)
    (hc : c ∈ strip) (h₀ : ‖g 0‖ ≤ π) :
    ‖g c‖ ≤ π + ‖c‖ * ∫ s in Ioc (0:ℝ) 1, ‖pathDerivative g ((s:ℂ)*c)‖ := by
  let h (s : ℝ) := g ((s:ℂ)*c)
  let h' (s : ℝ) := deriv g ((s:ℂ)*c) * c
  have hd (s) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt h (h' s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hg := (ha _ (radial_mem hc hs)).differentiableAt.hasDerivAt
    exact (hg.comp (s:ℂ) (hasDerivAt_mul_const c)).comp_ofReal
  have hi : IntervalIntegrable h' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (ha.deriv.continuousOn.comp
      (show ContinuousOn (fun s : ℝ => (s:ℂ)*c) _ by fun_prop)
      (fun _ hs => radial_mem hc hs)).mul continuousOn_const
  have he := intervalIntegral.norm_integral_le_integral_norm (f := h') (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,intervalIntegral.integral_of_le zero_le_one]
    at he
  simp only [h,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul] at he
  refine (norm_le_norm_sub_add (g c) (g 0)).trans ?_
  rw [add_comm π]
  refine add_le_add (he.trans_eq ?_) h₀
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [pathDerivative_eq (ha _ (radial_mem hc (Ioc_subset_Icc_self hs))).differentiableAt]
  unfold h'
  rw [norm_mul,mul_comm]

theorem segment_first_moment (hm : Measurable (Function.uncurry f))
    (ha : ∀ ω, AnalyticOnNhd ℂ (f ω) strip) (hc : c ∈ strip)
    (h₀ : ∀ ω, ‖f ω 0‖ ≤ π)
    (h : ∀ w : ℂ, |w.re| ≤ |c.re| → |w.im| ≤ |c.im| →
      Integrable (fun ω => ‖deriv (f ω) w‖) μ ∧ ∫ ω, ‖deriv (f ω) w‖ ∂μ ≤ B) :
    Integrable (fun ω => f ω c) μ ∧
      ∫ ω, ‖f ω c‖ ∂μ ≤ π + ‖c‖ * B := by
  let g (ω : Ω) (s : ℝ) := ‖pathDerivative (f ω) ((s:ℂ)*c)‖
  have hg : Measurable (Function.uncurry g) := (measurable_path hm).norm.comp
    (measurable_fst.prodMk (measurable_snd.complex_ofReal.mul (measurable_const (a := c))))
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hi : ∀ᵐ s ∂ν, Integrable (fun ω => g ω s) μ ∧ ∫ ω, g ω s ∂μ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with s hs
    have hs' := Ioc_subset_Icc_self hs
    have he (ω) : g ω s = ‖deriv (f ω) ((s:ℂ)*c)‖ :=
      congrArg norm (pathDerivative_eq (ha ω _ (radial_mem hc hs')).differentiableAt)
    simp only [he]
    exact h _ (radial_coordinates hs' c).1 (radial_coordinates hs' c).2
  obtain ⟨_,ha',hb'⟩ := integral_bound_prod hg (fun _ _ => norm_nonneg _) hi (integrable_const B)
  have hb : ∫ ω, ∫ s, g ω s ∂ν ∂μ ≤ B := by
    refine hb'.trans_eq ?_
    unfold ν
    rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const]
    simp
  have hh (ω) := segment_ineq (ha ω) hc (h₀ ω)
  have hn := (integrable_const (μ := μ) π).add (ha'.const_mul ‖c‖)
  have hk : Integrable (fun ω => f ω c) μ :=
    hn.mono' (hm.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall hh)
  refine ⟨hk,(integral_mono hk.norm hn hh).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (ha'.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end Kpz.Profile.Cut.Angle
