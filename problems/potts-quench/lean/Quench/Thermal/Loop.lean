module

public import Quench.Thermal.Bridge

/-!
# Constancy below the first angular frequency

On a period strip a holomorphic function of growth strictly slower than
the first Fourier exponential has no positive cosine coefficient, if its
real boundary values have reflection symmetry. The proof deforms each
positive harmonic vertically and uses Fourier uniqueness on the circle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real Interval

namespace Quench.Thermal

structure PeriodStrip (B : ℂ → ℂ) : Prop where
  analytic : ∀ z, z.re ∈ Icc 0 (2*π) → AnalyticAt ℂ B z
  period : ∀ y : ℝ, B (↑(2*π) + y*I) = B (y*I)
  growth : ∃ p M : ℝ, p < 1 ∧ 0 ≤ M ∧ ∀ z, z.re ∈ Icc 0 (2*π) → 0 ≤ z.im →
    ‖B z‖ ≤ M * Real.exp (p*z.im)

variable {B : ℂ → ℂ} {f : ℝ → ℝ} {m : ℕ}

theorem PeriodStrip.vanishing (h : PeriodStrip B) (hm : m ≠ 0) :
    (∫ t : ℝ in (0:ℝ)..2*π, exp (m * ((t:ℂ)*I)) * B t) = 0 := by
  let F (z : ℂ) := exp (m * (z*I)) * B z
  obtain ⟨p,M,hp,hM,hb⟩ := h.growth
  have hr : 0 < m-p := sub_pos.mpr (hp.trans_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm))
  have hd (z : ℂ) (hz : z.re ∈ Icc 0 (2*π)) : DifferentiableAt ℂ F z :=
    (show DifferentiableAt ℂ (fun z : ℂ => exp (m * (z*I))) z by fun_prop).mul
      (h.analytic z hz).differentiableAt
  have hf (z : ℂ) (hz : z.re ∈ Icc 0 (2*π)) (hi : 0 ≤ z.im) :
      ‖F z‖ ≤ M * decay (m-p) z.im := by
    rw [show F z = _ from rfl,norm_mul,norm_exp]
    refine (mul_le_mul_of_nonneg_left (hb z hz hi) (Real.exp_pos _).le).trans_eq ?_
    simp only [decay,mul_re,natCast_re,natCast_im,I_re,I_im,mul_zero,mul_one,sub_zero,
      zero_mul,zero_sub]
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have hv (a : ℝ) (ha : a ∈ Icc 0 (2*π)) :
      IntegrableOn (fun t : ℝ => F (a+t*I)) (Ioi 0) := by
    have hc : Continuous (fun t : ℝ => F (a+t*I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (hd _ (by simpa using ha)).continuousAt.comp
        (f := fun y : ℝ => (a:ℂ)+y*I) (by fun_prop)
    refine ((decay_integrable hr 0).const_mul M).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa using hf (a+t*I) (by simpa using ha) (by simpa using (show 0 < t from ht).le)
  have hl : Tendsto F (comap im atTop ⊓ 𝓟 (Icc (0:ℝ) (2*π) ×ℂ univ)) (𝓝 0) := by
    have ht : Tendsto im (comap im atTop ⊓ 𝓟 (Icc (0:ℝ) (2*π) ×ℂ univ)) atTop :=
      tendsto_comap.mono_left inf_le_left
    have he : Tendsto (fun z => M * decay (m-p) z.im)
        (comap im atTop ⊓ 𝓟 (Icc (0:ℝ) (2*π) ×ℂ univ)) (𝓝 0) := by
      simpa only [decay,mul_zero,Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul M
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [ht.eventually (eventually_ge_atTop 0),
      (show ∀ᶠ z in comap im atTop ⊓ 𝓟 (Icc (0:ℝ) (2*π) ×ℂ univ),
        z ∈ Icc (0:ℝ) (2*π) ×ℂ univ from le_principal_iff.mp inf_le_right)] with z hz hs
    exact hf z hs.1 hz
  have ht : 0 ≤ 2*π := by positivity
  have hc : ContinuousOn F ([[0,2*π]] ×ℂ Ici 0) := by
    rw [uIcc_of_le ht]
    exact fun z hz => (hd z hz.1).continuousAt.continuousWithinAt
  have hp' (y : ℝ) : F (↑(2*π) + y*I) = F (y*I) := by
    unfold F
    rw [h.period,add_mul,mul_add,Complex.exp_add,ofReal_mul,ofReal_ofNat,
      Complex.exp_nat_mul _ m,exp_two_pi_mul_I,one_pow,one_mul]
  have hh := integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
    0 hc ∅ countable_empty (fun z hz => hd z (by
      have he := hz.1.1
      rw [min_eq_left ht,max_eq_right ht] at he
      exact Ioo_subset_Icc_self he))
    (hv 0 ⟨le_rfl,ht⟩) (hv _ ⟨ht,le_rfl⟩) (by rwa [uIcc_of_le ht])
  simp only [hp',ofReal_zero,zero_mul,zero_add,add_zero,add_sub_cancel_right] at hh
  exact hh

theorem PeriodStrip.coefficient (h : PeriodStrip B) (hm : m ≠ 0)
    (hc : Continuous f) (hs : ∀ t, f (2*π-t) = f t)
    (he : ∀ t ∈ Ioc (0:ℝ) (2*π), B t = ↑(f t)) : Thermal.coefficient f m = 0 := by
  have hi : Integrable f circle := (hc.intervalIntegrable 0 (2*π)).1
  have hh := integer_harmonic hi hs m
  rw [Int.natAbs_natCast] at hh
  apply ofReal_eq_zero.mp
  rw [← hh]
  refine Eq.trans ?_ (h.vanishing hm)
  rw [intervalIntegral.integral_of_le (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [he t ht]
  push_cast
  ring_nf

theorem constant_strip (a : ℝ) : PeriodStrip (fun _ => ↑a) := by
  refine ⟨fun _ _ => analyticAt_const,fun _ => rfl,0,‖(a:ℂ)‖,zero_lt_one,norm_nonneg _,?_⟩
  intro z _ _
  simp

theorem PeriodStrip.constant (h : PeriodStrip B) (hc : Continuous f)
    (hs : ∀ t, f (2*π-t) = f t) (he : ∀ t ∈ Ioc (0:ℝ) (2*π), B t = ↑(f t)) :
    ∃ a, ∀ t ∈ Ioc (0:ℝ) (2*π), f t = a := by
  let a := Thermal.coefficient f 0 / (2*π)
  refine ⟨a,fun t ht => sub_eq_zero.mp (coefficient_zero_ext (f := fun θ => f θ - a)
    (hc.sub continuous_const) (fun y => by rw [hs]) ?_ t ht)⟩
  intro m
  have hi : Integrable (fun θ => f θ * Real.cos (m*θ)) circle :=
    ((hc.mul (show Continuous (fun θ => Real.cos (m*θ)) by fun_prop)).intervalIntegrable 0 (2*π)).1
  have hj : Integrable (fun θ => a * Real.cos (m*θ)) circle :=
    ((continuous_const.mul (show Continuous (fun θ => Real.cos (m*θ)) by
      fun_prop)).intervalIntegrable 0 (2*π)).1
  simp only [Thermal.coefficient,sub_mul]
  rw [integral_sub hi hj]
  change Thermal.coefficient f m - Thermal.coefficient (fun _ => a) m = 0
  by_cases hm : m = 0
  · rw [hm,sub_eq_zero]
    have hz : Thermal.coefficient (fun _ => a) 0 = 2*π*a := by
      simp only [Thermal.coefficient,circle,Nat.cast_zero,zero_mul,Real.cos_zero,mul_one]
      rw [← intervalIntegral.integral_of_le (by positivity),intervalIntegral.integral_const,
        sub_zero,smul_eq_mul]
    rw [hz,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
  · rw [h.coefficient hm hc hs he,
      (constant_strip a).coefficient hm continuous_const (fun _ => rfl) (fun _ _ => rfl),sub_zero]

end Quench.Thermal
end
