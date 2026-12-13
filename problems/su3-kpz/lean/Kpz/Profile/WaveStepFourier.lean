import Kpz.Profile.WaveStepMixture
import Kpz.Profile.WaveStepStrong

/-!
# Identification of the real representative

Fourier inversion of the symmetrically truncated density gives the
finite sine transform. These continuous functions converge everywhere
to the kernel mixture and in L² to the inverse transform of the
limiting density, identifying the two functions almost everywhere.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
variable {L : ℝ}

private lemma pair_integral {f : ℝ → ℂ} (hf : Continuous f) (hL : 0 ≤ L) :
    (∫ ξ in Icc (-L) L, f ξ) = ∫ ξ in (0:ℝ)..L, f ξ + f (-ξ) := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hj : IntervalIntegrable (fun ξ => f (-ξ)) volume 0 L :=
    (hf.comp continuous_neg).intervalIntegrable _ _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith : -L ≤ L),intervalIntegral.integral_add (hi _ _) hj,
    intervalIntegral.integral_comp_neg f,neg_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

private def integrand (G : ℝ → ℝ) (x ξ : ℝ) : ℂ :=
  Complex.exp ((-2 * π * ξ * x : ℝ) * Complex.I) • density G ξ

private lemma integrand_pair (he : Function.Even G) (x ξ : ℝ) :
    integrand G x ξ + integrand G x (-ξ) =
      ((2 * (sin (x * angular ξ) * (angular ξ * G (angular ξ))) : ℝ) : ℂ) := by
  have h₁ : -2*π*ξ*x = -(x * angular ξ) := by unfold angular;ring
  have h₂ : -2*π*(-ξ)*x = x * angular ξ := by unfold angular;ring
  have h₃ : angular (-ξ) = -angular ξ := by unfold angular;ring
  unfold integrand density
  rw [h₁,h₂,h₃,he,smul_eq_mul,smul_eq_mul,Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I,Real.sin_neg,Real.cos_neg]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem truncated_transform (hc : Continuous G) (he : Function.Even G)
    (hL : 0 ≤ L) (x : ℝ) :
    𝓕 ((Icc (-L) L).indicator (density G)) x = (sineTransform G (angular L) x : ℂ) := by
  have hd := density_continuous hc
  have hi : Continuous (integrand G x) := by unfold integrand;fun_prop
  rw [Real.fourier_real_eq_integral_exp_smul,← indicator_smul,
    integral_indicator measurableSet_Icc]
  change (∫ ξ in Icc (-L) L, integrand G x ξ) = _
  rw [pair_integral hi hL]
  simp_rw [integrand_pair he,intervalIntegral.integral_ofReal]
  apply congrArg Complex.ofReal
  let g (p : ℝ) := sin (x*p) * (p * G p)
  change (∫ ξ in (0:ℝ)..L, 2 * g (2*π*ξ)) = (∫ p in (0:ℝ)..(2*π*L), g p) / π
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g (by positivity : (2:ℝ)*π ≠ 0),
    mul_zero,smul_eq_mul]
  field_simp

private lemma trunc_density_ae (hc : Continuous G) (he : Function.Even G)
    (hu : MemLp (density G) 2 volume) (hL : 0 ≤ L) :
    ⇑(𝓕 (trunc (hu.toLp _) L) : Signal) =ᵐ[volume]
      fun x => (sineTransform G (angular L) x : ℂ) := by
  let f := (Icc (-L) L).indicator (density G)
  have hi : Integrable f :=
    (density_continuous hc).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hm : MemLp f 2 volume := hu.indicator measurableSet_Icc.nullMeasurableSet
  have hx : trunc (hu.toLp _) L = hm.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [trunc_ae (hu.toLp _) L,hu.coeFn_toLp,hm.coeFn_toLp] with x ha hb hc
    rw [ha,hc]
    unfold f
    by_cases hz : x ∈ Icc (-L) L <;> simp [hz,hb]
  rw [hx]
  exact (transform hi hm).trans (.of_forall (truncated_transform hc he hL))

theorem represents (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (hμ : FrequencyLaw G μ) : Represents G (profile μ) := by
  have hg := density_memLp h hd hH h0 ht
  let u := hg.toLp (density G)
  refine ⟨u,hg.coeFn_toLp,?_⟩
  have hL : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨ns,hns,hx⟩ := (trunc_fourier_tendsto u hL).exists_seq_tendsto_ae
  have ha : ∀ᵐ x, ∀ n : ℕ, (𝓕 (trunc u n) : Signal) x =
      (sineTransform G (angular n) x : ℂ) :=
    ae_all_iff.mpr fun _ => trunc_density_ae h.continuous (h.even hd hH h0 ht) hg (by positivity)
  have hd : Tendsto (fun i => angular (ns i)) atTop atTop :=
    (hL.comp hns.tendsto_atTop).const_mul_atTop (by positivity : (0:ℝ)<2*π)
  filter_upwards [hx,ha] with x hx ha
  refine tendsto_nhds_unique hx ?_
  simp_rw [ha]
  exact (Complex.continuous_ofReal.tendsto _).comp ((sineTransform_tendsto hμ x).comp hd)

theorem strong_step (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    ∃ δ : ℝ, Convergence q (profile μ) δ :=
  convergence h hd hH h0 ht (represents h hd hH h0 ht hμ)

end Kpz.Profile.Step
