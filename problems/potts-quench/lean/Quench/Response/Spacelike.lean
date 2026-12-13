module

public import Quench.Response.Filter
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Compact spacelike tests

In null coordinates a rectangle in the positive quadrant is spacelike. For a spectral
measure on the cone we impose equality of the two orderings only against products of
real smooth test functions supported in this quadrant. A sequence of positive tests
of decreasing width then gives the resolvent front without an additional assumption
at the edge or at the origin.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex Metric
open scoped NNReal ComplexConjugate ContDiff FourierTransform

namespace Quench

/-- A real test function supported strictly inside the positive half-line. -/
structure NullTest (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  positive : tsupport f ⊆ Ioi 0

def packet (f : ℝ → ℝ) (a : ℝ) := ∫ r : ℝ, wave a r * (f r : ℂ)

def pairPacket (f g : ℝ → ℝ) (p : Cone) : ℂ :=
  packet f p.1 * packet g (-(p.2 : ℝ))

/-- The commutator as a distribution vanishes against product tests strictly inside
the spacelike quadrant. They suffice since our argument uses only such tests. -/
def Spacelike (μ : Measure Cone) : Prop :=
  ∀ f g : ℝ → ℝ, NullTest f → NullTest g →
    conj (∫ p, pairPacket f g p ∂μ) = ∫ p, pairPacket f g p ∂μ

variable {f g : ℝ → ℝ} {μ : Measure Cone}

theorem NullTest.translate (hf : NullTest f) {r : ℝ} (hr : 0 ≤ r) :
    NullTest (fun t => f (t - r)) := by
  refine ⟨hf.smooth.comp (contDiff_id.sub contDiff_const),
    hf.compact.comp_homeomorph (Homeomorph.subRight r), ?_⟩
  have h : tsupport (fun t => f (t - r)) ⊆ (fun t => t - r) ⁻¹' tsupport f :=
    closure_minimal (fun _ hx => subset_closure hx)
      (isClosed_closure.preimage (by fun_prop))
  intro x hx
  have hp : 0 < x - r := hf.positive (h hx)
  exact mem_Ioi.mpr (by linarith)

theorem packet_translate (f : ℝ → ℝ) (a r : ℝ) :
    packet (fun t => f (t - r)) a = wave a r * packet f a := by
  rw [packet, ← integral_add_right_eq_self _ r, packet, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [add_sub_cancel_right, wave_add]
  ring

theorem Spacelike.noSignal (hs : Spacelike μ) (hf : NullTest f) (hg : NullTest g) :
    NoSignal μ (pairPacket f g) := by
  intro r s hr hs'
  have h := hs _ _ (hf.translate hr) (hg.translate hs')
  simpa only [pairPacket, packet_translate, phase,
    mul_mul_mul_comm (wave _ r) (packet f _)] using h

theorem packet_fourier (f : ℝ → ℝ) (a : ℝ) :
    packet f a = 𝓕 (fun t => (f t : ℂ)) (-a / (2 * Real.pi)) := by
  rw [packet, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [wave, smul_eq_mul]
  rw [show -2 * Real.pi * t * (-a / (2 * Real.pi)) = a * t by
    have hp := Real.pi_pos
    field_simp]

theorem packet_continuous (h : Continuous f) (hK : HasCompactSupport f) : Continuous (packet f) := by
  have h : Integrable (fun t => (f t : ℂ)) volume :=
    (h.integrable_of_hasCompactSupport hK).ofReal
  have hc : Continuous (𝓕 (fun t => (f t : ℂ)) : ℝ → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h
  simp_rw [show packet f = fun a => 𝓕 (fun t => (f t : ℂ)) (-a / (2 * Real.pi)) from
    funext (packet_fourier f)]
  exact hc.comp (by fun_prop : Continuous (fun a : ℝ => -a / (2 * Real.pi)))

theorem NullTest.packet_continuous (hf : NullTest f) : Continuous (packet f) :=
  Quench.packet_continuous hf.smooth.continuous hf.compact

/-- The compact test contributes two inverse powers in its null energy. -/
theorem packet_decay (h : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) :
    ∃ C : ℝ, ∀ a, ‖packet f a‖ ≤ C * ((1 + |a|)⁻¹) ^ 2 := by
  let F : ℝ → ℂ := fun t => f t
  have hs : ContDiff ℝ (↑(2 : ℕ)) F :=
    Complex.ofRealCLM.contDiff.comp (h.of_le (by simp))
  have hi : ∀ k ≤ (2 : ℕ), Integrable (iteratedDeriv k F) volume := by
    intro k hk
    have hk' : HasCompactSupport (iteratedDeriv k F) := by
      clear hk
      induction k with
      | zero =>
        rw [iteratedDeriv_zero]
        exact hK.comp_left (g := Complex.ofReal) ofReal_zero
      | succ n ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
    exact (hs.continuous_iteratedDeriv _ (by exact_mod_cast hk)).integrable_of_hasCompactSupport hk'
  let D := (∫ t, ‖F t‖) + ((2 * Real.pi) ^ 2)⁻¹ * ∫ t, ‖iteratedDeriv 2 F t‖
  let K := 2 * (1 + (2 * Real.pi) ^ 2)
  refine ⟨K * D, fun a => ?_⟩
  let u := -a / (2 * Real.pi)
  have he : a = -(2 * Real.pi) * u := by
    unfold u
    have hp := Real.pi_pos
    field_simp
  have hsq : a ^ 2 = (2 * Real.pi) ^ 2 * u ^ 2 := by
    calc
      a ^ 2 = (-(2 * Real.pi) * u) ^ 2 := congrArg (· ^ 2) he
      _ = _ := by ring
  have hb : (1 + |a|) ^ 2 ≤ K * (1 + |u| ^ 2) := by
    unfold K
    have hh : (1 + |a|) ^ 2 ≤ 2 * (1 + a ^ 2) := by nlinarith [sq_nonneg (1 - |a|), sq_abs a]
    rw [sq_abs, hsq] at *
    nlinarith [sq_nonneg u, sq_nonneg (2 * Real.pi)]
  rw [packet_fourier, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.one_add_pow_mul_norm_fourier_le hs hi u)
    (by unfold K; positivity)

theorem NullTest.packet_decay (hf : NullTest f) :
    ∃ C : ℝ, ∀ a, ‖packet f a‖ ≤ C * ((1 + |a|)⁻¹) ^ 2 :=
  Quench.packet_decay hf.smooth hf.compact

theorem pairPacket_measurable (hf : NullTest f) (hg : NullTest g) : Measurable (pairPacket f g) := by
  unfold pairPacket
  apply Continuous.measurable
  exact (hf.packet_continuous.comp (by fun_prop : Continuous (fun p : Cone => (p.1 : ℝ)))).mul
    (hg.packet_continuous.comp (by fun_prop : Continuous (fun p : Cone => -(p.2 : ℝ))))

theorem pairPacket_integrable (hμ : Integrable weight μ) (hf : NullTest f) (hg : NullTest g) :
    Integrable (pairPacket f g) μ := by
  obtain ⟨C, hC⟩ := hf.packet_decay
  obtain ⟨D, hD⟩ := hg.packet_decay
  refine (hμ.const_mul (C * D)).mono' (pairPacket_measurable hf hg).aestronglyMeasurable
    (ae_of_all μ fun p => ?_)
  rw [pairPacket, norm_mul]
  refine (mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC _))).trans_eq ?_
  rw [mul_mul_mul_comm, abs_neg, abs_of_nonneg p.1.coe_nonneg, abs_of_nonneg p.2.coe_nonneg,
    weight, mul_pow]

private def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private def bump (n : ℕ) : ContDiffBump (2 * radius n) :=
  ⟨radius n / 2, radius n, half_pos (radius_pos n), half_lt_self (radius_pos n)⟩

private def test (n : ℕ) : ℝ → ℝ := (bump n).normed volume

private theorem test_support (n : ℕ) {r : ℝ} (h : r ∈ tsupport (test n)) :
    radius n ≤ r ∧ r ≤ 3 * radius n := by
  rw [test, ContDiffBump.tsupport_normed_eq, mem_closedBall, Real.dist_eq, abs_le] at h
  change -(radius n) ≤ r - 2 * radius n ∧ r - 2 * radius n ≤ radius n at h
  constructor <;> linarith

private theorem test_null (n : ℕ) : NullTest (test n) :=
  ⟨(bump n).contDiff_normed, (bump n).hasCompactSupport_normed,
    fun _ h => (radius_pos _).trans_le (test_support n h).1⟩

private theorem test_nonneg (n : ℕ) (r : ℝ) : 0 ≤ test n r := (bump n).nonneg_normed _

private theorem test_mass (n : ℕ) : ∫ r, test n r = 1 := (bump n).integral_normed

private theorem test_integrable (n : ℕ) : Integrable (test n) volume := (bump n).integrable_normed

private theorem test_bound (n : ℕ) (a : ℝ) : ‖packet (test n) a‖ ≤ 1 := by
  rw [packet, ← test_mass n]
  apply norm_integral_le_of_norm_le (test_integrable n)
  refine ae_of_all _ fun r => ?_
  rw [norm_mul, norm_wave, Complex.norm_of_nonneg (test_nonneg n r), one_mul]

private theorem test_limit (a : ℝ) : Tendsto (fun n => packet (test n) a) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hw : ContinuousAt (wave a) 0 := by unfold wave; fun_prop
  obtain ⟨δ, hδ, hw'⟩ := Metric.continuousAt_iff.mp hw (ε / 2) (half_pos hε)
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hr.eventually (gt_mem_nhds (by linarith : 0 < δ / 3))] with n hn
  have hi : Integrable (fun u => (test n u : ℂ)) volume := (test_integrable n).ofReal
  have hj : Integrable (fun u => wave a u * (test n u : ℂ)) volume :=
    hi.bdd_mul (by unfold wave; fun_prop) (ae_of_all _ fun u => (norm_wave a u).le)
  have hm : ∫ r, (test n r : ℂ) = 1 := by rw [integral_complex_ofReal, test_mass, ofReal_one]
  rw [dist_eq_norm, packet, ← hm, ← integral_sub hj hi]
  have hB : ∫ r, (ε / 2) * test n r = ε / 2 := by rw [integral_const_mul, test_mass, mul_one]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [← hB]
  refine norm_integral_le_of_norm_le ((test_integrable n).const_mul _) (ae_of_all _ fun u => ?_)
  by_cases hu : test n u = 0
  · simp [hu]
  have hm' : u ∈ tsupport (test n) := subset_closure hu
  have ⟨hu₁, hu₂⟩ := test_support n hm'
  have hd : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((radius_pos n).le.trans hu₁)]
    linarith
  have hw'' : ‖wave a u - 1‖ ≤ ε / 2 := by
    have h := (hw' hd).le
    rw [dist_eq_norm, show wave a 0 = 1 by simp [wave]] at h
    exact h
  rw [← sub_one_mul, norm_mul, Complex.norm_of_nonneg (test_nonneg n u)]
  exact mul_le_mul_of_nonneg_right hw'' (test_nonneg n u)

/-- **From causality to the front filters.** Each packet is supported strictly off
the light rays. There is no hypothesis on boundary values of the commutator there. -/
theorem Spacelike.front (hs : Spacelike μ) (hμ : Integrable weight μ) : Front μ := by
  refine front_of_packets hμ (fun n => pairPacket (test n) (test n))
    (fun n => pairPacket_measurable (test_null n) (test_null n))
    (fun n => pairPacket_integrable hμ (test_null n) (test_null n)) ?_ ?_
    (fun n => hs.noSignal (test_null n) (test_null n))
  · intro n p
    rw [pairPacket, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (test_bound _ _)).trans (test_bound _ _)
  · intro p
    simpa only [pairPacket, one_mul] using
      (test_limit (p.1 : ℝ)).mul (test_limit (-(p.2 : ℝ)))

theorem Spacelike.boostInvariant (hs : Spacelike μ) (hμ : Integrable weight μ) :
    BoostInvariant μ := (hs.front hμ).boostInvariant hμ

/-- A common spacelike front and a common sampling of the autocorrelation fix every
spectral observable. -/
theorem spacelike_universality {ν : Measure Cone} (hμ : Integrable weight μ)
    (hν : Integrable weight ν) (hf : Spacelike μ) (hg : Spacelike ν)
    {c e a d : ℝ} (hc : 0 < c) (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = autocorrelation ν e (a + k * d)) :
    μ = ν := discrete_universality hμ hν (hf.front hμ) (hg.front hν) hc he ha hd hm

end Quench
end
