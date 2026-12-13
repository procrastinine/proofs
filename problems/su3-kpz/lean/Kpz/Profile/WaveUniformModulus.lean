module

public import Kpz.Profile.WaveUniformEffective

/-!
# How a spatial displacement changes the limiting height

A second difference of a squared phase distance costs at most twice
the displacement. Dyadic summation gives a modulus of continuity
without requiring the Fourier transform of a cut to be nonnegative.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

private lemma increment (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (h : ℝ) :
    Integrable (fun y => ‖1-phase (h*D.p 0 y)‖^2) D.ν ∧
    (∫ y, ‖1-phase (h*D.p 0 y)‖^2 ∂D.ν) = |h| := by
  by_cases he : h = 0
  · simp [he,phase]
  have hh := single hm hs hc 0 (abs_pos.mpr he)
  have heq : (fun y => ‖1-phase (|h| * D.p 0 y)‖^2) =
      fun y => ‖1-phase (h*D.p 0 y)‖^2 := by
    funext y
    have hz : (1:ℂ) = phase 0 := by simp [phase]
    rw [hz,chord,chord,zero_sub,zero_sub,cos_neg,cos_neg]
    rcases le_total 0 h with h'|h'
    · rw [abs_of_nonneg h']
    · rw [abs_of_nonpos h',neg_mul,cos_neg]
  rw [heq] at hh
  exact ⟨Integrable.of_integral_ne_zero (hh.trans_ne (abs_pos.mpr he).ne'),hh⟩

private lemma half_step (x h p v : ℝ) :
    2*‖phase ((x+h)*p)-phase v‖^2 ≤ ‖phase (x*p)-phase v‖^2 +
    ‖phase ((x+2*h)*p)-phase v‖^2 + 2*‖1-phase (h*p)‖^2 := by
  have hz : (1:ℂ) = phase 0 := by simp [phase]
  rw [hz,chord,chord,chord,chord,zero_sub,cos_neg,
    show x*p-v = ((x+h)*p-v)-h*p by ring,
    show (x+2*h)*p-v = ((x+h)*p-v)+h*p by ring,
    cos_sub ((x+h)*p-v),cos_add ((x+h)*p-v)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.neg_one_le_cos ((x+h)*p-v)))
    (sub_nonneg.mpr (Real.cos_le_one (h*p)))]

private lemma long_step (x h p v : ℝ) :
    ‖phase ((x+h)*p)-phase v‖^2 ≤ 2*‖phase (x*p)-phase v‖^2 + 2*‖1-phase (h*p)‖^2 := by
  have h₀ := norm_sub_le_norm_sub_add_norm_sub (phase ((x+h)*p)) (phase (x*p)) (phase v)
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
  have heq : ‖phase ((x+h)*p)-phase (x*p)‖^2 = ‖1-phase (h*p)‖^2 := by
    have hz : (1:ℂ) = phase 0 := by simp [phase]
    rw [hz,chord,chord,zero_sub,cos_neg,show (x+h)*p-x*p=h*p by ring]
  nlinarith only [heq,h₁,sq_nonneg (‖phase ((x+h)*p)-phase (x*p)‖-‖phase (x*p)-phase v‖)]

theorem modulus (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hf : D.Finite) (x h : ℝ) (k : ℕ) :
    D.limitNorm (x+h)^2 ≤ D.limitNorm x^2 + (k+2)*|h| + D.limitNorm x^2 / 2^k := by
  have hi (z : ℝ) := (memLp_two_iff_integrable_sq_norm
    (hf.1 z).aestronglyMeasurable).mp (hf.1 z)
  induction k generalizing h with
  | zero =>
    obtain ⟨hj,he⟩ := increment hm hs hc h
    have ht := integral_mono (hi (x+h)) (((hi x).const_mul 2).add (hj.const_mul 2))
      (fun y => long_step x h (D.p 0 y) (D.ω y))
    rw [integral_add' ((hi x).const_mul 2) (hj.const_mul 2),integral_const_mul,
      integral_const_mul,he,← second_norm (hf.1 _),← second_norm (hf.1 _)] at ht
    unfold Cut.limitNorm
    norm_num
    linarith only [ht]
  | succ k ih =>
    obtain ⟨hj,he⟩ := increment hm hs hc h
    have ht := integral_mono ((hi (x+h)).const_mul 2)
      (((hi x).add (hi (x+2*h))).add (hj.const_mul 2))
      (fun y => half_step x h (D.p 0 y) (D.ω y))
    rw [integral_add' ((hi x).add (hi (x+2*h))) (hj.const_mul 2),
      integral_add' (hi x) (hi (x+2*h)),integral_const_mul,integral_const_mul,
      he,← second_norm (hf.1 _),← second_norm (hf.1 _),← second_norm (hf.1 _)] at ht
    specialize ih (2*h)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ih
    rw [Nat.cast_succ,pow_succ (2:ℝ) k,← div_div]
    unfold Cut.limitNorm at *
    linarith only [ht,ih]

end Kpz.Profile.UniformColour.Certificate.Clock

namespace Kpz.Profile.UniformColour.Certificate.Effective

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]
  {D : ∀ d, Cut (S d)} {Z : ℝ → ℝ → ℝ} {x v : ℝ}

/-- An eventual bound on the cut measurements also controls their
rectangular limit. -/
theorem bounded_limit (he : Effective D Z) (hx : x ∈ Icc (0:ℝ) 5)
    (hz : Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 v))
    (hb : ∀ᶠ n : ℕ in atTop, (D n).limitNorm x^2 ≤ 3) :
    Tendsto (fun n : ℕ => (D n).limitNorm x^2) atTop (𝓝 v) := by
  apply he.limit hx hz
  refine le_of_tendsto (threeHeights_limit hz) ?_
  filter_upwards [hb,he.eventually_control,eventually_ge_atTop (10^(400:ℕ):ℕ)] with n hn hcell hn'
  have hd : Wide n := Threshold.of_nat hn'
  have hg : Large n := hd.weaken (by decide)
  have hp : Price.total n 0.02 ≤ 0.00155 :=
    (Price.wide hd).trans (hd.radius_bound.trans (by norm_num))
  obtain ⟨_,ha,hb',hf,hs⟩ := Price.nonneg hg (by norm_num : (0:ℝ) ≤ 0.02)
  unfold Price.total at hp
  have ht : Price.phase n ≤ 1/100 := by linarith only [hp,ha]
  have hc : Price.clock n ≤ 1 := by
    have h := hg.positive
    unfold Price.height Price.lengthError at hp
    linarith only [hp,hb',sq_nonneg (Price.first n),mul_nonneg hf hs,
      show 0 ≤ (n:ℝ)^(-(1/54:ℝ)) by positivity]
  have hu : √((D n).limitNorm x^2+Price.clock n) ≤ 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith only [hn,hc]
  have hh := (abs_le.mp (he.transfer hg le_rfl hcell hx (.inr ⟨rfl,hd⟩))).1
  linarith only [hp,hh,hn,hb',mul_le_mul_of_nonneg_left hu hb',pow_le_pow_left₀ hb' ht 2]

end Kpz.Profile.UniformColour.Certificate.Effective
