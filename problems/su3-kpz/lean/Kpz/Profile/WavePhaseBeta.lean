module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Complementary moments and the small-overlap probability

A line in complex dimension `m+2` has overlap moments given by
reciprocals of binomial coefficients. Taking finite differences gives
the complementary moments. A single power of the complement controls
the mass of every interval next to zero, including the endpoint.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Kpz.Profile.PhaseWord

private def betaWeight (m n j : ℕ) : ℝ :=
  ((m : ℝ)+1) * j.factorial * (m+n).factorial / (m+n+1+j).factorial

private lemma betaWeight_start (m j : ℕ) :
    betaWeight m 0 j = ((Nat.choose (j + (m+1)) (m+1) : ℕ) : ℝ)⁻¹ := by
  have h : ((j+(m+1)).choose (m+1) : ℝ) * j.factorial * ((m+1).factorial : ℝ) =
      ((j+(m+1)).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j (m+1)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [betaWeight,Nat.add_zero,Nat.add_comm (m+1) j,← h]
  have hc : 0 < ((j+(m+1)).choose (m+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (m+1) j)
  have hj := Nat.factorial_pos j
  have hm := Nat.factorial_pos m
  field_simp

private lemma betaWeight_step (m n j : ℕ) :
    betaWeight m n j - betaWeight m n (j+1) = betaWeight m (n+1) j := by
  unfold betaWeight
  rw [show m+n+1+(j+1) = m+n+1+j+1 by omega,show m+(n+1)+1+j = m+n+1+j+1 by omega,
    show m+(n+1) = m+n+1 by omega,Nat.factorial_succ j,Nat.factorial_succ (m+n),
    Nat.factorial_succ (m+n+1+j)]
  push_cast
  have h := Nat.factorial_pos (m+n+1+j)
  field_simp
  ring

private lemma betaWeight_zero (m n : ℕ) :
    betaWeight m n 0 = ((m:ℝ)+1) / (m+n+1:ℝ) := by
  rw [betaWeight,Nat.add_zero,Nat.factorial_zero,Nat.factorial_succ]
  push_cast
  have h := Nat.factorial_pos (m+n)
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : Ω → ℝ} {m : ℕ}

private lemma integrable_mixed (hf : Measurable f) (hs : ∀ᵐ ω ∂μ, f ω ∈ Icc (0:ℝ) 1)
    (n j : ℕ) : Integrable (fun ω => f ω ^ j * (1 - f ω) ^ n) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hs] with ω hω
  have h₁ := pow_le_one₀ hω.1 hω.2 (n := j)
  have h₂ := pow_le_one₀ (sub_nonneg.mpr hω.2) (sub_le_self 1 hω.1) (n := n)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hω.1 _) (pow_nonneg (sub_nonneg.mpr hω.2) _))]
  exact (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hω.2) _) h₁).trans h₂

theorem complementary_moments (hf : Measurable f) (hs : ∀ᵐ ω ∂μ, f ω ∈ Icc (0:ℝ) 1)
    (h : ∀ j : ℕ, (∫ ω, f ω ^ j ∂μ) = ((Nat.choose (j + (m+1)) (m+1) : ℕ) : ℝ)⁻¹)
    (n : ℕ) :
    (∫ ω, (1 - f ω)^n ∂μ) = ((m:ℝ)+1) / (m+n+1:ℝ) := by
  have he : ∀ n j : ℕ, (∫ ω, f ω ^ j * (1 - f ω)^n ∂μ) = betaWeight m n j := by
    intro k
    induction k with
    | zero => intro j; simp [betaWeight_start,h]
    | succ k ih =>
      intro j
      rw [← betaWeight_step,← ih,← ih,← integral_sub
        (integrable_mixed hf hs _ _) (integrable_mixed hf hs _ _)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [pow_succ]
      ring
  simpa only [pow_zero,one_mul,betaWeight_zero] using he n 0

variable (hf : Measurable f) (hs : ∀ᵐ ω ∂μ, f ω ∈ Icc (0:ℝ) 1)
  (h : ∀ n : ℕ, (∫ ω, (1 - f ω)^n ∂μ) = ((m:ℝ)+1) / (m+n+1:ℝ))

include hf hs h

theorem overlap_small_ball {r : ℝ} (hr : 0 < r) :
    μ.real {ω | f ω ≤ r} ≤ 4 * ((m:ℝ)+1) * r := by
  let n := ⌊1 / (2 * r)⌋₊
  have h1 : (n:ℝ) * (2*r) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2*r)).mp (Nat.floor_le (by positivity))
  have h2 : 1 < ((n:ℝ)+1) * (2*r) :=
    (div_lt_iff₀ (by positivity : 0 < 2*r)).mp (Nat.lt_floor_add_one _)
  have hi : Integrable (fun ω => (1-f ω)^n) μ := by
    simpa using integrable_mixed hf hs n 0
  have hb : (∫ _ in {ω | f ω ≤ r}, (1:ℝ)/2 ∂μ) ≤ ∫ ω, (1-f ω)^n ∂μ := by
    refine (integral_mono_ae (integrable_const _) hi.integrableOn ?_).trans
      (setIntegral_le_integral hi ?_)
    · filter_upwards [ae_restrict_of_ae hs,
        ae_restrict_mem (measurableSet_le hf (measurable_const (a := r)))] with ω hω hw
      have hw' : f ω ≤ r := hw
      have hh := one_add_mul_le_pow (a := -f ω) (by linarith only [hω.2]) n
      rw [← sub_eq_add_neg] at hh
      linarith only [hh,h1,mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) n)]
    · filter_upwards [hs] with ω hω
      exact pow_nonneg (sub_nonneg.mpr hω.2) n
  rw [setIntegral_const,smul_eq_mul,h] at hb
  have h3 : 1 ≤ ((m:ℝ)+n+1) * (2*r) := by
    linarith only [h2,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hr.le]
  have h4 : ((m:ℝ)+1) / (m+n+1:ℝ) ≤ ((m:ℝ)+1) * (2*r) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (m:ℝ)+1)]
  linarith only [hb,h4]

theorem overlap_ae_positive : ∀ᵐ ω ∂μ, 0 < f ω := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  simp only [not_lt]
  apply le_antisymm _ measureReal_nonneg
  by_contra! hp
  let r := μ.real {ω | f ω ≤ 0} / (8 * ((m:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hh := (measureReal_mono (μ := μ) (s₁ := {ω | f ω ≤ 0})
    (s₂ := {ω | f ω ≤ r}) (fun _ hω => (show f _ ≤ 0 from hω).trans hr.le)).trans
    (overlap_small_ball hf hs h hr)
  rw [show 4 * ((m:ℝ)+1) * r = μ.real {ω | f ω ≤ 0} / 2 by unfold r; field_simp; ring] at hh
  linarith only [hh,hp]

/-- The complement moments are harmonic in their order. Thus dividing
by the overlap itself would already lose integrability at one point. -/
theorem overlap_inverse_diverges : ¬ Integrable (fun ω => (f ω)⁻¹) μ := by
  intro hi
  have hsumm : Summable (fun n : ℕ => ∫ ω, (1-f ω)^n ∂μ) := by
    refine summable_of_sum_range_le ?_ (c := ∫ ω, (f ω)⁻¹ ∂μ) ?_
    · intro n
      rw [h]
      positivity
    intro n
    have hi' : ∀ i ∈ Finset.range n, Integrable (fun ω => (1-f ω)^i) μ :=
      fun i _ => by simpa using integrable_mixed hf hs i 0
    rw [← integral_finsetSum (Finset.range n) hi']
    refine integral_mono_ae (integrable_finsetSum _ hi') hi ?_
    filter_upwards [hs,overlap_ae_positive hf hs h] with ω hω hp
    change (∑ i ∈ Finset.range n, (1-f ω)^i) ≤ (f ω)⁻¹
    rw [← one_div,le_div_iff₀ hp]
    have he := geom_sum_mul_neg (1-f ω) n
    rw [sub_sub_cancel] at he
    exact he.trans_le (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hω.2) _))
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (m+1)).mp
  refine (hsumm.mul_left ((m:ℝ)+1)⁻¹).congr ?_
  intro n
  rw [h]
  push_cast
  field_simp
  ring

end Kpz.Profile.PhaseWord
