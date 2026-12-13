module

public import Squeezing.Conjecture
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-!
# Finite observation time as a frequency filter

For a system of size N the gap coordinate is the energy step times √N, and
the time variable u is the waiting time divided by √N. The transition
weights are positive and need not sum to one.
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

structure Law where
  Index : Type
  finite : Fintype Index
  weight : Index → ℝ
  positive : ∀ i, 0 ≤ weight i
  charge : Index → ℝ
  gap : Index → ℝ

attribute [instance] Law.finite

namespace Law

variable (s : Law)

def avg (f : s.Index → ℝ) := ∑ i, s.weight i * f i

def total := s.avg fun i => (s.gap i)^2

def band (b : ℝ) := s.avg fun i => if |s.gap i| ≤ b then (s.gap i)^2 else 0

def power (u : ℝ) := s.avg fun i => (s.gap i)^2 * Real.sinc (u * s.gap i / 2)^2

theorem avg_nonneg {f : s.Index → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ s.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (s.positive i) (hf i)

theorem avg_mono {f g : s.Index → ℝ} (h : ∀ i, f i ≤ g i) : s.avg f ≤ s.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (s.positive i)

theorem avg_add (f g : s.Index → ℝ) : s.avg (fun i => f i + g i) = s.avg f + s.avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_mul (c : ℝ) (f : s.Index → ℝ) : s.avg (fun i => c*f i) = c * s.avg f := by
  simp only [avg,Finset.mul_sum,mul_left_comm c]

theorem total_nonneg : 0 ≤ s.total := s.avg_nonneg (fun _ => sq_nonneg _)

theorem band_mono : Monotone s.band := by
  intro a b hab
  apply s.avg_mono
  intro i
  split_ifs with hi hj
  · exact le_rfl
  · exact (hj (hi.trans hab)).elim
  · exact sq_nonneg _
  · exact le_rfl

theorem power_nonneg (u : ℝ) : 0 ≤ s.power u :=
  s.avg_nonneg fun _ => by positivity

theorem sinc_floor (x : ℝ) : 1 ≤ Real.sinc x^2 + x^2 := by
  by_cases h : |x| < 1
  · have hx : |x| < Real.pi/2 := by linarith [Real.two_le_pi]
    have hm := Real.cos_le_sinc hx
    have hp := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)
    have hs := Real.abs_sin_le_abs (x:=x)
    have hk := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs,sq_abs] at hk
    linarith only [pow_le_pow_left₀ hp.le hm 2,hk, Real.sin_sq_add_cos_sq x]
  · have hu := pow_le_pow_left₀ zero_le_one (not_lt.mp h) 2
    rw [sq_abs,one_pow] at hu
    exact hu.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem sinc_cap (x : ℝ) : Real.sinc x ^ 2 ≤ 1 :=
  (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _)
    (Real.abs_sinc_le_one x) 2).trans (by simp))

/-- The lost power in a central frequency band is at most quadratic in its width
times the scaled time. -/
theorem band_power {u : ℝ} (hu : 0 ≤ u) (b : ℝ) :
    s.band b ≤ s.power u + (u*b/2)^2 * s.total := by
  unfold power total
  rw [← avg_mul,← avg_add]
  apply s.avg_mono
  intro i
  split
  next hi =>
    have h : |u * s.gap i / 2| ≤ u*b/2 := by
      rw [abs_div,abs_mul,abs_of_nonneg hu,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    have hl := sinc_floor (u * s.gap i / 2)
    linear_combination (s.gap i)^2*hl + (s.gap i)^2*hh
  next => positivity

theorem sinc_tail {x a : ℝ} (ha : 0 < a) (hx : a ≤ |x|) :
    Real.sinc x^2 ≤ (1/a)^2 := by
  have h := ha.trans_le hx
  rw [←sq_abs,Real.sinc_of_ne_zero (abs_pos.mp h),abs_div]
  gcongr
  exact Real.abs_sin_le_one x

/-- Contributions outside a band can be discarded once the waiting time
resolves its width. -/
theorem power_band {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    s.power u ≤ s.band b + (2/(u*b))^2 * s.total := by
  unfold band total
  rw [← avg_mul,← avg_add]
  apply s.avg_mono
  intro i
  split
  next =>
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_of_le_one_right (sq_nonneg _) (sinc_cap _)
  next hi =>
    have h : u*b/2 ≤ |u * s.gap i / 2| := by
      rw [abs_div,abs_mul,abs_of_nonneg hu.le,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
      exact (lt_of_not_ge hi).le
    rw [zero_add,mul_comm _ ((s.gap i)^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show 2/(u*b) = 1/(u*b/2) by ring]
    exact sinc_tail (by positivity) h

end Law

end Squeezing.RotationSpectrum
