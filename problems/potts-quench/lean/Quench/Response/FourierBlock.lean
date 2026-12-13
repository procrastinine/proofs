module

public import Quench.Response.LatticeLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Positive momentum probes built from lattice sites

A sum of plane waves over finitely many sites defines a nonnegative
probe by taking the squared modulus. At small enough momentum separation
all terms have real part at least one half, and the integral of the probe
depends only on correlations at the pairwise differences of those sites.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ComplexConjugate

namespace Quench

def momentumInterval (k M : ℝ) := {p : ℝ | |p-k| ≤ M}

def spatialCoefficient (μ : Measure ℝ) (n : ℝ) (j : ℤ) :=
  ∫ p, wave p ((j:ℝ)/n) ∂μ

def phasedCoefficient (μ : Measure ℝ) (n k : ℝ) (j : ℤ) :=
  (wave (-k) ((j:ℝ)/n) * spatialCoefficient μ n j).re

variable {α : Type*}

def siteSum (n k : ℝ) (S : Finset α) (J : α → ℤ) (p : ℝ) :=
  ∑ i ∈ S, wave (p-k) ((J i:ℝ)/n)

def siteSquare (n k : ℝ) (S : Finset α) (J : α → ℤ) (p : ℝ) :=
  ‖siteSum n k S J p‖^2

theorem momentumInterval_measurable (k M : ℝ) : MeasurableSet (momentumInterval k M) :=
  measurableSet_le (by fun_prop) measurable_const

theorem phasedCoefficient_le (μ : Measure ℝ) (n k : ℝ) (j : ℤ) :
    phasedCoefficient μ n k j ≤ ‖spatialCoefficient μ n j‖ := by
  unfold phasedCoefficient
  exact (le_abs_self _).trans ((abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_wave,one_mul]))

theorem siteSquare_continuous (n k : ℝ) (S : Finset α) (J : α → ℤ) :
    Continuous (siteSquare n k S J) := by
  unfold siteSquare siteSum wave
  fun_prop

theorem siteSquare_upper (n k : ℝ) (S : Finset α) (J : α → ℤ) (p : ℝ) :
    siteSquare n k S J p ≤ (S.card:ℝ)^2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) _
  simp only [norm_wave,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem siteSquare_even (n k : ℝ) (S : Finset α) (J : α → ℤ) (p : ℝ) :
    siteSquare n k S J (-p) = siteSquare n (-k) S J p := by
  have he : siteSum n k S J (-p) = conj (siteSum n (-k) S J p) := by
    simp only [siteSum,map_sum,conj_wave]
    rw [show -p-k = -(p- -k) by ring]
  rw [siteSquare,siteSquare,he,norm_conj]

theorem wave_re_half {p X : ℝ} (h : |p*X| ≤ 1) : (1:ℝ)/2 ≤ (wave p X).re := by
  rw [wave, Complex.exp_ofReal_mul_I_re]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  linarith [Real.one_sub_sq_div_two_le_cos (x := p*X)]

theorem siteSquare_lower {n k M : ℝ} (hn : 0 < n) {S : Finset α} {J : α → ℤ}
    (hJ : ∀ i ∈ S, M * |(J i:ℝ)| ≤ n) {p : ℝ} (hp : p ∈ momentumInterval k M) :
    ((S.card:ℝ)/2)^2 ≤ siteSquare n k S J p := by
  have h (i : α) (hi : i ∈ S) : (1:ℝ)/2 ≤ (wave (p-k) (J i/n)).re := by
    apply wave_re_half
    rw [abs_mul,abs_div,abs_of_pos hn,← mul_div_assoc,div_le_iff₀ hn,one_mul]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (hJ i hi)
  have he : (S.card:ℝ)/2 ≤ (siteSum n k S J p).re := by
    rw [siteSum, Complex.re_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one_div] using Finset.sum_le_sum h
  exact pow_le_pow_left₀ (by positivity) (he.trans (re_le_norm _)) _

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem siteSquare_integrable (n k : ℝ) (S : Finset α) (J : α → ℤ) :
    Integrable (siteSquare n k S J) μ := by
  refine (integrable_const ((S.card:ℝ)^2)).mono'
    (siteSquare_continuous n k S J).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ siteSquare n k S J p from sq_nonneg _)]
  exact siteSquare_upper n k S J p

theorem siteSquare_mass {n k M : ℝ} (hn : 0 < n) {S : Finset α} {J : α → ℤ}
    (hJ : ∀ i ∈ S, M * |(J i:ℝ)| ≤ n) :
    μ.real (momentumInterval k M) * ((S.card:ℝ)/2)^2 ≤ ∫ p, siteSquare n k S J p ∂μ := by
  have hs := momentumInterval_measurable k M
  rw [← smul_eq_mul,← integral_indicator_const _ hs]
  refine integral_mono ((integrable_const _).indicator hs) (siteSquare_integrable _ _ _ _) ?_
  intro p
  by_cases hp : p ∈ momentumInterval k M
  · rw [indicator_of_mem hp]
    exact siteSquare_lower hn hJ hp
  · rw [indicator_of_notMem hp]
    exact sq_nonneg _

theorem siteSquare_expansion (n k : ℝ) (S : Finset α) (J : α → ℤ) (p : ℝ) :
    siteSquare n k S J p =
      ∑ i ∈ S, ∑ j ∈ S, (wave (p-k) (((J i - J j : ℤ):ℝ)/n)).re := by
  rw [siteSquare, ← normSq_eq_norm_sq, ← ofReal_re (normSq _), ← Complex.mul_conj]
  simp only [siteSum,map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_sub,sub_div,sub_eq_add_neg ((J i:ℝ)/n),wave_add,conj_wave]
  simp only [wave,neg_mul,mul_neg]

theorem spatial_wave_integrable (X : ℝ) : Integrable (fun p => wave p X) μ :=
  (integrable_const (1:ℝ)).mono'
    (by unfold wave; fun_prop) (ae_of_all _ fun p => (norm_wave p X).le)

theorem siteSquare_integral (n k : ℝ) (S : Finset α) (J : α → ℤ) :
    (∫ p, siteSquare n k S J p ∂μ) =
      ∑ i ∈ S, ∑ j ∈ S, phasedCoefficient μ n k (J i - J j) := by
  let F := fun j : ℤ => fun p => wave (p-k) ((j:ℝ)/n)
  have h (j : ℤ) : Integrable (F j) μ := by
    simp only [F, wave_sub]
    exact (spatial_wave_integrable _).const_mul _
  have he (j : ℤ) : (∫ p, (F j p).re ∂μ) = phasedCoefficient μ n k j := by
    have he' : (∫ p, (F j p).re ∂μ) = (∫ p, F j p ∂μ).re := integral_re (h j)
    rw [he']
    simp only [F,wave_sub,integral_const_mul,phasedCoefficient,spatialCoefficient]
  simp_rw [siteSquare_expansion]
  change (∫ p, ∑ i ∈ S, ∑ j ∈ S, (F (J i-J j) p).re ∂μ) = _
  have hr (j : ℤ) : Integrable (fun p => (F j p).re) μ := (h j).re
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hr (J i-J j)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum S (fun j _ => hr (J i-J j))]
  exact Finset.sum_congr rfl fun j _ => he _

end Quench
end
