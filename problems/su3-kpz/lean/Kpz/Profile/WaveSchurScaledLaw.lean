module

public import Kpz.Profile.WaveSchurEdge
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The distribution on the rescaled grid

The integer weights define a probability measure supported on the
turning-point grid. Reflection in the tilt interchanges the two
coordinates and leaves this distribution unchanged.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)

lemma reflected (n : ℕ) (t : ℝ) :
    A.X n (-t) = A.Y n t ∧ A.Y n (-t) = A.X n t := by
  induction n with
  | zero =>
    have he := initial_Y (coeff A.L) A.L (scale coeff A.L)
    simp only [X,Y,he,initial_X,exp_neg,inv_inv]
    rw [add_comm]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := A.transfers n (-t)
    obtain ⟨g₁,g₂⟩ := A.transfers n t
    simp only [exp_neg,inv_inv,ih.1,ih.2] at h₁ h₂
    constructor
    · apply mul_left_cancel₀ (A.r_pos n).ne'
      rw [h₁,g₂,add_comm]
    · apply mul_left_cancel₀ (A.r_pos n).ne'
      rw [h₂,g₁,add_comm]

lemma cdf_abs (t : ℝ) (n : ℕ) : A.cdf |t| n = A.cdf t n := by
  rcases abs_choice t with h|h
  · rw [h]
  rw [h,cdf_eq,cdf_eq,(A.reflected n t).1,(A.reflected n t).2,mul_comm]

def scaledLaw (t : ℝ) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal (law A.L t n) • Measure.dirac (A.s n)

instance scaledLaw_probability (t : ℝ) : IsProbabilityMeasure (A.scaledLaw t) := by
  obtain ⟨hn,hs,_⟩ := probability A.length_pos.le t
  refine ⟨?_⟩
  simp only [scaledLaw,Measure.sum_apply _ MeasurableSet.univ,smul_apply,
    smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable,hs.tsum_eq,ENNReal.ofReal_one]

lemma hasSum_scaledLaw (t : ℝ) {f : ℝ → ℝ} (hi : Integrable f (A.scaledLaw t)) :
    HasSum (fun n => f (A.s n)*law A.L t n) (∫ z, f z ∂A.scaledLaw t) := by
  unfold scaledLaw at *
  have he := hasSum_integral_measure hi
  convert he using 1
  funext n
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal
    ((probability A.length_pos.le t).1 n),smul_eq_mul,mul_comm]

lemma scaled_sum (t : ℝ) (x : ℝ) :
    HasSum (fun n => (Iic x).indicator 1 (A.s n)*law A.L t n)
      (ProbabilityTheory.cdf (A.scaledLaw t) x) := by
  rw [cdf_eq_real]
  have h := A.hasSum_scaledLaw t (f:=(Iic x).indicator 1)
    ((integrable_const (1:ℝ)).indicator measurableSet_Iic)
  simpa only [integral_indicator measurableSet_Iic,Pi.one_def,setIntegral_const,
    smul_eq_mul,mul_one] using h

lemma below (t : ℝ) {x : ℝ} (hx : x < A.s 0) :
    ProbabilityTheory.cdf (A.scaledLaw t) x = 0 := by
  rw [← (A.scaled_sum t x).tsum_eq]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℝ)) ?_).trans tsum_zero
  intro i
  ·
    rw [indicator_of_notMem (show A.s i ∉ Iic x from not_le.mpr (hx.trans_le
      (A.increases.monotone (Nat.zero_le _)))),zero_mul]

lemma within (t : ℝ) {x : ℝ} {n : ℕ} (h₁ : A.s n ≤ x) (h₂ : x < A.s (n+1)) :
    ProbabilityTheory.cdf (A.scaledLaw t) x = A.cdf t n := by
  rw [← (A.scaled_sum t x).tsum_eq,tsum_eq_sum (s:=Finset.range (n+1))]
  · refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
      (cumulative Picard.flow A.length_pos.le _ _ n)
    have hv : A.s i ∈ Iic x := (A.increases.monotone
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans h₁
    rw [indicator_of_mem hv,Pi.one_apply,one_mul]
    rfl
  intro i hi
  have hv : A.s i ∉ Iic x := not_le.mpr (h₂.trans_le (A.increases.monotone
    (not_lt.mp (mt Finset.mem_range.mpr hi))))
  rw [indicator_of_notMem hv,zero_mul]

def site (x : ℝ) := ⌊2*A.L+x/A.h⌋₊

lemma brackets {x : ℝ} (hx : A.s 0 ≤ x) :
    A.s (A.site x) ≤ x ∧ x < A.s (A.site x + 1) := by
  have hh := A.pos
  have he : A.h*(2*A.L+x/A.h) = x-A.s 0 := by
    rw [mul_add,mul_div_cancel₀ _ hh.ne',s,Nat.cast_zero]; ring
  have hp : 0 ≤ 2*A.L+x/A.h :=
    nonneg_of_mul_nonneg_right (he.symm ▸ sub_nonneg.mpr hx) hh
  have hl := mul_le_mul_of_nonneg_left (Nat.floor_le hp) hh.le
  have hu := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (2*A.L+x/A.h)) hh
  rw [step,s,site]
  constructor
  · linarith only [hl,show A.h*(x/A.h)=x from mul_div_cancel₀ _ hh.ne']
  · linarith only [hu,show A.h*(x/A.h)=x from mul_div_cancel₀ _ hh.ne']

end Mesh

end Kpz.Profile.Schur
