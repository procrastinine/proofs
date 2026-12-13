module

public import Squeezing.WaveLocalizationDamping

@[expose] public section

/-!
# A spatial tail at all distances
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

open DiffuseSpin (Schur)
variable {ι : Type*} [Fintype ι]
variable {G D H : ℝ → ι → ι → ℝ}
variable {B M K P T t : ℝ}

variable {A : Operator ι} {C d s σ : ℝ}

def absolute (A : Operator ι) (i j : ι) := |entry A i j|

theorem entry_derivative (A : Operator ι) (i j : ι) (u : ℝ) :
    HasDerivAt (fun v => entry (wave A v) i j)
      (conv (entry A) (entry (wave A u)) i j) u := by
  have hh := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt u
    (wave_derivative A (unit j) u)
  change HasDerivAt (fun v => entry (wave A v) i j) (A (wave A u (unit j)) i) u at hh
  rw [apply_eq] at hh
  exact hh

theorem entry_regular (A : Operator ι) : regular (fun u => entry (wave A u)) :=
  fun i j => continuous_iff_continuousAt.mpr (fun u => (entry_derivative A i j u).continuousAt)

theorem absolute_regular (A : Operator ι) : regular (fun u => absolute (wave A u)) :=
  fun i j => (entry_regular A i j).abs

theorem entry_integral (A : Operator ι) (i j : ι) (t : ℝ) :
    entry (wave A t) i j = entry (1 : Operator ι) i j +
      ∫ u in (0:ℝ)..t, conv (entry A) (entry (wave A u)) i j := by
  have hc := continuous_conv (G:=fun _ => entry A) (fun _ _ => continuous_const)
    (entry_regular A) t i j
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u => entry (wave A u) i j) (fun u _ => entry_derivative A i j u)
    (hc.intervalIntegrable _ _),wave_zero]
  ring

theorem entry_bound (A : Operator ι) (i j : ι) (ht : 0 ≤ t) :
    absolute (wave A t) i j ≤ absolute (1 : Operator ι) i j +
      accumulate (fun _ => absolute A) (fun u => absolute (wave A u)) t i j := by
  have hc := continuous_conv (G:=fun _ => entry A) (fun _ _ => continuous_const)
    (entry_regular A) t i j
  have hd := continuous_conv (G:=fun _ => absolute A) (fun _ _ => continuous_const)
    (absolute_regular A) t i j
  rw [absolute,entry_integral]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply intervalIntegral.integral_mono_on ht (hc.abs.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)
  intro u _
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [conv,absolute,abs_mul]
  exact le_rfl

variable [PseudoMetricSpace ι]

theorem identity_bound (s : ℝ) (i j : ι) :
    absolute (1 : Operator ι) i j ≤ kernel s i j := by
  classical
  rw [absolute,entry,one_apply_eq_self]
  by_cases he : i=j
  · subst i
    simp [unit,kernel,radius]
  rw [show unit j i=0 by simp [unit,he],abs_zero]
  exact kernel_nonneg _ _ _

def spatial_rate (C d s K : ℝ) := 1+2*K*convolution C d s

theorem spatial_rate_pos (hc : 0 ≤ C) (hs : d < s) (hk : 0 ≤ K) :
    0 < spatial_rate C d s K :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (by positivity) (convolution_nonneg hc hs))

theorem spatial_wave (g : Growth ι C d) (h : Decay A K d σ) (hk : 0 ≤ K)
    (hs : 0 < σ) (ht : 0 ≤ t) (i j : ι) :
    |entry (wave A t) i j| ≤
      2*Real.exp (spatial_rate C d (d+σ) K*t)*kernel (d+σ) i j := by
  have hb := spatial_rate_pos g.constant (lt_add_of_pos_right d hs) hk
  have hh := g.spatial_response (G:=fun _ => absolute A) (D:=fun u => absolute (wave A u))
    (T:=t) (a:=0) (B:=1) (lt_add_of_pos_right d hs) (fun _ _ => continuous_const)
    (absolute_regular A) (fun _ _ _ _ => abs_nonneg _) hb hk zero_le_one
    (by unfold spatial_rate; linarith) (by
      intro u _ x y
      simp only [absolute,abs_abs,zero_mul,Real.exp_zero,mul_one]
      exact h.entry_le g hk hs _ _) (by
      intro u hu x y
      apply (entry_bound A x y hu.1).trans
      rw [one_mul,one_mul,zero_add]
      apply add_le_add_left
      exact (identity_bound _ x y).trans (le_mul_of_one_le_left (kernel_nonneg _ _ _)
        (Real.one_le_exp_iff.mpr (mul_nonneg hb.le hu.1)))) t ⟨ht,le_rfl⟩ i j
  simpa only [zero_add,mul_one,absolute] using hh

end Squeezing.WaveLocalization
