import Kpz.Headline.TraceBudget
import Kpz.Headline.TraceRational
import Kpz.Profile.ScatterMarkBounds

/-!
# A common comparison scale for four windows

The same lattice may be used for up to four rapidity windows with
different widths and signs. The smallest permitted width also fixes
the maximal spatial displacement in a measurement.
-/

noncomputable section

open Real

namespace Kpz.Headline.Static.Comparison

open Kpz.Profile.Scatter.Cell

variable {e N : ℝ} {d : ℕ} {C : Cutoff}

structure Slice (e : ℝ) where
  ε : ℝ
  x : ℝ
  t : ℝ
  b : ℝ
  positive : 0 < ε
  lower : e ≤ ε
  upper : ε < 1/4
  spatial : |x| ≤ 2/e
  temporal : |t| ≤ 1
  shift : |b| ≤ 1

namespace Slice

variable (s : Slice e)

def size (d : ℕ) :=
  2*(16*d*(d:ℝ)^14*((1+|s.x|+|s.t|)/s.ε)^6)

lemma lower_size (hd : 10^250 ≤ d) : 1 ≤ s.size d := by
  have hs : 1 ≤ (1+|s.x|+|s.t|)/s.ε := by
    rw [le_div_iff₀ s.positive]
    linarith [s.upper,abs_nonneg s.x,abs_nonneg s.t]
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one hd)) (one_le_pow₀ (one hd)))
      (one_le_pow₀ hs))

lemma upper_size (hd : 10^250 ≤ d) (he : 0 < e) :
    s.size d ≤ ((d:ℝ)^16/e^12)/4 := by
  have he' : e ≤ 1 := by linarith [s.lower,s.upper]
  have hs : (1+|s.x|+|s.t|)/s.ε ≤ 4/e^2 := by
    calc
      _ ≤ (1+2/e+1)/e := by gcongr <;> first | exact s.lower | exact s.spatial | exact s.temporal
      _ ≤ _ := by field_simp; linarith
  have h : (2*16*4^6*4:ℝ) ≤ d := le_trans (by norm_num) (large hd)
  calc
    _ ≤ 2*(16*d*(d:ℝ)^14*(4/e^2)^6) := by
      unfold size
      have := s.positive
      gcongr
    _ = ((2*16*4^6*4:ℝ)*d^15/e^12)/4 := by ring
    _ ≤ ((d:ℝ)*d^15/e^12)/4 := by gcongr
    _ = _ := by ring

lemma separated (hd : 10^250 ≤ d) (he : 0 < e) (hn : (2*d/e)^80000 ≤ N) :
    4/s.ε ≤ N^(1/96:ℝ) := by
  have he' : e ≤ 1 := by linarith [s.lower,s.upper]
  calc
    _ ≤ 2*d/e := by
      gcongr
      · linarith [large hd]
      · exact s.lower
    _ ≤ (2*d/e)^416 := le_self_pow₀ (base hd he he') (by decide)
    _ ≤ N^((1/96:ℝ)/2) := gain hd he he' hn
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (scale hd he he' hn) (by norm_num)

lemma window (hd : 10^250 ≤ d) (he : 0 < e) (hn : (2*d/e)^80000 ≤ N)
    (hc : Regular C d) : Window C d ((d:ℝ)^14) s.ε N := by
  have he' : e ≤ 1 := by linarith [s.lower,s.upper]
  have hN := scale hd he he' hn
  refine ⟨uniform_bound (large hd) hc,le_trans (by decide) hd,s.positive,s.upper,
    zero_lt_one.trans_le hN,?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ s.positive).mp ((s.separated hd he hn).trans (test_scale hN).upper)

end Slice

end Kpz.Headline.Static.Comparison
