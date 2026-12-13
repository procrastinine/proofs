import Kpz.Profile.WaveContactWardEnergy
import Kpz.Profile.ScatterInverseMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform counting and inverse moments of the pair spin

For two rows with the same height, each dyadic shell costs at most a
constant times the number of colours divided by the square of the
smaller width. Summing those bounds gives the inverse moment.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


variable [Nonempty ι] [NeZero d] {Y : Tensor ι d} {α δ y s : ℝ}

theorem Pair.shell_uniform (p : Pair Z Y α δ y) (hz : Zᴴ=Z)
    (hα : s^2/2 ≤ α) (hy : |y| ≤ d) (hs : 0 < s) (hj : 1 ≤ J)
    (hv : (flatten Z).IsHermitian) :
    (∑ i, J^2 * (kernel (hv.eigenvalues i) J)^2) ≤
      8 * d * Fintype.card (ι × Fin d) / s^2 := by
  obtain ⟨R,h⟩ := imaginary_exists hz (zero_lt_one.trans_le hj)
  have hu := h.full_bound hz p.linear hj
  rw [← Finset.mul_sum]
  unfold kernel
  rw [← h.product_hn hz hv]
  refine (hu.trans (mul_le_mul_of_nonneg_left (p.partial_hn hz h hα hy hs hj)
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

private lemma indicator_le (x : ℝ) (hj : 1 ≤ J) :
    (if |x|≤J then (1:ℝ) else 0) ≤ 4*J^2*(J^2*(kernel x J)^2) := by
  have hJ := zero_lt_one.trans_le hj
  unfold kernel
  split_ifs with hx
  · have he : x^2 ≤ J^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hg : (x^2 + J^2)^2 ≤ (2*J^2)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [inv_pow,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [hg]
  positivity

theorem Pair.count_uniform (p : Pair Z Y α δ y) (hz : Zᴴ=Z)
    (hα : s^2/2 ≤ α) (hy : |y| ≤ d) (hs : 0 < s) (hj : 1 ≤ J)
    (hv : (flatten Z).IsHermitian) :
    (∑ i, if |hv.eigenvalues i|≤J then (1:ℝ) else 0) ≤
      32*d*J^2 * Fintype.card (ι × Fin d) / s^2 := by
  refine (sum_le_sum fun i _ => indicator_le (hv.eigenvalues i) hj).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (p.shell_uniform hz hα hy hs hj hv)
    (by positivity : 0 ≤ 4*J^2)).trans_eq (by ring)

private lemma log_uniform {n : ℕ} (hn : 1 ≤ n) :
    5 * (1 + 3 * (8*(d:ℝ)) * Nat.clog 2 n) ≤ 200*d * Real.log (2*n) := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 5/8 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hg := (le_div_iff₀ (by linarith only [hh] : 0 < Real.log 2)).mp (clog_upper hn)
  have hi := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 2*n by linarith)
  have hj := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Nat.clog 2 n))).trans hg
  linarith only [hd,mul_le_mul_of_nonneg_left (hh.trans hi) (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) d)]

theorem Pair.inverse_uniform {n : ℕ} (p : Pair Z Y α δ y) (hz : Zᴴ=Z)
    (hα : (n:ℝ)^2/2 ≤ α) (hy : |y| ≤ d) (hn : 1 ≤ n)
    (hv : (flatten Z).IsHermitian) (hu : IsUnit (flatten Z))
    (hg : ∀ i, 1/2 ≤ |hv.eigenvalues i|) :
    normalizedHS (Ring.inverse (flatten Z))^2 ≤ 200*d*Real.log (2*n) / (n:ℝ)^2 := by
  have hs : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN : (n:ℝ) ≤ 2^(Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have he := dyadic hs hN hg (fun _ hj => p.shell_uniform hz hα hy hs hj hv)
  rw [normalizedHS, div_pow, Real.sq_sqrt (by positivity), inverse_square hv hu,
    div_le_iff₀ (by positivity : 0 < (Fintype.card (ι × Fin d):ℝ)), div_mul_eq_mul_div]
  exact he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (log_uniform hn) (Nat.cast_nonneg _)) (sq_nonneg _))

end Kpz.Profile.Scatter.Ward
