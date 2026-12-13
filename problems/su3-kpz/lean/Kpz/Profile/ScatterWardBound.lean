import Kpz.Profile.ScatterWardSpectrum
import Kpz.Profile.ScatterWardPositive
import Kpz.Profile.ScatterWardDyadic

/-!
# A logarithmic inverse moment from the trace identity

The spectral gap controls the region below the first dyadic scale.
The trace identity bounds all the remaining scales, uniformly in
the size of the auxiliary registers.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {Z Y R : Tensor ι d} {α δ y J s : ℝ}

lemma Pair.partial_hn (p : Pair Z Y α δ y) (hZ : Zᴴ = Z) (h : Resolvent Z R (imag J))
    (hα : s^2/2 ≤ α) (hy : |y| ≤ d) (hs : 0 < s) (hj : 1 ≤ J) :
    hn (trace R)^2 ≤ 4 * (d:ℝ)^2 * Fintype.card ι / s^2 := by
  have he := p.imaginary_identity h hZ
  have hh : 1 ≤ J^2 := one_le_pow₀ hj
  have hb : J^2*(s^2/2) ≤ J^2*(J^2+α)+δ^2 :=
    (mul_le_mul_of_nonneg_left (hα.trans (le_add_of_nonneg_left (sq_nonneg _)))
      (sq_nonneg J)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hy' : y^2 ≤ J^2 * (d:ℝ)^2 := by
    rw [← sq_abs y]
    exact (pow_le_pow_left₀ (abs_nonneg y) hy 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hh)
  have ht := (mul_le_mul_of_nonneg_right hb (sq_nonneg (hn (trace R)))).trans he.le
  have hu := ht.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left hy' (J^2 * (d:ℝ)^2)) (Nat.cast_nonneg _))
  apply (mul_le_mul_iff_right₀ (show 0 < J^2 by linarith)).mp
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < s^2)]
  linarith only [hu]

lemma Pair.shell_bound (p : Pair Z Y α δ y) (hZ : Zᴴ = Z)
    (hα : s^2/2 ≤ α) (hy : |y| ≤ d) (hs : 0 < s) (hj : 1 ≤ J)
    (hv : (flatten Z).IsHermitian) :
    (∑ i, J^2 * (kernel (hv.eigenvalues i) J)^2) ≤
      4 * (d:ℝ)^2 * Fintype.card (ι × Fin d) / s^2 := by
  obtain ⟨R,h⟩ := imaginary_exists hZ (zero_lt_one.trans_le hj)
  have he := (h.partial_bound hZ).trans (p.partial_hn hZ h hα hy hs hj)
  rw [← Finset.mul_sum]
  unfold kernel
  rw [← h.product_hn hZ hv]
  refine (mul_le_mul_of_nonneg_left (positive_partial R) (sq_nonneg J)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact le_of_eq (by ring)

def bound (d : ℕ) : ℝ := 5 * (1+12*(d:ℝ)^2) / Real.log 2

lemma bound_pos (d : ℕ) : 0 < bound d := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold bound
  positivity

lemma log_cost {n : ℕ} (hn : 1 ≤ n) :
    5 * (1 + 3 * (4*(d:ℝ)^2) * Nat.clog 2 n) ≤ bound d * Real.log (2*n) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 1 ≤ Real.log (2*n) / Real.log 2 := by
    rw [le_div_iff₀ hh, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have he := mul_le_mul_of_nonneg_left (clog_upper hn) (sq_nonneg (d:ℝ))
  unfold bound
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [hm, he]

theorem Pair.inverse_bound {n : ℕ} (p : Pair Z Y α δ y) (hZ : Zᴴ = Z)
    (hα : (n:ℝ)^2/2 ≤ α) (hy : |y| ≤ d) (hn : 1 ≤ n)
    (hv : (flatten Z).IsHermitian) (hu : IsUnit (flatten Z))
    (hg : ∀ i, 1/2 ≤ |hv.eigenvalues i|) :
    normalizedHS (Ring.inverse (flatten Z))^2 ≤ bound d * Real.log (2*n) / (n:ℝ)^2 := by
  have hs : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN : (n:ℝ) ≤ 2^(Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have he := dyadic hs hN hg (fun _ hj => p.shell_bound hZ hα hy hs hj hv)
  rw [normalizedHS, div_pow, Real.sq_sqrt (by positivity), inverse_square hv hu,
    div_le_iff₀ (by positivity : 0 < (Fintype.card (ι × Fin d):ℝ)), div_mul_eq_mul_div]
  exact he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (log_cost hn) (Nat.cast_nonneg _)) (sq_nonneg _))

end Kpz.Profile.Scatter.Ward
