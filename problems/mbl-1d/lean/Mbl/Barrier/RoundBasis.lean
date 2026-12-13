module

public import Mbl.Barrier.RoundVector

/-!
# One sign for each cluster of nearby energies

When an eigenvector has been assigned a sign using the measured
expectation, the assignment stays the same on all levels at distance
at most w. We also estimate the cost of this rounding in operator norm.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Probability Mbl.Probability.Packet Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

lemma expectation_of_round (hx : size x = 1)
    (hc : ‖Q-T‖ ≤ 1/4) {s : ℝ} (hs : size (Q *ᵥ x - (s:ℂ) • x) ≤ 1/4) :
    |(elem x T x).re - s| ≤ 1/2 := by
  have ht := elem_bound (T-Q) x x
  rw [norm_sub_rev T Q, hx, mul_one, mul_one] at ht
  have hq := dot_bound x (Q *ᵥ x - (s:ℂ) • x)
  rw [hx, one_mul, dotProduct_sub, dotProduct_smul, dot_self, hx, Complex.ofReal_one,
    one_pow, smul_eq_mul, mul_one] at hq
  have he : elem x T x - s = elem x (T-Q) x + (star x ⬝ᵥ Q *ᵥ x - s) := by
    rw [elem, elem, sub_mulVec, dotProduct_sub]
    abel
  rw [← Complex.ofReal_re s, ← Complex.sub_re, he]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add (ht.trans hc) (hq.trans hs)).trans (by norm_num)))

lemma equal_if_close {u v : ℝ} (hu : |u - nearestSign u| ≤ 1/2)
    (hv : |v - nearestSign v| ≤ 1/2) (h : |v-u| < 1/4) :
    nearestSign u = nearestSign v := by
  unfold nearestSign at *
  split_ifs at * <;> try rfl
  all_goals linarith [abs_le.mp hu |>.1, abs_le.mp hu |>.2,
    abs_le.mp hv |>.1, abs_le.mp hv |>.2, abs_lt.mp h |>.1, abs_lt.mp h |>.2]

def mark (U T : Matrix ι ι ℂ) (i : ι) : ℝ := nearestSign (elem (U.col i) T (U.col i)).re

theorem separated (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hw : 0 < w) (hv : ¬ QuasiVisible H T w (1/4)) (hq : Q * Q = 1) (hc : ‖Q-T‖ ≤ 1/4)
    (hs : ‖H * Q - Q * H‖ / w ≤ 1/4) {i j : ι} (hd : |E i - E j| ≤ w) :
    mark U T i = mark U T j := by
  have h (l : ι) := expectation_of_round (size_unit (col_unit hU l)) hc
    ((eigenvector_round hw hv hq hc (size_unit (col_unit hU l)) (col_eigen hU hE l)).trans hs)
  apply equal_if_close (h i) (h j)
  have hj := size_unit (col_unit hU j)
  have hj' : U.col j ≠ 0 := by
    intro hc'
    rw [hc', size_zero] at hj
    norm_num at hj
  have he : size (H *ᵥ U.col j - (E i:ℂ) • U.col j) ≤ w * size (U.col j) := by
    rw [col_eigen hU hE, ← sub_smul, size_smul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hd (size_nonneg _)
  have h' := quasi_ratio hv (E i) _ _ (size_unit (col_unit hU i)) hj'
    (by rw [col_eigen hU hE, sub_self, size_zero]; exact hw.le) he
  rwa [hj, one_pow, div_one] at h'

theorem basis_distance (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hw : 0 < w) (hv : ¬ QuasiVisible H T w (1/4)) (hQ : Q.IsHermitian)
    (hq : Q * Q = 1) (hc : ‖Q-T‖ ≤ 1/4) :
    ‖Q - dressed U (mark U T)‖ ≤ Fintype.card ι * (‖H*Q-Q*H‖ / w) := by
  let A := Q - dressed U (mark U T)
  have hA : A.IsHermitian := hQ.sub (dressed_hermitian _ _)
  change ‖A‖ ≤ _
  rw [← coords_norm hU A]
  refine Rows.opNorm ?_ (by positivity) (coords_hermitian U hA)
  intro i
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  have h := eigenvector_round hw hv hq hc (size_unit (col_unit hU j)) (col_eigen hU hE j)
  have hD := col_eigen hU (coords_dressed hU (mark U T)) j
  rw [← col_elem, elem]
  unfold A
  rw [sub_mulVec, hD]
  exact (dot_bound _ _).trans (by rw [size_unit (col_unit hU i), one_mul]; exact h)

end Mbl.Barrier
