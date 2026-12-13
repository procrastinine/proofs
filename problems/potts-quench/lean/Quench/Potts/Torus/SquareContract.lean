module

public import Quench.Potts.Torus.SquareField
public import Quench.Matrices.SquareInterpolation

/-!
# Fluctuation normalization under shortening

If square means have second moments A with A(j)/A(n) bounded
by a power of n/j strictly below four, the standard deviation
of the sum on a sufficiently smaller square falls by half.
No power law for A is required.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.SpinTorus

open Heat Real
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {l : ℝ} {P : Bulk l}
    {n j K : ℕ} {A : ℕ → ℝ} {B γ : ℝ}

def volumeSD (A : ℕ → ℝ) (n : ℕ) := √(A n) * (n:ℝ)^2

theorem volumeSD_pos (hA : ∀ n, 0 < n → 0 < A n) (hn : 0 < n) :
    0 < volumeSD A n := by
  have := hA n hn
  unfold volumeSD
  positivity

theorem volumeSD_small (hA : ∀ n, 0 < n → 0 < A n)
    (hB : ∀ j n : ℕ, 0 < j → j ≤ n → A j ≤ B * ((n:ℝ)/j)^γ * A n)
    (hK : 4*B ≤ (K:ℝ)^(4-γ)) (hg : γ < 4)
    (hj : 0 < j) (hn : j ≤ n) (hk : K * j ≤ n) :
    volumeSD A j ≤ volumeSD A n / 2 := by
  have hn' := hj.trans_le hn
  have ha := hA j hj
  have hb := hA n hn'
  have hr : 0 < (n:ℝ)/j := by positivity
  have hk' : (K:ℝ) ≤ (n:ℝ)/j := (le_div_iff₀ (by positivity)).2 (by exact_mod_cast hk)
  have hh := hK.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hk' (sub_nonneg.mpr hg.le))
  rw [Real.rpow_sub hr, le_div_iff₀ (Real.rpow_pos_of_pos hr γ),
    show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num, Real.rpow_natCast, Nat.cast_ofNat] at hh
  have hc := hB j n hj hn
  have hs : 4*A j ≤ ((n:ℝ)/j)^4 * A n := by
    have he := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 4 by norm_num)
    refine he.trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh hb.le
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hs
  have hnn : 0 ≤ volumeSD A n / 2 := div_nonneg (volumeSD_pos hA hn').le (by positivity)
  rw [← sq_le_sq₀ (volumeSD_pos hA hj).le hnn]
  simp only [volumeSD, div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  linarith

theorem contraction (hA : ∀ n, 0 < n → 0 < A n)
    (hB : ∀ j n : ℕ, 0 < j → j ≤ n → A j ≤ B * ((n:ℝ)/j)^γ * A n)
    (hg : γ < 4) :
    ∃ K : ℕ, 1 < K ∧ ∀ n : ℕ, K ≤ n →
      ∃ j : ℕ, 0 < j ∧ j < n ∧ n ≤ 2*K*j ∧ volumeSD A j ≤ volumeSD A n / 2 := by
  have he := (tendsto_rpow_atTop (sub_pos.mpr hg)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK,h⟩ := ((eventually_gt_atTop (1:ℕ)).and (he.eventually (eventually_ge_atTop (4*B)))).exists
  refine ⟨K,hK,fun n hn => ?_⟩
  have hk : 0 < K := by omega
  have hj := Nat.div_pos hn hk
  have ht := Nat.div_lt_self (hk.trans_le hn) hK
  refine ⟨n/K,hj,ht,?_,volumeSD_small hA hB h hg hj ht.le (Nat.mul_div_le n K)⟩
  rw [mul_comm 2, mul_assoc]
  exact (Nat.lt_mul_div_succ n hk).le.trans (Nat.mul_le_mul_left K (by omega))

end Quench.Potts.SpinTorus
end
