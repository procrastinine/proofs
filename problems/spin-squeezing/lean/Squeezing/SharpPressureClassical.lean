module

public import Squeezing.SharpPressureRecursion

@[expose] public section

/-!
# Exponential control with a small operator norm

The Frobenius norm may grow with the number of sites. After the first
conditioning step the diagonal sum is exactly eight times the original
sum of squared matrix entries. Subsequent terms decrease geometrically.
-/

noncomputable section
namespace Squeezing.SharpPressure

open GraphEnergy GraphEnergy.MeanField Exchange ProductEnergy
open Finset hiding diag
open Filter
open scoped Topology

variable {N : ℕ} {p : Fin N → ℝ} {x : Fin N → Bool → ℝ} {T : Mat N}
variable {U : unitary (Mat N)} {d : Fin N → ℝ} {B : ℝ}

theorem spectral_smul (U : unitary (Mat N)) (a : ℝ) (d : Fin N → ℝ) :
    a • spectral U d = spectral U (a • d) := by
  rw [spectral,spectral,Matrix.diagonal_smul,map_smul]

theorem spectral_top (U : unitary (Mat N)) (d : Fin N → ℝ) (B : ℝ) :
    (B • (1:Mat N) - spectral U d).PosSemidef ↔ ∀ i, d i ≤ B := by
  rw [←spectral_one U,spectral_smul,spectral_sub,spectral_psd]
  simp only [Pi.smul_apply,smul_eq_mul,mul_one,sub_nonneg]

theorem spectral_lower (U : unitary (Mat N)) (d : Fin N → ℝ) (B : ℝ) :
    (B • (1:Mat N) + spectral U d).PosSemidef ↔ ∀ i, -B ≤ d i := by
  have he : spectral U (-d) = -spectral U d := by
    simpa only [neg_one_smul] using (spectral_smul U (-1) d).symm
  rw [←sub_neg_eq_add,←he,spectral_top]
  exact forall_congr' fun i => by change -d i ≤ B ↔ -B ≤ d i; constructor <;> intro h <;> linarith

theorem spectral_trace (U : unitary (Mat N)) (d : Fin N → ℝ) :
    (spectral U d).trace = ∑ i, d i := by
  rw [spectral,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    (Unitary.mem_iff.mp U.property).1,one_mul,Matrix.trace_diagonal]

theorem spectral_frob (U : unitary (Mat N)) (d : Fin N → ℝ) :
    frob (spectral U d) = ∑ i, (d i)^2 := by
  rw [←trace_square (spectral_symm U d),spectral_square,spectral_trace]

theorem contraction (U : unitary (Mat N)) (hd : ∀ i, |d i| ≤ B) (hB : B ≤ 1/16) :
    diag ((8:ℝ) • (spectral U d)^2) + 16*frob ((8:ℝ) • (spectral U d)^2) ≤
      16*frob (spectral U d) := by
  have hp : (spectral U ((8:ℝ) • (fun i => d i^2))).PosSemidef :=
    (spectral_psd _ _).mpr (fun i => mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) (sq_nonneg _))
  rw [spectral_square,spectral_smul,diag_psd hp,spectral_trace,
    spectral_frob,spectral_frob,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  have hu := pow_le_pow_left₀ (abs_nonneg _) ((hd i).trans hB) 2
  rw [sq_abs] at hu
  nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (d i)),sq_nonneg (d i)]

theorem iterate (k : ℕ) (U : unitary (Mat N)) (h : Coin p x)
    (hb : 0 ≤ B) (hB : B ≤ 1/16) (hd : ∀ i, |d i| ≤ B) :
    mgf p x (spectral U d) ≤
      Real.exp (diag (spectral U d) + 16*frob (spectral U d) + N*B*(1/2)^k) := by
  induction k generalizing x B d with
  | zero =>
    apply (h.crude (top_of_psd ((spectral_top _ _ _).mpr fun i =>
      (le_abs_self _).trans (hd i))) hb).trans
    rw [Real.exp_le_exp,pow_zero,mul_one]
    exact le_add_of_nonneg_left (add_nonneg (diag_nonneg _)
      (mul_nonneg (by norm_num) (frob_nonneg _)))
  | succ k ih =>
    let S := (8:ℝ) • (spectral U d)^2
    have hs : ∀ b, mgf p (mask x b) S ≤ Real.exp (diag S + 16*frob S + N*(B/2)*(1/2)^k) := by
      intro b
      unfold S
      rw [spectral_square,spectral_smul]
      apply ih (h.masked b) (by positivity) (by linarith)
      intro i
      simp only [Pi.smul_apply,smul_eq_mul,abs_of_nonneg (by positivity : 0 ≤ 8*(d i)^2)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
      rw [sq_abs] at hh
      nlinarith only [hh,mul_le_mul_of_nonneg_left hB hb]
    apply (h.recursion (spectral_symm _ _) hs).trans
    rw [Real.exp_le_exp,pow_succ]
    unfold S
    linarith only [contraction U hd hB]

theorem Coin.quadratic (h : Coin p x) (hs : T.IsSymm)
    (hl : ((1/16:ℝ) • (1:Mat N) + T).PosSemidef)
    (hu : ((1/16:ℝ) • (1:Mat N) - T).PosSemidef) :
    mgf p x T ≤ Real.exp (diag T + 16*frob T) := by
  obtain ⟨U,d,rfl⟩ := spectral_exists hs
  have hd (i) : |d i| ≤ 1/16 :=
    abs_le.mpr ⟨(spectral_lower _ _ _).mp hl i,(spectral_top _ _ _).mp hu i⟩
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((N:ℝ)*(1/16))).const_add
      (diag (spectral U d) + 16*frob (spectral U d)) |>.rexp
  rw [mul_zero,add_zero] at ht
  exact ge_of_tendsto' ht (fun k => iterate k U h (by norm_num) le_rfl hd)

end Squeezing.SharpPressure
