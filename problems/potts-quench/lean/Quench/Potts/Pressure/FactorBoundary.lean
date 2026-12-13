module

public import Quench.Potts.Pressure.LogSeries

/-!
# Positivity and boundary values of the logarithmic series
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Factor

open Real

def curve (z : ℂ) := z*(1-z)

def data (d y : ℝ) := log (1+(y/d)^2)

variable {a d : ℝ} {z w : ℂ}

theorem curve_nonneg (hz : z ∈ band) : 0 ≤ (curve z).re := by
  simp [curve]
  nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2),sq_nonneg z.im]

theorem mem_region (hw : 0 ≤ w.re) : w ∈ region := lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) hw

theorem curve_mem (hz : z ∈ band) : curve z ∈ region := mem_region (curve_nonneg hz)

theorem block_re (a : ℝ) (k : ℕ) (w : ℂ) : (block a k w).re =
    2 * ((term (pole a k) w).re - (term (pole a k+1) w).re) := by
  simp [block]

theorem potential_nonneg (ha : 1 ≤ a) (hw : 0 ≤ w.re) : 0 ≤ (potential a w).re := by
  rw [potential, Complex.re_tsum (block_summable ha (mem_region hw))]
  refine tsum_nonneg fun k => ?_
  rw [block_re]
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr (term_mono (pole_one ha k) (by linarith) hw))

theorem potential_re_le (ha : 1 ≤ a) (hw : 0 ≤ w.re) : (potential a w).re ≤ 2 * (term a w).re := by
  have h := Complex.hasSum_re (block_summable ha (mem_region hw)).hasSum
  refine le_of_tendsto h.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  have ht : ∑ i ∈ range n, (block a i w).re ≤
      2 * ∑ i ∈ range n, ((term (pole a i) w).re - (term (pole a (i+1)) w).re) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have he := term_mono (a := pole a i+1) (d := pole a (i+1))
      (by linarith [pole_one ha i]) (by rw [pole_succ];linarith) hw
    rw [block_re]
    linarith
  rw [sum_range_sub' (fun i => (term (pole a i) w).re), pole_zero] at ht
  linarith [term_nonneg (pole_one ha n) hw]

theorem term_re_le (hd : 1 ≤ d) (hw : 0 ≤ w.re) {y : ℝ} (hy : ‖w‖ ≤ y^2) :
    (term d w).re ≤ data d y := by
  have hp : 0 < d := by linarith
  rw [term,Complex.log_re,data,div_pow]
  refine Real.log_le_log (norm_pos_iff.mpr (linear_ne hd (mem_region hw))) ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_of_nonneg (coeff_pos hd).le,coeff,one_div,inv_mul_eq_div]
  gcongr
  nlinarith

theorem data_eq (hd : 1 ≤ d) (hz : z.re = 0) :
    2 * (term d (curve z)).re = data d z.im + data (d+1) z.im := by
  have hp : 0 < d := by linarith
  have he : ‖linear d (curve z)‖^2 = (1+(z.im/d)^2)*(1+(z.im/(d+1))^2) := by
    simp [Complex.sq_norm,Complex.normSq_apply,curve,linear,coeff,hz]
    field_simp
    ring
  rw [term, Complex.log_re,data,data, ← Real.log_mul (by positivity) (by positivity), ← he,
    Real.log_pow]
  norm_num

theorem block_edge (ha : 1 ≤ a) (hz : z.re = 0) (k : ℕ) :
    (block a k (curve z)).re = data (pole a k) z.im - data (pole a (k+1)) z.im := by
  rw [block_re, mul_sub, data_eq (pole_one ha k) hz,
    data_eq (show 1 ≤ pole a k + 1 by linarith [pole_one ha k]) hz, pole_succ,
    add_assoc (pole a k), one_add_one_eq_two]
  ring

theorem potential_edge (ha : 1 ≤ a) (hz : z.re = 0) :
    (potential a (curve z)).re = data a z.im := by
  have hm := curve_mem (band_of_left hz)
  have h := (Complex.hasSum_re (block_summable ha hm).hasSum).tendsto_sum_nat
  have ht : Tendsto (pole a) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ pole a n by
      unfold pole; linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop
  have h' := (((tendsto_const_nhds (x := z.im)).div_atTop ht).pow 2).const_add 1
  have hu := (h'.log (by norm_num)).const_sub (data a z.im)
  rw [zero_pow (by norm_num),add_zero,Real.log_one,sub_zero] at hu
  refine tendsto_nhds_unique h (hu.congr' (Eventually.of_forall fun n => ?_))
  simp only [block_edge ha hz,sum_range_sub' (fun k => data (pole a k) z.im),pole_zero]
  rfl

end Quench.Potts.Factor
end
