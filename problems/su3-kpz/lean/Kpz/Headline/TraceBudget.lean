import Kpz.Profile.ScatterEgorov
import Kpz.Profile.ScatterGaugeSuperposition

/-!
# Explicit comparison constants for lists of rectangular rows

Only the envelope for a normalized charge depends on its matrix
entries. The shell estimate on rotations and the gate bounds give
a common power of the dimension. The separation scale then absorbs
the list moments and the square of the smallest width.
-/

noncomputable section

open Matrix Real

namespace Kpz.Headline.Static.Comparison

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Gauge

variable {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℂ} {N e D : ℝ}

omit [NeZero d] in
lemma large (hd : 10^250 ≤ d) : (10:ℝ)^250 ≤ d := by exact_mod_cast hd

omit [NeZero d] in
lemma one (hd : 10^250 ≤ d) : (1:ℝ) ≤ d := by
  exact le_trans (by norm_num) (large hd)

lemma comparison_bound (hd : 10^250 ≤ d) :
    comparisonConstant (Fin d) ≤ 1000*(d:ℝ)^2 := by
  have hp := mul_le_mul_of_nonneg_left Real.pi_le_four (show 0 ≤ 128*(d:ℝ)^2 by positivity)
  unfold comparisonConstant coneFactor
  rw [Fintype.card_fin]
  linarith only [one_le_pow₀ (one hd) (n:=2),hp]

lemma probe_bound (hh : Q.IsHermitian) (hm : trace (Q*Q) = (d:ℂ)) :
    probeWeight Q ≤ 2*(d:ℝ)^3 := by
  have ht : (trace (Q*Q)).re = Fintype.card (Fin d) := by simp [hm]
  simpa using normalized_probe hh ht

lemma gate_bound (hd : 10^250 ≤ d) (hh : Q.IsHermitian) (hm : trace (Q*Q) = (d:ℂ)) :
    gateConstant Q ≤ 5000*(d:ℝ)^8 := by
  have hd' := one hd
  have hr : rowBound (Fin d) ≤ 4*(d:ℝ) := by
    rw [rowBound,Fintype.card_fin]
    linarith
  have hf : factorSize (Fin d) ≤ 6*(d:ℝ) := by
    rw [factorSize]
    linarith
  have hr' : 0 ≤ rowBound (Fin d) := by unfold rowBound; positivity
  have hf' : 0 ≤ factorSize (Fin d) := by unfold factorSize; positivity
  unfold gateConstant
  rw [Fintype.card_fin]
  refine le_trans (b := 1+4*d+2*(d:ℝ)^3 + 10*d^2*(4*d)^2 +
      8*d^4*(6*d)^2*(4*d)^2) ?_ ?_
  · have hq := probe_bound hh hm
    gcongr
  · have hx (m : ℕ) (h : m ≤ 8) := pow_le_pow_right₀ hd' h
    linarith only [hx 0 (by decide),hx 1 (by decide),hx 3 (by decide),hx 4 (by decide),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 8]

lemma cost_bound (hd : 10^250 ≤ d) (hh : Q.IsHermitian) (hm : trace (Q*Q) = (d:ℂ)) :
    costConstant Q ≤ (d:ℝ)^128 := by
  have hc := comparisonConstant_one (Fin d)
  have hg := gateConstant_one Q
  calc
    _ ≤ 18 * (1000*(d:ℝ)^2)^3 * (5000*(d:ℝ)^8)^15 := by
      unfold costConstant
      gcongr
      · exact comparison_bound hd
      · exact gate_bound hd hh hm
    _ = (18 * 1000^3 * 5000^15) * (d:ℝ)^126 := by ring
    _ ≤ (d:ℝ)^2 * d^126 := by
      gcongr
      exact le_trans (by norm_num) (le_trans (large hd) (le_self_pow₀ (one hd) (by norm_num)))
    _ = _ := by rw [←pow_add]

lemma budget (hd : 10^250 ≤ d) (hh : Q.IsHermitian) (hm : trace (Q*Q) = (d:ℂ)) :
    LawBudget Q ((d:ℝ)^128) := by
  refine ⟨one_le_pow₀ (one hd),?_,?_,cost_bound hd hh hm⟩
  · exact (div_le_self (by positivity) (by norm_num)).trans (le_self_pow₀ (one hd) (by norm_num))
  have hn := probeWeight_nonneg Q
  calc
    _ ≤ (2*(d:ℝ)^3)^2/2 := by gcongr; exact probe_bound hh hm
    _ = 2*(d:ℝ)^6 := by ring
    _ ≤ (d:ℝ)^122 * d^6 := by
      gcongr
      exact le_trans (by norm_num) (le_trans (large hd) (le_self_pow₀ (one hd) (by norm_num)))
    _ = _ := by rw [←pow_add]

lemma test_scale (hN : 1 ≤ N) : TestScale N (1/96) := by
  have hn := zero_lt_one.trans_le hN
  refine ⟨hN,one_le_rpow hN (by norm_num),Real.rpow_le_self_of_one_le hN (by norm_num),?_⟩
  rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_neg hn.le]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

omit [NeZero d] in
lemma base (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1) : 1 ≤ 2*d/e := by
  rw [le_div_iff₀ he]
  linarith [one hd]

omit [NeZero d] in
lemma scale (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hn : (2*d/e)^80000 ≤ N) : 1 ≤ N :=
  (one_le_pow₀ (base hd he he')).trans hn

omit [NeZero d] in
lemma gain (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hn : (2*d/e)^80000 ≤ N) :
    (2*d/e)^416 ≤ N^((1/96:ℝ)/2) := by
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hn (by norm_num))
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (base hd he he') (by norm_num)

lemma moment_bound : momentConstant 18 + 3 ≤ (2:ℝ)^398 := by
  have h : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  unfold momentConstant
  refine le_trans (b := (2:ℝ)^80) ?_ (pow_le_pow_right₀ (by norm_num) (by decide))
  norm_num [Nat.factorial]
  linarith

omit [NeZero d] in
lemma count (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1) :
    1 ≤ (d:ℝ)^16 / e^12 := by
  rw [one_le_div (by positivity)]
  exact (pow_le_one₀ he.le he').trans (one_le_pow₀ (one hd))

omit [NeZero d] in
lemma list_bound (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hn : (2*d/e)^80000 ≤ N) (hD : 1 ≤ D) (hD' : D ≤ (d:ℝ)^16/e^12) :
    listBudget D ((d:ℝ)^128) N (1/96) ≤ e^2 := by
  have hn' := scale hd he he' hn
  have hs : 1+D ≤ 2*((d:ℝ)^16/e^12) := by linarith [count hd he he']
  have hm : 0 ≤ momentConstant 18 := by unfold momentConstant; positivity
  rw [listBudget,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (d:ℝ)^128 * 2^398 * (2*(d^16/e^12))^18 := by
      gcongr
      exact moment_bound
    _ = e^2 * (2*d/e)^416 * e^198 := by
      field_simp
    _ ≤ e^2 * (2*d/e)^416 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ he.le he')
    _ ≤ _ := mul_le_mul_of_nonneg_left (gain hd he he' hn) (sq_nonneg _)

end Kpz.Headline.Static.Comparison
