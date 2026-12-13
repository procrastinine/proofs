module

public import Quench.Response.SeparatedBlocks

/-!
# The momentum gain in a frequency band

For any finite positive measure on momentum, two estimates at the block
scale imply a gain of one inverse power of the frequency. One estimate is
on the Fourier sum for a single block. The other is exponential decay of
the coefficients beyond a fixed multiple of its length.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology

namespace Quench

def blockConstant (v b D B c : ℝ) (K : ℕ) :=
  8 * (D + B*decayFactor b c) * expSeries c * K * (1 + v⁻¹)

variable {K m L : ℕ} {n M b c B D v : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem expSeries_nonneg (c : ℝ) : 0 ≤ expSeries c :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem blockConstant_nonneg (hv : 0 < v) (b : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hc : 0 < c) (K : ℕ) : 0 ≤ blockConstant v b D B c K := by
  have he := expSeries_nonneg c
  have hf := decayFactor_nonneg hc b
  unfold blockConstant
  positivity

theorem BlockEstimates.pair (h : BlockEstimates μ n M b D B c K m)
    (hn : 0 < n) (hM : 0 < M) (hb : 0 ≤ b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hc : 0 < c)
    (hK : 2 ≤ K) (hl : n/M ≤ m) (a z : ℕ) (k : ℝ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      phasedCoefficient μ n k (blockIndex K m (a,i) - blockIndex K m (z,j))) ≤
      (D+B*decayFactor b c) * M^b * (m:ℝ)^2 * Real.exp (-(c/2) * |(a:ℝ)-z|) := by
  by_cases haz : a = z
  · subst z
    have he := h.diagonal k
    rw [blockSquare,siteSquare_integral] at he
    simp only [blockIndex,add_sub_add_left_eq_sub,sub_self,abs_zero,mul_zero,Real.exp_zero,mul_one]
    refine he.trans ?_
    have hf := decayFactor_nonneg hc b
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have he := Finset.sum_le_sum (s := Finset.range m) (fun i hi =>
    Finset.sum_le_sum (s := Finset.range m) (fun j hj =>
      h.cross hn hM hb hB hc hK hl haz hi hj k))
  refine he.trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _ = (B*decayFactor b c) * M^b * (m:ℝ)^2 * Real.exp (-(c/2) * |(a:ℝ)-z|) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hD

theorem BlockEstimates.array (h : BlockEstimates μ n M b D B c K m)
    (hn : 0 < n) (hM : 0 < M) (hb : 0 ≤ b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hc : 0 < c)
    (hK : 2 ≤ K) (hl : n/M ≤ m) (L : ℕ) (k : ℝ) :
    (∫ p, siteSquare n k (blockPairs L m) (blockIndex K m) p ∂μ) ≤
      L * ((D+B*decayFactor b c)*M^b*(m:ℝ)^2 * expSeries c) := by
  have hd := decayFactor_nonneg hc b
  rw [siteSquare_integral]
  simp only [blockPairs,Finset.sum_product]
  have he (a : ℕ) :
      (∑ i ∈ Finset.range m, ∑ z ∈ Finset.range L, ∑ j ∈ Finset.range m,
        phasedCoefficient μ n k (blockIndex K m (a,i) - blockIndex K m (z,j))) ≤
        (D+B*decayFactor b c)*M^b*(m:ℝ)^2 * expSeries c := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun z _ => h.pair hn hM hb hD hB hc hK hl a z k)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (expSeries_row hc L a) (by positivity)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range L) (fun a _ => he a)

theorem BlockEstimates.interval (h : BlockEstimates μ n M b D B c K m)
    (hn : 0 < n) (hM : 0 < M) (hb : 0 ≤ b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hc : 0 < c)
    (hK : 2 ≤ K) (hl : n/M ≤ m) (hr : (m:ℝ)-1 ≤ n) (k : ℝ) :
    μ.real (momentumInterval k 1) * blockCount n K m ≤
      4 * (D+B*decayFactor b c) * M^b * expSeries c := by
  have hm : 0 < m := by exact_mod_cast (lt_of_lt_of_le (div_pos hn hM) hl)
  have hL := blockCount_pos hn hK hm
  have he := (siteSquare_mass (μ := μ) (k := k) hn (blockIndex_range hn hK hm hr)).trans
    (h.array hn hM hb hD hB hc hK hl _ k)
  simp only [blockPairs,Finset.card_product,Finset.card_range,Nat.cast_mul] at he
  apply (mul_le_mul_iff_left₀ (show 0 < (blockCount n K m:ℝ)*(m:ℝ)^2/4 by positivity)).mp
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

theorem blockCount_lower (hn : 0 < n) (_hv : 0 < v) (hM : 0 < M) (hr : M ≤ n/v) (hK : 2 ≤ K) :
    M ≤ (blockCount n K (blockLength n M):ℝ) * (2*K*(1+v⁻¹)) := by
  let m := blockLength n M
  let L := blockCount n K m
  have hm : 0 < m := blockLength_pos hn hM
  have h₁ : n ≤ (L:ℝ) * (2*K*m) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h₂ : (m:ℝ)*M ≤ n*(1+v⁻¹) := by
    have he := (lt_div_iff₀ hM).mp (blockLength_upper hn hM)
    rw [div_eq_mul_inv] at hr
    unfold m
    linarith
  change M ≤ (L:ℝ) * (2*K*(1+v⁻¹))
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [mul_comm M]
  calc
    _ ≤ ((L:ℝ) * (2*K*m)) * M := mul_le_mul_of_nonneg_right h₁ hM.le
    _ = (L:ℝ) * (2*K) * ((m:ℝ)*M) := by ring
    _ ≤ (L:ℝ) * (2*K) * (n*(1+v⁻¹)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

theorem BlockEstimates.unit (h : BlockEstimates μ n M b D B c K (blockLength n M))
    (hn : 0 < n) (hv : 0 < v) (hM : 1 ≤ M) (hr : M ≤ n/v)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hc : 0 < c) (hK : 2 ≤ K) (k : ℝ) :
    μ.real (momentumInterval k 1) ≤ blockConstant v b D B c K * M^(b-1) := by
  have hp := zero_lt_one.trans_le hM
  have hm := (blockLength_upper hn hp).le.trans (div_le_self hn.le hM)
  have he := h.interval hn hp hb hD hB hc hK (blockLength_lower _ _) hm k
  rw [Real.rpow_sub hp,Real.rpow_one,← mul_div_assoc,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (blockCount_lower hn hv hp hr hK)
    (measureReal_nonneg (μ := μ) (s := momentumInterval k 1))).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (show 0 ≤ 2*K*(1+v⁻¹) by positivity)).trans_eq
    (by unfold blockConstant; ring)

end Quench
end
