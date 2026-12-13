module

public import Quench.Response.Row

/-!
# Separated blocks of sites

For a filtered spectrum, the correlations across widely separated blocks
are exponentially small. We test it with a squared Fourier sum over an
array of such blocks. This converts an estimate on one short block into
a momentum bound on the much finer scale of the entire array.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex

namespace Quench

def decayFactor (b c : ℝ) := sSup (range fun m : ℕ =>
  (m:ℝ)^b * Real.exp (-(c/2)*m))

theorem decayFactor_le {c : ℝ} (hc : 0 < c) (b : ℝ) (m : ℕ) :
    (m:ℝ)^b * Real.exp (-(c/2)*m) ≤ decayFactor b c := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b (c/2) (half_pos hc)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact le_csSup h.bddAbove_range (mem_range_self m)

theorem decayFactor_nonneg {c : ℝ} (hc : 0 < c) (b : ℝ) :
    0 ≤ decayFactor b c := le_trans (by positivity) (decayFactor_le hc b 1)

def blockCount (n : ℝ) (K m : ℕ) := ⌈n / (2*K*m)⌉₊

def blockIndex (K m : ℕ) (z : ℕ × ℕ) : ℤ := (K:ℤ)*m*z.1 + z.2

def blockPairs (L m : ℕ) := Finset.range L ×ˢ Finset.range m

variable {K m L : ℕ} {n M b c B D : ℝ}

theorem blockCount_pos (hn : 0 < n) (hK : 2 ≤ K) (hm : 0 < m) : 0 < blockCount n K m :=
  Nat.ceil_pos.mpr (by positivity)

theorem blockIndex_range (hn : 0 < n) (hK : 2 ≤ K) (hm : 0 < m)
    (hr : (m:ℝ)-1 ≤ n) (z) (hz : z ∈ blockPairs (blockCount n K m) m) :
    (1:ℝ) * |(blockIndex K m z:ℝ)| ≤ n := by
  obtain ⟨a,i⟩ := z
  simp only [blockPairs,Finset.mem_product,Finset.mem_range] at hz
  have hi : (i:ℝ)+1 ≤ m := by exact_mod_cast hz.2
  unfold blockIndex
  push_cast
  rw [abs_of_nonneg (by positivity),one_mul]
  by_cases ha : a = 0
  · simp only [ha,Nat.cast_zero,mul_zero,zero_add]
    linarith
  have hp : 0 < 2*(K:ℝ)*m := by positivity
  have h₁ : (a:ℝ)+1 ≤ blockCount n K m := by exact_mod_cast hz.1
  have h₂ : (blockCount n K m:ℝ) < n / (2*K*m) + 1 :=
    Nat.ceil_lt_add_one (div_pos hn hp).le
  have h₃ := (lt_div_iff₀ hp).mp (show (a:ℝ) < n/(2*K*m) by linarith)
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hb : (m:ℝ) ≤ K*(m:ℝ)*a :=
    (le_mul_of_one_le_left (by positivity) hk).trans (le_mul_of_one_le_right (by positivity) ha')
  linarith

theorem blockIndex_separation (hK : 2 ≤ K) {a z i j : ℕ}
    (haz : a ≠ z) (hi : i ∈ Finset.range m) (hj : j ∈ Finset.range m) :
    ((K:ℝ)-1) * m * |(a:ℝ)-z| ≤
      |((blockIndex K m (a,i) - blockIndex K m (z,j):ℤ):ℝ)| := by
  have hd : 1 ≤ |(a:ℝ)-z| := by
    have : (1:ℤ) ≤ |(a:ℤ)-z| := Int.one_le_abs (by omega)
    exact_mod_cast this
  have hi' : (i:ℝ) < m := by exact_mod_cast Finset.mem_range.mp hi
  have hj' : (j:ℝ) < m := by exact_mod_cast Finset.mem_range.mp hj
  have hu : |(j:ℝ)-i| ≤ m := abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith [Nat.cast_nonneg (α := ℝ) i]⟩
  have ht := abs_sub_abs_le_abs_sub ((K:ℝ)*m*((a:ℝ)-z)) ((j:ℝ)-i)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ K*m)] at ht
  unfold blockIndex
  push_cast
  rw [show (K:ℝ)*m*a+i-(K*m*z+j) = K*m*((a:ℝ)-z)-((j:ℝ)-i) by ring]
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) m) hd]

theorem expSeries_row (hc : 0 < c) (L a : ℕ) :
    (∑ z ∈ Finset.range L, Real.exp (-(c/2)* |(a:ℝ)-z|)) ≤ expSeries c := by
  let f := fun z : ℕ => (a:ℤ)-z
  have hf : InjOn f ↑(Finset.range L) := by
    intro z _ w _ hw
    unfold f at hw
    omega
  have h := (expSeries_summable hc).sum_le_tsum ((Finset.range L).image f)
    (fun _ _ => by positivity)
  rw [Finset.sum_image hf] at h
  simpa only [f,Int.cast_sub,Int.cast_natCast,expSeries] using h

/-- The diagonal estimate and the decay beyond K−1 block lengths have
different physical sources. Both are used only at the indicated scale. -/
structure BlockEstimates (μ : Measure ℝ) (n M b D B c : ℝ) (K m : ℕ) : Prop where
  diagonal : ∀ k, (∫ p, blockSquare n k m p ∂μ) ≤ D * M^b * (m:ℝ)^2
  separate : ∀ j : ℤ, ((K:ℝ)-1) * m ≤ |(j:ℝ)| →
    ‖spatialCoefficient μ n j‖ ≤ B * n^b * Real.exp (-c * |(j:ℝ)|)

variable {μ : Measure ℝ}

theorem BlockEstimates.cross (h : BlockEstimates μ n M b D B c K m)
    (hn : 0 < n) (hM : 0 < M) (hb : 0 ≤ b) (hB : 0 ≤ B) (hc : 0 < c)
    (hK : 2 ≤ K) (hl : n/M ≤ m) {a z i j : ℕ}
    (haz : a ≠ z) (hi : i ∈ Finset.range m) (hj : j ∈ Finset.range m) (k : ℝ) :
    phasedCoefficient μ n k (blockIndex K m (a,i) - blockIndex K m (z,j)) ≤
      (B * decayFactor b c) * M^b * Real.exp (-(c/2)* |(a:ℝ)-z|) := by
  let d := blockIndex K m (a,i) - blockIndex K m (z,j)
  have hd := blockIndex_separation hK haz hi hj
  have hz : 1 ≤ |(a:ℝ)-z| := by
    have : (1:ℤ) ≤ |(a:ℤ)-z| := Int.one_le_abs (by omega)
    exact_mod_cast this
  have hk : 2 ≤ (K:ℝ) := by exact_mod_cast hK
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le i |>.trans_lt
    (Finset.mem_range.mp hi))
  have hm' : (m:ℝ) ≤ ((K:ℝ)-1)*m :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hs : ((K:ℝ)-1) * m ≤ |(d:ℝ)| :=
    (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hm') hz).trans hd
  have ht : |(a:ℝ)-z| ≤ |(d:ℝ)| :=
    (le_mul_of_one_le_left (abs_nonneg _) (hm.trans hm')).trans hd
  have he : Real.exp (-c * |(d:ℝ)|) ≤
      Real.exp (-(c/2)*m) * Real.exp (-(c/2)* |(a:ℝ)-z|) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (hm'.trans hs) hc.le,
      mul_le_mul_of_nonneg_left ht hc.le]
  have hn' : n^b ≤ (m:ℝ)^b * M^b := by
    rw [← Real.mul_rpow (by positivity) hM.le]
    exact Real.rpow_le_rpow hn.le ((div_le_iff₀ hM).mp hl) hb
  refine (phasedCoefficient_le _ _ _ _).trans ((h.separate d hs).trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn' hB) he (Real.exp_pos _).le
    (by positivity)).trans ?_
  calc
    _ = (B * ((m:ℝ)^b * Real.exp (-(c/2)*m))) * M^b * Real.exp (-(c/2)* |(a:ℝ)-z|) := by ring
    _ ≤ _ := by gcongr; exact decayFactor_le hc b m

end Quench
end
