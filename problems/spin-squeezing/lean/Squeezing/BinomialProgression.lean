module

public import Squeezing.BinomialWindow

@[expose] public section

/-!
# Good charges at each step of an arithmetic progression

The starting point may depend on the step. The third difference of
a cubic polynomial is independent of that starting point.
-/

noncomputable section
namespace Squeezing.BinomialWindow
open Exchange SpinBath Finset

theorem progression {N : ℕ} (hN : 10^10 ≤ N) (r : ℝ → ℝ) (hr : ∀ m, 0 ≤ r m)
    (a : ℝ) (ha : 0 < a)
    (h : (∑ x : Config N, r (bathCharge x / 2)) ≤ (2:ℝ)^N * a / 10^12)
    (k : ℕ) (hk : (k:ℝ) ≤ Real.sqrt N / 32) :
    ∃ m : ℝ, 0 ≤ m ∧ m+3*k ≤ Real.sqrt N/8 ∧
      r m ≤ a ∧ r (m+k) ≤ a ∧ r (m+2*k) ≤ a ∧ r (m+3*k) ≤ a := by
  let L := ⌊Real.sqrt N / 128⌋₊
  let m (j : ℕ) := ((N/2:ℕ):ℝ) + ((L:ℝ)+j) - (N:ℝ)/2
  have hq : (100000:ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hN
  have hL : (L:ℝ) ≤ Real.sqrt N / 128 := Nat.floor_le (by positivity)
  have hL' : Real.sqrt N / 128 < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have he : (∑ x : Config N, r (bathCharge x / 2)) ≤ (2:ℝ)^N * (a / 10^12) := by
    rwa [←mul_div_assoc]
  have hs (i : ℕ) (hi : i ≤ 3) :
      (∑ j ∈ range L, r (m j+i*k)) ≤ 8 * Real.sqrt N * (a / 10^12) := by
    apply sample (by omega) r hr _ he _ (fun j => L+j+i*k)
      (fun _ _ _ _ h => Nat.add_left_cancel (Nat.add_right_cancel h))
    intro j hj
    have hj' : (j:ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hj))
    have hi' : (i:ℝ) ≤ 3 := by exact_mod_cast hi
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) k)],
      by unfold m; ring⟩
  have hsum : (∑ j ∈ range L, (r (m j)+r (m j+k)+r (m j+2*k)+r (m j+3*k))) <
      ∑ _j ∈ range L, a := by
    have h0 := hs 0 (by decide)
    have h1 := hs 1 (by decide)
    have h2 := hs 2 (by decide)
    have h3 := hs 3 (by decide)
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero] at *
    have hbound : 32*Real.sqrt N/10^12 < (L:ℝ) := by linarith
    linarith only [h0,h1,h2,h3,mul_lt_mul_of_pos_right hbound ha]
  obtain ⟨j,hj,hsmall⟩ := exists_lt_of_sum_lt hsum
  have hm : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
  have hm' : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
  have hj' : (j:ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hj))
  refine ⟨m j,?_,?_,?_⟩
  · unfold m
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  · unfold m; linarith
  · have h0 := hr (m j)
    have h1 := hr (m j+k)
    have h2 := hr (m j+2*k)
    have h3 := hr (m j+3*k)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Squeezing.BinomialWindow
