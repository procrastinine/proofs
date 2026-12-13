module

public import Squeezing.BinomialWindowMass
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Selecting several good charges at once

A small charge-averaged error implies that one positive charge on the
scale $\sqrt N$ has small error simultaneously at itself, both nearest
neighbours, its triple and five times that charge. The parity of the spin count is unrestricted.
For odd $N$ the five selected charges are all half-integers.
-/

noncomputable section
namespace Squeezing.BinomialWindow

open Exchange SpinBath Finset

/-- An injective list of central spin counts has small total error if the
full computational-basis average does. -/
theorem sample {N L : ℕ} (hN : 2 ≤ N) (r : ℝ → ℝ) (hr : ∀ m, 0 ≤ r m) (ε : ℝ)
    (h : (∑ x : Config N, r (bathCharge x / 2)) ≤ (2:ℝ)^N * ε)
    (m : ℕ → ℝ) (t : ℕ → ℕ) (hin : Set.InjOn t ↑(range L))
    (ht : ∀ j ∈ range L, (t j:ℝ) ≤ Real.sqrt N / 4 ∧
      m j = ((N/2:ℕ):ℝ) + t j - (N:ℝ)/2) :
    (∑ j ∈ range L, r (m j)) ≤ 8 * Real.sqrt N * ε := by
  let e (j : ℕ) := N/2 + t j
  have he : Set.InjOn e ↑(range L) := fun _ hi _ hj h => hin hi hj (Nat.add_left_cancel h)
  have hes : image e (range L) ⊆ range (N+1) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hs : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    have h₂ : 2*t j ≤ N := by exact_mod_cast (show 2*(t j:ℝ) ≤ N by linarith [(ht j hj).1])
    rw [mem_range]
    unfold e
    omega
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^N)).mp
  calc
    _ ≤ 8 * Real.sqrt N * (∑ x : Config N, r (bathCharge x / 2)) := by
      rw [count,mul_sum,mul_sum]
      apply sum_le_sum_of_injOn e he hes
      · intro j hj
        obtain ⟨h₁,h₂⟩ := ht j hj
        dsimp [e]
        rw [Nat.cast_add,←h₂,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (mass N (t j) hN h₁) (hr _)
      · intro k _ _
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hr _))
    _ ≤ 8 * Real.sqrt N * ((2:ℝ)^N * ε) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The same charge works at all five arguments, including for odd $N$. -/
theorem select {N : ℕ} (hN : 10^10 ≤ N) (r : ℝ → ℝ) (hr : ∀ m, 0 ≤ r m)
    (a : ℝ) (ha : 0 < a)
    (h : (∑ x : Config N, r (bathCharge x / 2)) ≤ (2:ℝ)^N * a / 10^12) :
    ∃ m : ℝ, Real.sqrt N / 2048 ≤ m ∧ m ≤ Real.sqrt N / 1024 ∧
      r m ≤ a ∧ r (m+1) ≤ a ∧ r (m-1) ≤ a ∧ r (3*m) ≤ a ∧ r (5*m) ≤ a := by
  let L := ⌊Real.sqrt N / 4096⌋₊
  let m (j : ℕ) := ((N/2:ℕ):ℝ) + (3*(L:ℝ)+j) - (N:ℝ)/2
  have hq : (100000:ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hN
  have hL : (L:ℝ) ≤ Real.sqrt N / 4096 := Nat.floor_le (by positivity)
  have hL' : Real.sqrt N / 4096 < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hL₀ : 1 ≤ L := by exact_mod_cast (show (1:ℝ) ≤ L by linarith)
  have he : (∑ x : Config N, r (bathCharge x / 2)) ≤ (2:ℝ)^N * (a / 10^12) := by
    rwa [←mul_div_assoc]
  have hs := sample (L:=L) (show 2 ≤ N by omega) r hr (a / 10^12) he
  have hℝ {j : ℕ} (hj : j ∈ range L) : (j:ℝ) ≤ L :=
    Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hj))
  have h₁ := hs m (fun j => 3*L+j)
    (fun _ _ _ _ h => Nat.add_left_cancel h) (by
      intro j hj
      push_cast
      exact ⟨by linarith [hℝ hj],rfl⟩)
  have h₂ := hs (fun j => m j+1) (fun j => 3*L+j+1)
    (fun _ _ _ _ h => Nat.add_left_cancel (Nat.add_right_cancel h)) (by
      intro j hj
      push_cast
      exact ⟨by linarith [hℝ hj],by unfold m; ring⟩)
  have h₃ := hs (fun j => m j-1) (fun j => 3*L+j-1)
    (by intro i _ j _ hij; dsimp at hij; omega) (by
      intro j hj
      rw [Nat.cast_sub (by omega : 1 ≤ 3*L+j)]
      push_cast
      exact ⟨by linarith [hℝ hj],by unfold m; ring⟩)
  have h₄ := hs (fun j => 3*m j) (fun j => 3*(3*L+j)-(N-2*(N/2)))
    (by intro i _ j _ hij; dsimp at hij; omega) (by
      intro j hj
      rw [Nat.cast_sub (by omega : N-2*(N/2) ≤ 3*(3*L+j)),
        Nat.cast_sub (by omega : 2*(N/2) ≤ N)]
      push_cast
      have ht : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
      exact ⟨by linarith [hℝ hj],by unfold m; ring⟩)
  have h₅ := hs (fun j => 5*m j) (fun j => 5*(3*L+j)-2*(N-2*(N/2)))
    (by intro i _ j _ hij; dsimp at hij; omega) (by
      intro j hj
      rw [Nat.cast_sub (by omega : 2*(N-2*(N/2)) ≤ 5*(3*L+j)),
        Nat.cast_mul (2:ℕ),Nat.cast_sub (by omega : 2*(N/2) ≤ N)]
      push_cast
      have ht : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
      exact ⟨by linarith [hℝ hj],by unfold m; ring⟩)
  have h₆ : (∑ j ∈ range L, (r (m j)+r (m j+1)+r (m j-1)+r (3*m j)+r (5*m j))) <
      ∑ _j ∈ range L, a := by
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    have hbound : 40*Real.sqrt N/10^12 < (L:ℝ) := by linarith
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_lt_mul_of_pos_right hbound ha]
  obtain ⟨j,hj,hsmall⟩ := exists_lt_of_sum_lt h₆
  have hm : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
  have hm' : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
  refine ⟨m j,?_,?_,?_⟩
  · unfold m
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  · unfold m
    linarith [hℝ hj]
  · have hr₁ := hr (m j)
    have hr₂ := hr (m j+1)
    have hr₃ := hr (m j-1)
    have hr₄ := hr (3*m j)
    have hr₅ := hr (5*m j)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Squeezing.BinomialWindow
