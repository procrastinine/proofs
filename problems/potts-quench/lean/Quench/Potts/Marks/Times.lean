module

public import Quench.Potts.Marks.Matrix

/-!
# Time arcs for comparing two quantum energy windows

The longer time arc controls the incoming energy with a chosen thermal
parameter. The shorter arc is allowed to vanish when the outgoing
window reaches microscopic energies. A single choice of the arcs
works for both unrestricted and fixed momentum sums.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n N : ℕ} {l H K δ r B : ℝ} {P : Bulk l}

def exterior (δ : ℝ) (n : ℕ) := ⌊δ * (slope * n)⌋₊
def interior (δ H : ℝ) (n : ℕ) := ⌊δ * (slope * n) / H⌋₊

theorem exterior_nonneg (n : ℕ) (hd : 0 < δ) : 0 ≤ δ * (slope * n) :=
  mul_nonneg hd.le (mul_nonneg slope_pos.le (Nat.cast_nonneg _))

theorem exterior_le (n : ℕ) (hd : 0 < δ) :
    (exterior δ n:ℝ) ≤ δ * (slope * n) := Nat.floor_le (exterior_nonneg n hd)

theorem exterior_pos (h : 1 ≤ δ * (slope*n)) : 0 < exterior δ n :=
  Nat.floor_pos.mpr h

theorem exterior_bound (h : 1 ≤ δ * (slope*n)) :
    δ * (slope*n) ≤ 2 * (exterior δ n:ℝ) := by
  have ht : δ * (slope*n) < exterior δ n + (1:ℝ) := Nat.lt_floor_add_one _
  have hs : (1:ℝ) ≤ exterior δ n := by exact_mod_cast exterior_pos h
  linarith

theorem exterior_short (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    exterior δ n ≤ n := by
  have hp := slope_pos
  exact Nat.cast_le.mp ((exterior_le n hd).trans
    ((mul_le_of_le_one_left (by positivity) hd').trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) slope_le)))

theorem interior_le (n : ℕ) (hd : 0 < δ) (hH : 1 ≤ H) :
    interior δ H n ≤ exterior δ n :=
  Nat.floor_mono (div_le_self (exterior_nonneg n hd) hH)

theorem interior_weight (n : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1) (hH : 1 ≤ H) :
    (interior δ H n:ℝ) * H ≤ slope * n := by
  have hp := slope_pos
  exact ((le_div_iff₀ (zero_lt_one.trans_le hH)).mp
    (Nat.floor_le (div_nonneg (exterior_nonneg n hd) (zero_le_one.trans hH)))).trans
    (mul_le_of_le_one_left (by positivity) hd')

theorem interior_separation (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r)
    (hN : 0 < N) (hl : r*N ≤ n) (hH : 1 ≤ H) :
    (N:ℝ)/(interior δ H n + 1:ℕ) ≤ (δ*slope*r)⁻¹ * (1+min H n) := by
  have hp := slope_pos
  have ht : 0 < (↑(interior δ H n + 1:ℕ):ℝ) := by positivity
  rw [inv_mul_eq_div,div_le_div_iff₀ ht (by positivity)]
  rcases le_total H (n:ℝ) with h|h
  · rw [min_eq_left h]
    have he := (div_lt_iff₀ (zero_lt_one.trans_le hH)).mp
      (show δ*(slope*n)/H < (↑(interior δ H n+1:ℕ):ℝ) by
        rw [Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _)
    calc
      _ = δ*(slope*(r*N)) := by ring
      _ ≤ δ*(slope*n) := by gcongr
      _ ≤ _ := by linarith
  · rw [min_eq_right h]
    have hp' : δ*slope ≤ 1 := (mul_le_of_le_one_left hp.le hd').trans slope_le
    have hs : (1:ℝ) ≤ (↑(interior δ H n+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_left _ _)
    calc
      _ = δ*slope*(r*N) := by ring
      _ ≤ r*N := mul_le_of_le_one_left (by positivity) hp'
      _ ≤ n := hl
      _ ≤ 1+(n:ℝ) := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs

theorem time_aspect (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : 1 ≤ δ*(slope*n)) (hH : 1 ≤ H)
    (hl : r*N ≤ n) (hu : (n:ℝ) ≤ B*N) :
    (δ*slope*r/2)*N ≤ (↑(min n (interior δ H n + exterior δ n)):ℝ) ∧
    (↑(max n (interior δ H n + exterior δ n)):ℝ) ≤ (2*B)*N := by
  have he := exterior_short hd hd' n
  have hi := interior_le n hd hH
  have hl' : exterior δ n ≤ min n (interior δ H n + exterior δ n) := by omega
  have hu' : max n (interior δ H n + exterior δ n) ≤ 2*n := by omega
  constructor
  · refine le_trans ?_ (Nat.cast_le.mpr hl')
    have hp := slope_pos
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ δ*slope by positivity)
    linarith [exterior_bound hs]
  refine le_trans (Nat.cast_le.mpr hu') ?_
  push_cast
  linarith

variable (D : Calibrated C P)
include D

theorem time_weights (S : RowSpectrum C n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hK : 1 ≤ K) (hk : K ≤ slope*n) (hH : 1 ≤ H)
    {i j : Fin n → C} (hi : i ∈ S.below l K) (hj : j ∈ S.below l H) :
    exp (-(δ*K+1)) ≤ S.base P i^(exterior δ n) * S.base P j^(interior δ H n) := by
  have hp : 0 < K := zero_lt_one.trans_le hK
  have he : (exterior δ n:ℝ) * K ≤ δ*K * (slope*n) := by
    rw [mul_right_comm δ]
    exact mul_le_mul_of_nonneg_right (exterior_le n hd) hp.le
  have ht := interior_weight n hd hd' hH
  have hx : interior δ H n = 0 ∨ H ≤ slope*n := by
    rcases Nat.eq_zero_or_pos (interior δ H n) with h|h
    · exact Or.inl h
    exact Or.inr ((le_mul_of_one_le_left (zero_le_one.trans hH)
      (show (1:ℝ) ≤ interior δ H n by exact_mod_cast h)).trans ht)
  rw [neg_add,exp_add]
  exact mul_le_mul (S.base_power D hK (by positivity) (Or.inr hk) he hi)
    (S.base_power D hH zero_le_one hx (by simpa using ht) hj) (exp_pos _).le
    (pow_nonneg (S.base_nonneg _ _) _)

end Quench.Potts.RowSpectrum
