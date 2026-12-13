module

public import Mbl.Counting.BlockCharge

/-!
# Length, spacing and angular resolution

The number of cuts is of order ε⁻¹. A block of length of order
ε⁻⁴(1+R)² resolves the angular grid after subtraction of the product
law. Their product bounds the size of the retained block.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset
open scoped BigOperators

namespace Block

variable {S : Type*} [Fintype S] (s : Site S) {ε R : ℝ}

/-- Number of cuts in the measurement. -/
def cuts (ε : ℝ) : ℕ := ⌈2/ε⌉₊

/-- Number of grid points before taking differences. -/
def points (ε : ℝ) : ℕ := ⌈8/ε^2⌉₊

/-- Width of the frequency grid. -/
def width (s : Site S) (R : ℝ) := s.radius / (1+R)

/-- Spacing between the successive cuts. -/
def spacing (s : Site S) (ε R : ℝ) : ℕ :=
  ⌈128 * Real.pi / ((width s R)^2 * ε^4)⌉₊

/-- This coefficient is independent of time, disorder, R and ε. -/
def lengthConstant (s : Site S) := 2 * (128*Real.pi+1) / s.radius^2

theorem cuts_lower (hε : 0 < ε) : 2 ≤ cuts ε * ε :=
  (div_le_iff₀ hε).mp (Nat.le_ceil _)

theorem cuts_pos (hε : 0 < ε) : 0 < cuts ε := by
  unfold cuts
  exact Nat.ceil_pos.mpr (by positivity)

theorem points_lower (hε : 0 < ε) : 8 ≤ points ε * ε^2 :=
  (div_le_iff₀ (by positivity : 0 < ε^2)).mp (Nat.le_ceil _)

theorem points_pos (hε : 0 < ε) : 0 < points ε := by
  unfold points
  exact Nat.ceil_pos.mpr (by positivity)

theorem width_pos (hR : 0 ≤ R) : 0 < width s R := div_pos s.radius_pos (by positivity)

theorem width_le (hR : 0 ≤ R) : width s R ≤ s.radius :=
  div_le_self s.radius_pos.le (by linarith)

theorem width_close (hR : 0 ≤ R) : width s R * (2*R) ≤ 1/2 := by
  rw [width,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+R)]
  linarith [mul_le_mul_of_nonneg_right s.radius_le hR]

theorem spacing_pos (hε : 0 < ε) (hR : 0 ≤ R) : 0 < spacing s ε R := by
  have := width_pos s hR
  exact Nat.ceil_pos.mpr (by positivity)

/-- The continuous-angle choice of spacing also suffices for the
finite grid, with room in the numerical constant. -/
theorem resolved (hε : 0 < ε) (he : ε < 1/2) (hR : 0 ≤ R) {n : ℕ}
    (hn : spacing s ε R ≤ n) : 4 * (points ε : ℝ)^2 ≤ n * (width s R)^2 := by
  have ha := width_pos s hR
  have hq : (points ε : ℝ)*ε^2 ≤ 9 := by
    have h : (points ε : ℝ) < 8/ε^2+1 := Nat.ceil_lt_add_one (by positivity)
    have hh := mul_lt_mul_of_pos_right h (show 0 < ε^2 by positivity)
    rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at hh
    nlinarith
  have hd : 128*Real.pi ≤ (n : ℝ) * ((width s R)^2 * ε^4) :=
    (div_le_iff₀ (by positivity : 0 < (width s R)^2 * ε^4)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < ε^4)).mp
  linarith [pow_le_pow_left₀ (by positivity) hq 2,Real.pi_gt_three]

/-- Uniform length bound with explicit ε⁻⁵ dependence. -/
theorem length_bound (hε : 0 < ε) (he : ε < 1/2) (hR : 0 ≤ R) {n : ℕ}
    (hn : n ≤ (cuts ε-1) * spacing s ε R) :
    (n : ℝ) ≤ lengthConstant s / ε^5 * (1+R)^2 := by
  have ha := width_pos s hR
  have hc : (↑(cuts ε - 1) : ℝ) ≤ 2/ε := by
    rw [Nat.cast_sub (cuts_pos hε),Nat.cast_one]
    have h : (cuts ε : ℝ) < 2/ε+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hd : (spacing s ε R : ℝ) ≤ (128*Real.pi+1)/((width s R)^2 * ε^4) := by
    have hh : (spacing s ε R : ℝ) < 128*Real.pi / ((width s R)^2 * ε^4)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    refine hh.le.trans ?_
    rw [add_div]
    apply add_le_add le_rfl
    have h₁ : width s R ≤ 1 := (width_le s hR).trans (s.radius_le.trans (by norm_num))
    rw [le_div_iff₀ (by positivity : 0 < (width s R)^2*ε^4),one_mul]
    exact (mul_le_mul (pow_le_one₀ ha.le h₁) (pow_le_one₀ hε.le (by linarith))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  have hn' : (n : ℝ) ≤ (↑(cuts ε - 1) : ℝ) * spacing s ε R := by exact_mod_cast hn
  refine hn'.trans ((mul_le_mul hc hd (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
  unfold width lengthConstant
  have hs := s.radius_pos
  field_simp

end Block

end Mbl.Counting
