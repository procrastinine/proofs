module

public import Quench.Potts.Torus.SpinPoint
public import Quench.Potts.Torus.SquareControl

/-!
# Uniform point bounds with explicit dependence on aspect ratio

Once a record exponent and a shortening exponent sum to at most
two, the two-spin bound costs an exponential in the inverse shorter
period. This dependence is kept uniform down to a single lattice
spacing.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m N : ℕ} {l u B c U γ ζ W K : ℝ} {P : Bulk l} {f : C → ℝ}

def correlation (P : Bulk l) (f : C → ℝ) {m n : ℕ} [NeZero m] [NeZero n]
    (i : Fin m) (p : Fin n) :=
  point (scale P) (bond l) f i p

def aspectCost (C : Type*) [Fintype C] := 2 + 2 * penalty C

def pointCost (u : ℝ) := 2 * (4 * (smoothing:ℝ))^u * exp 8

theorem pointCost_pos (u : ℝ) : 0 < pointCost u := by
  have := smoothing_pos
  unfold pointCost
  positivity

theorem factor_bound (C : Type*) [Fintype C] [Nonempty C]
    (hB : 0 < B) (hc : 0 < c) (hu : 0 ≤ u) (hu' : u ≤ 2) :
    pointFactor (4+B/c) u * exp (penalty C*B/(c/2)) ≤
      pointCost u * exp (aspectCost C*B/c) := by
  have ht : 0 < 4+B/c := by positivity
  have h : (4+B/c)^u ≤ exp (2*(4+B/c)) := by
    rw [Real.rpow_def_of_pos ht,Real.exp_le_exp]
    exact (mul_le_mul (le_trans (log_le_sub_one_of_pos ht) (by linarith : 4+B/c-1 ≤ 4+B/c))
      hu' hu ht.le).trans_eq (mul_comm _ _)
  rw [pointFactor,pointCost,mul_assoc,mul_assoc _ (exp 8)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add,aspectCost]
  congr 1
  ring

theorem aspect_ratio (hc : 0 < c) (hB : 0 < B) (low : c*N ≤ n) (high : (m:ℝ) ≤ B*N) :
    (m:ℝ) ≤ (4+B/c)*n := by
  refine high.trans ?_
  have hx := mul_le_mul_of_nonneg_left low (div_pos hB hc).le
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
    (Nat.cast_nonneg _))

variable [NeZero n] [NeZero m] (D : Calibrated C P)

include D

theorem Power.point (h : Power P f ζ W) (hw : 0 < W) (hz : 0 ≤ ζ)
    (hu : 0 ≤ ζ+γ) (hu' : ζ+γ ≤ 2)
    (hK : 0 < K) (hr : Sparse.Usable (meanSpin P f) γ K N) (hN : 0 < N)
    (hc : 0 < c) (hB : 0 < B) (low : c*N ≤ (↑(min n m):ℝ))
    (high : (↑(max n m):ℝ) ≤ B*N) (i : Fin m) (p : Fin n) :
    |correlation P f i p| ≤
      (pointCost (ζ+γ) * (W * B^ζ * max K (W * B^(ζ+γ)))) * exp (aspectCost C * B/c) *
        ((N:ℝ)/(max (span i) (span p)+1:ℕ))^(ζ+γ) * meanSpin P f N := by
  let Y := W * B^ζ * max K (W * B^(ζ+γ))
  have hy : 0 < Y := by
    have he := lt_of_lt_of_le hK (le_max_left K (W*B^(ζ+γ)))
    unfold Y
    positivity
  have hm := aspect_ratio hc hB (low.trans (Nat.cast_le.mpr (min_le_left _ _)))
    ((Nat.cast_le.mpr (le_max_right _ _)).trans high)
  have hn := aspect_ratio hc hB (low.trans (Nat.cast_le.mpr (min_le_right _ _)))
    ((Nat.cast_le.mpr (le_max_left _ _)).trans high)
  have hv := meanSpin_nonneg D f N
  let U := exp (penalty C * B / (c/2)) * Y * meanSpin P f N
  have hU : 0 ≤ U := by unfold U; positivity
  refine (point_bound D f i p (le_add_of_nonneg_right (by positivity)) hm hn hu hu' hU
    (N := N) ?_).trans ?_
  · intro a b hab hab' k hk hka hkb
    have h₁ : c/2 * N ≤ (↑(min a b):ℝ) := by
      have h₂ : (↑(min n m):ℝ) ≤ 2*(min a b:ℕ) := by exact_mod_cast hab
      linarith
    have h₂ := (Nat.cast_le.mpr hab').trans high
    rw [show U = exp (penalty C * B / (c/2)) * Y * meanSpin P f N from rfl,
      mul_right_comm _ (meanSpin _ _ _)]
    exact h.uniform D hw.le hz hu hr hN hk hka hkb (by positivity) h₁ h₂
  · let Z := ((N:ℝ)/(max (span i) (span p)+1:ℕ))^(ζ+γ)
    have hZ : 0 ≤ Z := by unfold Z; positivity
    have he := mul_le_mul_of_nonneg_right (factor_bound C hB hc hu hu')
      (mul_nonneg (mul_nonneg hy.le hv) hZ)
    unfold Y Z at he
    unfold U Y
    convert he using 1 <;> ring

theorem correlation_nonneg (hf : ∑ i, f i = 0) (i : Fin m) (p : Fin n) :
    0 ≤ correlation P f i p :=
  point_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) hf i p

end Quench.Potts.SpinTorus
