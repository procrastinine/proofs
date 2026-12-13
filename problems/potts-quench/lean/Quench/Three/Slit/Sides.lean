module

public import Quench.Three.Slit.Internal

/-!
# Exact boundary readings on the four sides of the square

After summing adjacent endpoint coefficients on each side, the corner
corrections cancel. On the right the change of coefficient at height
zero contributes exactly the endpoint term of the interior sum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit.Chart

open FK

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Grid V} {n : ℤ} (S : Chart G n)

theorem north_eq (i : ℤ) :
    S.north i = -b*S.prob i n + a*S.prob (i+1) n := by
  have h : i = n ∨ n = n ∨ n = -n-1 ∨ (0 ≤ i ∧ n = 0) := Or.inr (Or.inl rfl)
  have h₁ : offset n = 1 := by simp [offset,S.pos.le]
  rw [north, S.ordinary_observation h _ A_zero, S.ordinary_observation h _ B_zero,
    h₁,A_minus,B_minus]

theorem south_eq (i : ℤ) :
    S.south i = -b*S.prob i (-n) + a*S.prob (i+1) (-n) := by
  have h : i = n ∨ -n-1 = n ∨ -n-1 = -n-1 ∨ (0 ≤ i ∧ -n-1 = 0) :=
    Or.inr (Or.inr (Or.inl rfl))
  have h₁ : offset (-n-1) = 0 := by
    have := S.pos
    simp [offset]
    omega
  rw [south, S.ordinary_observation h _ C_zero, S.ordinary_observation h _ D_zero,
    h₁,neg_zero,C_at,D_at]

theorem west_eq {j : ℤ} (hj : j ∈ J n) :
    S.west j = a*S.prob (-n) j + a*S.prob (-n) (j+1) := by
  rw [west, S.left_observation _ B_zero (J_start hj), S.left_observation _ D_zero (J_end hj)]
  simp [upperMask]

theorem east_eq (j : ℤ) :
    S.east j = a*S.prob n j +
    (if j < 0 then -b * (S.prob n (j+1)-S.prob n j) else 0) +
    (if 0 ≤ j then S.prob n (j+1)-S.prob n j else 0) := by
  have h : n = n ∨ j = n ∨ j = -n-1 ∨ (0 ≤ n ∧ j = 0) := Or.inl rfl
  rw [east, S.ordinary_observation h _ A_zero, S.ordinary_observation h _ C_zero]
  rcases lt_or_ge j 0 with hj|hj
  · simp [offset,hj,not_le.mpr hj,a,b]
    ring
  simp [offset,hj,not_lt.mpr hj,a,b]
  ring

theorem horizontal_sides :
    (∑ i ∈ J n, (S.north i + S.south i)) =
      -(b-a) * ((∑ i ∈ I n, S.prob i n) + ∑ i ∈ I n, S.prob i (-n)) +
      b * (S.prob n n + S.prob n (-n)) - a * (S.prob (-n) n + S.prob (-n) (-n)) := by
  have h (j : ℤ) :
      (∑ i ∈ J n, (-b*S.prob i j + a*S.prob (i+1) j)) =
        -(b-a) * (∑ i ∈ I n, S.prob i j) + b*S.prob n j - a*S.prob (-n) j := by
    have hn : -n ≤ n := by have := S.pos; omega
    rw [sum_add_distrib,← mul_sum,← mul_sum,J,I]
    have h₁ := interval_left hn (fun i => S.prob i j)
    have h₂ := interval_right hn (fun i => S.prob i j)
    linear_combination a*h₁*(-1) + b*h₂
  simp only [S.north_eq,S.south_eq]
  rw [sum_add_distrib,h,h]
  ring

theorem west_sum : (∑ j ∈ J n, S.west j) =
    2*a * (∑ j ∈ I n, S.prob (-n) j) - a * (S.prob (-n) n + S.prob (-n) (-n)) := by
  have hn : -n ≤ n := by have := S.pos; omega
  rw [sum_congr rfl (fun j hj => S.west_eq hj),sum_add_distrib,← mul_sum,← mul_sum,I,J]
  have h₁ := interval_left hn (S.prob (-n))
  have h₂ := interval_right hn (S.prob (-n))
  linear_combination -a*h₁ - a*h₂

theorem east_sum : (∑ j ∈ J n, S.east j) =
    a * (∑ j ∈ I n, S.prob n j) + b * (S.prob n n + S.prob n (-n)) - R*S.prob n 0 := by
  have hp := S.pos
  have hn : -n ≤ n := by omega
  have h₁ : (J n).filter (fun i => i < 0) = Ico (-n) 0 := by ext; simp; omega
  have h₂ : (J n).filter (fun i => 0 ≤ i) = Ico 0 n := by ext; simp; omega
  simp only [S.east_eq, sum_add_distrib, ← sum_filter, h₁,h₂, ← mul_sum]
  rw [telescope (show -n ≤ 0 by omega) (S.prob n), telescope hp.le (S.prob n),
    I,interval_right hn,J,a,b]
  ring

theorem weighted_sides :
    (b-a) * ((∑ i ∈ I n, S.prob i n) + ∑ i ∈ I n, S.prob i (-n)) +
      2*a * (∑ j ∈ I n, S.prob (-n) j) + a * (∑ j ∈ I n, S.prob n j) = R := by
  have h := S.net_external
  rw [S.net_internal, S.horizontal_sides, sum_add_distrib, S.east_sum, S.west_sum] at h
  linarith

end Quench.Potts.Three.Slit.Chart
