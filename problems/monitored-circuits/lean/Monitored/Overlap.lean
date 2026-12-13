module

public import Monitored.Forgetting

/-!
# An information bound from pairs of transition laws
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

namespace Mixing

variable {U V W : View} {δ ε : ℝ}

/-- The overlap may depend on both starting states. No minorant uniform
over all pairs is assumed. -/
structure Overlap (T : Step U V) (δ ε : ℝ) where
  bad : U.X → ℝ
  bad_nonneg (x) : 0 ≤ bad x
  cost : ∑ x, U.p x * bad x ≤ ε
  common : U.X → U.X → V.X → ℝ
  nonneg (x y z) : 0 ≤ common x y z
  left (x y z) : common x y z ≤ T.K x z
  right (x y z) : common x y z ≤ T.K y z
  mass (x y) : δ * (1 - bad x - bad y) ≤ ∑ z, common x y z

namespace Overlap

variable {T : Step U V} (O : Overlap T δ ε)

theorem pair (hδ : 0 ≤ δ) (x y : U.X) :
    δ * (U.v x - U.v y)^2 ≤
    2 * T.lost x + δ * O.bad x + (2 * T.lost y + δ * O.bad y) := by
  let d := (U.v x - U.v y)^2
  let m := ∑ z, O.common x y z
  have har : δ * d ≤ m * d + δ * O.bad x + δ * O.bad y := by
    have h2 := O.mass x y
    change δ * (1 - O.bad x - O.bad y) ≤ m at h2
    by_cases hh : δ ≤ m
    · have hn := mul_le_mul_of_nonneg_right hh (show 0 ≤ d from sq_nonneg _)
      linarith only [hn, mul_nonneg hδ (O.bad_nonneg x), mul_nonneg hδ (O.bad_nonneg y)]
    · have hd := mul_le_mul_of_nonneg_left (show d ≤ 1 from U.diff x y)
          (sub_nonneg.mpr (le_of_not_ge hh))
      linarith
  have hc : m * d ≤ 2 * T.lost x + 2 * T.lost y := by
    unfold m Step.lost
    rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have h : d ≤ 2 * (U.v x - V.v z)^2 + 2 * (U.v y - V.v z)^2 := by
      dsimp [d]
      linarith only [sq_nonneg (U.v x + U.v y - 2 * V.v z)]
    have h1 := mul_le_mul_of_nonneg_left h (O.nonneg x y z)
    have h2 := mul_le_mul_of_nonneg_right (O.left x y z) (sq_nonneg (U.v x - V.v z))
    have h3 := mul_le_mul_of_nonneg_right (O.right x y z) (sq_nonneg (U.v y - V.v z))
    linarith
  unfold d at har hc
  linarith

private theorem add (f : U.X → ℝ) :
    (∑ x, ∑ y, U.p x * U.p y * (f x + f y)) =
     2 * ∑ x, U.p x * f x := by
  have h (x) : (∑ y, U.p x * U.p y * (f x + f y)) =
      U.p x * f x + U.p x * ∑ y, U.p y * f y := by
    simp only [mul_add,sum_add_distrib,← sum_mul,← mul_sum,U.mass,mul_one]
    simp only [mul_assoc,← mul_sum]
  simp only [h,sum_add_distrib,← sum_mul,U.mass,one_mul,two_mul]

include O in
theorem drop (hδ : 0 ≤ δ) :
    δ * U.dispersion ≤ 4 * (U.second - V.second) + 2 * δ * ε := by
  let f (x : U.X) := 2 * T.lost x + δ * O.bad x
  have h : δ * U.dispersion ≤ ∑ x, ∑ y, U.p x * U.p y * (f x + f y) := by
    unfold View.dispersion
    simp only [mul_sum]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    rw [mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (O.pair hδ x y) (mul_nonneg (U.nonneg x) (U.nonneg y))
  rw [add f] at h
  have hf : (∑ x, U.p x * f x) =
      2 * (U.second - V.second) + δ * ∑ x, U.p x * O.bad x := by
    rw [← T.loss, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [f]; ring
  rw [hf] at h
  linarith only [h,mul_le_mul_of_nonneg_left O.cost hδ]

end Overlap

/-- Count the steps with a given overlap bound, allowing any final
transition to the observation radius. -/
inductive Chain (δ ε : ℝ) : ℕ → View → View → Prop
  | last {U V : View} (T : Step U V) : Chain δ ε 0 U V
  | more {U V W : View} {n : ℕ} (T : Step U V) (O : Overlap T δ ε)
      (C : Chain δ ε n V W) : Chain δ ε (n+1) U W

namespace Chain

variable {n : ℕ} (C : Chain δ ε n U V)

include C

theorem contracts : V.dispersion ≤ U.dispersion := by
  induction C with
  | last T => exact T.contracts
  | more T _ _ ih => exact ih.trans T.contracts

/-- Dissipation estimate, including the cost of all exceptional states. -/
theorem energy (hδ : 0 ≤ δ) :
    n * δ * V.dispersion ≤ 4 * (U.second - V.second) + 2 * n * δ * ε := by
  induction C with
  | @last U V T =>
    have h : 0 ≤ U.second - V.second := T.loss ▸
      sum_nonneg (s := univ) fun x _ => mul_nonneg (U.nonneg x) (T.lost_nonneg x)
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h
  | @more U V W n T O C ih =>
    have h := (mul_le_mul_of_nonneg_left (C.contracts.trans T.contracts) hδ).trans (O.drop hδ)
    push_cast
    linarith only [ih,h]

theorem bound (hδ : 0 ≤ δ) : n * δ * (V.dispersion - 2 * ε) ≤ 4 := by
  linarith only [C.energy hδ,U.second_le,V.second_nonneg]

end Chain

end Mixing

end Monitored.Clock
