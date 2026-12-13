module

public import Quench.Potts.RingConcavity

/-!
# Thermodynamic limit from reflection inequalities

Suppose a cost on periodic rings of length n is concave in n, superadditive
at doubling and bounded above by a linear function. Then its density and
its increments tend to the same limit from opposite directions. This
gives bounds at every finite length and controls the discrete derivative
of the finite size correction. The argument applies both to ground-state
energy and to minus the logarithm of the partition function.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench

open Filter Topology

/-- Conditions on a cost as a function of the length of a ring. -/
structure RingCost where
  cost : ℕ → ℝ
  concave : ∀ n, 0 < n → cost n + cost (n+2) ≤ 2 * cost (n+1)
  double : ∀ n, 0 < n → 2 * cost n ≤ cost (n+n)
  bound : ∃ B : ℝ, ∀ n, 0 < n → cost n ≤ B * n

namespace RingCost

variable (F : RingCost) {n m : ℕ}

def density (n : ℕ) : ℝ := F.cost n / n

def increment (n : ℕ) : ℝ := F.cost (n+1) - F.cost n

def bulk : ℝ := ⨆ n : ℕ, F.density (n+1)

def defect (n : ℕ) : ℝ := n * F.bulk - F.cost n

theorem increment_le (h : 0 < n) (hnm : n ≤ m) : F.increment m ≤ F.increment n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans _ ih
    unfold increment
    linarith [F.concave k (lt_of_lt_of_le h hk)]

theorem chord (h : 0 < n) (m : ℕ) :
    F.cost (n+m) ≤ F.cost n + m * F.increment n := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep := F.increment_le h (Nat.le_add_right n k)
    unfold increment at *
    rw [← add_assoc, Nat.cast_succ]
    linarith

theorem increment_lower (h : 0 < n) : F.cost n ≤ n * F.increment n := by
  linarith [F.double n h, F.chord h n]

theorem density_mono : Monotone fun n => F.density (n+1) := by
  apply monotone_nat_of_le_succ
  intro n
  change F.density (n+1) ≤ F.density (n+1+1)
  have hs := F.increment_lower (Nat.succ_pos n)
  unfold density
  unfold increment at hs
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ]
  linarith

theorem density_bounded : BddAbove (Set.range fun n => F.density (n+1)) := by
  obtain ⟨B,hB⟩ := F.bound
  refine ⟨B,?_⟩
  rintro y ⟨n, rfl⟩
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n+1 : ℕ))).mpr (hB _ (Nat.succ_pos _))

theorem limit : Tendsto F.density atTop (𝓝 F.bulk) :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup F.density_mono F.density_bounded)

theorem upper (h : 0 < n) : F.cost n ≤ n * F.bulk := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (k+1 : ℕ))).mp (le_ciSup F.density_bounded k)

theorem lower (h : 0 < n) : F.bulk ≤ F.increment n := by
  refine le_of_tendsto F.limit ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have hpos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le h hm
  obtain ⟨k,rfl⟩ := exists_add_of_le hm
  rw [density, div_le_iff₀ hpos, Nat.cast_add]
  linarith [F.chord h k, F.increment_lower h]

theorem defect_nonneg (h : 0 < n) : 0 ≤ F.defect n := sub_nonneg.mpr (F.upper h)

theorem defect_le (h : 0 < n) (hnm : n ≤ m) : F.defect m ≤ F.defect n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans _ ih
    have hstep := F.lower (lt_of_lt_of_le h hk)
    unfold increment at hstep
    unfold defect
    rw [Nat.cast_succ]
    linarith

theorem speed_bound (h : 0 < n) (m : ℕ) :
    m * (F.increment (n+m) - F.bulk) ≤ F.defect n - F.defect (n+m) := by
  suffices F.cost n + m * F.increment (n+m) ≤ F.cost (n+m) by
    unfold defect
    rw [Nat.cast_add]
    linarith
  generalize he : F.increment (n+m) = b
  have aux (k : ℕ) (hk : k ≤ m) : F.cost n + k * b ≤ F.cost (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := F.increment_le (Nat.add_pos_left h k)
        (Nat.add_le_add_left (Nat.le_of_succ_le hk) n)
      rw [he] at hs
      unfold increment at hs
      rw [← add_assoc, Nat.cast_succ]
      linarith [ih (Nat.le_of_succ_le hk)]
  exact aux m le_rfl


theorem increment_limit : Tendsto F.increment atTop (𝓝 F.bulk) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hs : Tendsto (fun n : ℕ => F.bulk + F.defect 1 / n) atTop (𝓝 F.bulk) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := F.bulk)).add
        ((tendsto_const_nhds (x := F.defect 1)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun n => F.lower (Nat.succ_pos n)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), mul_comm, add_comm n]
  exact (F.speed_bound one_pos n).trans (sub_le_self _ (F.defect_nonneg (by omega)))

/-- A bounded Casimir amplitude gives a uniform inverse-square bound on
the excess cost of inserting one site. -/
theorem excess_bound {B : ℝ} (hB : ∀ n, 0 < n → n * F.defect n ≤ B)
    (hn : 2 ≤ n) : (n : ℝ)^2 * (F.increment n - F.bulk) ≤ 9 * B := by
  let m := n / 2
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : m+m ≤ n := by dsimp [m]; omega
  have h₁ : (n : ℝ) ≤ 3 * m := by exact_mod_cast (show n ≤ 3 * m by dsimp [m]; omega)
  have h₂ : (n : ℝ)^2 ≤ 9 * (m : ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg n) h₁ 2]
  have h₃ : (m : ℝ)^2 * (F.increment (m+m) - F.bulk) ≤ B := by
    rw [sq, mul_assoc]
    apply le_trans _ (hB m hm)
    exact mul_le_mul_of_nonneg_left ((F.speed_bound hm m).trans
      (sub_le_self _ (F.defect_nonneg (by omega)))) (Nat.cast_nonneg m)
  apply le_trans (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (F.lower (by omega))))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (sub_le_sub (F.increment_le (by omega) hmn) le_rfl) (sq_nonneg _)).trans h₃)
    (by norm_num)

end RingCost

end Quench
