import Kpz.Graded.EnergyTrace

/-!
# Reversing the grading

Conjugating every other site by the parity matrix changes each bond
into the negative of the bond with both parities reversed. It leaves
each charge that preserves the two blocks unchanged.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd]

abbrev opposite (a : Fin d) : Prop := ¬odd a

private def factor (i : ℕ) (a : Fin d) : ℂ := if Even i then sg odd a a else 1

private lemma factor_sq (i : ℕ) (a : Fin d) :
    factor odd i a * factor odd i a = 1 := by
  unfold factor
  split <;> simp [sg_sq]

private lemma adjacent (i : ℕ) (a b : Fin d) :
    sg odd a b * ((factor odd i a * factor odd i b) *
      (factor odd (i+1) b * factor odd (i+1) a)) = -sg (opposite odd) a b := by
  by_cases ha : odd a <;> by_cases hb : odd b <;> by_cases hi : Even i <;>
    norm_num [sg, factor, opposite, ha, hb, Nat.even_add_one, hi]

/-- The parity rotation on alternate sites, numbered from the left of the frame. -/
def stagger (L : ℕ) := tpv fun i : Fin L => diagonal (factor odd i)

theorem stagger_star (L : ℕ) : (stagger odd L)ᴴ = stagger odd L := by
  rw [stagger, tpv_conjTranspose]
  congr 1
  funext i
  ext a b
  by_cases h : a = b
  · subst b; by_cases ha : odd a <;> by_cases hi : Even (i : ℕ) <;> simp [factor, sg, ha, hi]
  · simp [h, Ne.symm h]

theorem stagger_sq (L : ℕ) : stagger odd L * stagger odd L = 1 := by
  rw [stagger, tpv_mul, ← tpv_one]
  congr 1
  funext i
  rw [diagonal_mul_diagonal]
  simp only [factor_sq, diagonal_one]

lemma stagger_mul {L : ℕ} (A B : Matrix (Cfg d L) (Cfg d L) ℂ) :
    stagger odd L * (A*B) * stagger odd L =
      (stagger odd L * A * stagger odd L) * (stagger odd L * B * stagger odd L) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stagger odd L) (stagger odd L), stagger_sq, Matrix.one_mul]

private lemma stagger_loc {L : ℕ} (i : Fin L) (q : Matrix (Fin d) (Fin d) ℂ) :
    stagger odd L * loc i q * stagger odd L =
      loc i (diagonal (factor odd i) * q * diagonal (factor odd i)) := by
  rw [stagger, ← tpv_update_one, tpv_mul, tpv_mul, ← tpv_update_one]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h, mul_one, diagonal_mul_diagonal]
    simp only [factor_sq, diagonal_one]

variable {odd}

theorem stagger_charge {L : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} (hq : Block odd q) (i : Fin L) :
    stagger odd L * loc i q * stagger odd L = loc i q := by
  rw [stagger_loc]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases h : q a b = 0
  · simp [h]
  have he : factor odd i a = factor odd i b := by simp [factor, sg, hq a b h]
  rw [he, mul_comm _ (q a b), mul_assoc, factor_sq, mul_one]

variable (odd)

private lemma stagger_unit {L : ℕ} (i : Fin L) (a b : Fin d) :
    stagger odd L * loc i (eu a b) * stagger odd L =
      (factor odd i a * factor odd i b) • loc i (eu a b) := by
  rw [stagger_loc, ← loc_smul]
  congr 1
  ext x y
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, eu_apply]
  split_ifs with h
  · rw [h.1,h.2]; simp
  · simp

variable [NeZero d]

lemma stagger_bond {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) :
    stagger odd L * padL d b L o 2 (bond odd).h * stagger odd L =
      -padL d b L o 2 (bond (opposite odd)).h := by
  rw [swap_expansion, swap_expansion]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    mul_smul_comm, smul_mul_assoc, padL_tp2 hL]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [stagger_mul, stagger_unit, stagger_unit, smul_mul_smul_comm, smul_smul,
    adjacent, neg_smul]

theorem stagger_HZ (b : ℤ) (L : ℕ) :
    stagger odd L * (bond odd).HZ b L * stagger odd L = -(bond (opposite odd)).HZ b L := by
  rw [Bond.HZ, Bond.HZ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold Bond.bondF
  split
  · exact stagger_bond odd (by omega) b
  · simp

end Kpz.Graded
