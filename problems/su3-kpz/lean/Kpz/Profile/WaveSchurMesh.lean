module

public import Kpz.Profile.WaveSchurLaw

/-!
# Discrete Painlevé II on the scale of the turning point
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis


/-- The spacing and side length are related by L h³ = 1. -/
structure Mesh where
  h : ℝ
  L : ℝ
  pos : 0 < h
  small : h ≤ 1/64
  balance : L * h^3 = 1

namespace Mesh

variable (A : Mesh)

lemma length_pos : 0 < A.L := by
  have hb : 0 < A.L * A.h^3 := A.balance.symm ▸ zero_lt_one
  exact pos_of_mul_pos_left hb (pow_nonneg A.pos.le _)

def s (i : ℕ) := A.h * ((i:ℝ) - 2*A.L)

def q (i : ℕ) := coeff A.L i / A.h

def v (i : ℕ) := (A.q (i+1) - A.q i) / A.h

lemma step (i : ℕ) : A.s (i+1) = A.s i + A.h := by
  simp only [s,Nat.cast_add, Nat.cast_one]; ring

lemma step_add (i j : ℕ) : A.s (i+j) = A.s i + j*A.h := by
  simp only [s,Nat.cast_add]; ring

lemma s_zero : A.s 0 = -2 / A.h^2 := by
  have hh := A.pos
  rw [s, Nat.cast_zero, eq_div_iff (by positivity)]
  linear_combination -2 * A.balance

lemma increases : StrictMono A.s := by
  refine strictMono_nat_of_lt_succ (fun i => ?_)
  rw [step]
  exact lt_add_of_pos_right _ A.pos

lemma goes_right : Tendsto A.s atTop atTop := by
  refine Tendsto.const_mul_atTop A.pos (tendsto_atTop.2 (fun c => ?_))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c+2*A.L))]
    with i hi
  exact le_sub_iff_add_le.mpr hi

@[simp] lemma coefficient (i : ℕ) : A.h * A.q i = coeff A.L i :=
  mul_div_cancel₀ _ A.pos.ne'

lemma positive (i : ℕ) : 0 < A.q i := div_pos (Picard.flow.positive A.length_pos i) A.pos

lemma decreases : StrictAnti A.q := fun _ _ ij =>
  div_lt_div_of_pos_right (Picard.flow.decreasing A.length_pos ij) A.pos

lemma boundary : A.q 0 = 1 / A.h := by
  rw [q,coeff,Picard.flow.boundary A.L A.length_pos.le]

lemma gap {i : ℕ} (hi : 0 < i) : 0 < 1 - (A.h * A.q i)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [coefficient]
  exact (exp_pos _).trans_le (Picard.flow.gap A.length_pos.le k)

lemma step_q (i : ℕ) : A.q (i+1) = A.q i + A.h * A.v i := by
  rw [v,mul_div_cancel₀ _ A.pos.ne']
  ring

lemma nonpos (i : ℕ) : A.v i ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (A.decreases (Nat.lt_succ_self _)).le) A.pos.le

/-- The exact rescaled difference equation. At the left endpoint the
two sides both vanish, with no boundary convention on a fictitious site. -/
theorem recurrence (i : ℕ) :
    (A.q (i-1) + A.q (i+1) - 2*A.q i) * (1 - (A.h * A.q i)^2) =
      A.h^2 * A.q i * (A.s i + 2*(A.q i)^2) := by
  have he : i * (A.h*A.q i) =
      A.L * (1 - (A.h*A.q i)^2) * (A.h*A.q (i-1) + A.h*A.q (i+1)) := by
    simp only [coefficient,coeff]
    exact Picard.flow.painleve A.length_pos.le i
  rw [s]
  linear_combination -A.h^2 * he -
    ((A.q (i-1) + A.q (i+1)) * (1 - (A.h*A.q i)^2) - 2*A.q i) * A.balance

theorem step_v (i : ℕ) :
    A.v (i+1) = A.v i + A.h * (A.s (i+1)*A.q (i+1) + 2*A.q (i+1)^3) /
      (1 - (A.h*A.q (i+1))^2) := by
  have he := A.recurrence (i+1)
  rw [Nat.add_sub_cancel] at he
  have hh := A.pos
  have hg : 0 < 1 - (A.h*A.q (i+1))^2 := A.gap (Nat.succ_pos i)
  rw [← sub_eq_iff_eq_add',eq_div_iff hg.ne', v,v,← sub_div,div_mul_eq_mul_div,
    div_eq_iff hh.ne']
  linear_combination he

end Mesh

end Kpz.Profile.Schur

