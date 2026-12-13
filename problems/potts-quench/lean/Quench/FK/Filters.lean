module

public import Quench.FK.Signs

/-!
# Positive sums of exchange and negative transverse measurements

An additive scalar contribution does not affect a connected trace.
The sign from the two-wire determinant is therefore stable under
centering and taking positive linear combinations, including filters
with unequal weights on different pairs and sites.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix

variable {J C X : Type*}

section

variable [Fintype X] [DecidableEq X] (L R A B D : Matrix X X ℝ) (s : ℝ)

theorem fluctuation_add_left :
    fluctuation L R (A + D) B = fluctuation L R A B + fluctuation L R D B := by
  simp only [fluctuation, bracket, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

theorem fluctuation_add_right :
    fluctuation L R A (B + D) = fluctuation L R A B + fluctuation L R A D := by
  simp only [fluctuation, bracket, Matrix.mul_add, Matrix.trace_add]
  ring

theorem fluctuation_smul_left :
    fluctuation L R (s • A) B = s * fluctuation L R A B := by
  simp only [fluctuation, bracket, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem fluctuation_smul_right :
    fluctuation L R A (s • B) = s * fluctuation L R A B := by
  simp only [fluctuation, bracket, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem fluctuation_one_left : fluctuation L R 1 B = 0 := by
  rw [fluctuation, mul_comm, sub_self]

theorem fluctuation_one_right : fluctuation L R A 1 = 0 := sub_self _

theorem covariance_sub_left :
    covariance L R (A - D) B = covariance L R A B - covariance L R D B := by
  simp only [covariance, sub_eq_add_neg, ← neg_one_smul ℝ D, fluctuation_add_left,
    fluctuation_smul_left, neg_one_mul, add_div, neg_div]

theorem covariance_sub_right :
    covariance L R A (B - D) = covariance L R A B - covariance L R A D := by
  simp only [covariance, sub_eq_add_neg, ← neg_one_smul ℝ D, fluctuation_add_right,
    fluctuation_smul_right, neg_one_mul, add_div, neg_div]

theorem covariance_neg_left : covariance L R (-A) B = -covariance L R A B := by
  rw [covariance, ← neg_one_smul ℝ A, fluctuation_smul_left, neg_one_mul, neg_div, covariance]

theorem covariance_neg_right : covariance L R A (-B) = -covariance L R A B := by
  rw [covariance, ← neg_one_smul ℝ B, fluctuation_smul_right, neg_one_mul, neg_div, covariance]

end

variable [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

/-- A positively oriented measurement, up to an arbitrary scalar shift. -/
inductive Oriented : Matrix (J → C) (J → C) ℝ → Prop
  | scalar (s : ℝ) : Oriented (s • (1 : Matrix (J → C) (J → C) ℝ))
  | probe (F : Probe J) : Oriented (F.matrix C)
  | add {A B} : Oriented A → Oriented B → Oriented (A+B)
  | smul {A} {s : ℝ} : 0 ≤ s → Oriented A → Oriented (s • A)

namespace Oriented

variable {A B L R : Matrix (J → C) (J → C) ℝ}

theorem zero : Oriented (0 : Matrix (J → C) (J → C) ℝ) := by
  simpa using (scalar (C := C) (J := J) 0)

theorem sum {ι : Type*} (S : Finset ι) (F : ι → Matrix (J → C) (J → C) ℝ)
    (h : ∀ i ∈ S, Oriented (F i)) : Oriented (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero (C := C) (J := J))
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem center (h : Oriented A) (s : ℝ) : Oriented (A - s • (1 : Matrix (J → C) (J → C) ℝ)) := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact h.add (scalar _)

theorem exchange (p : J × J) : Oriented (spatial C p) := probe (.exchange p)

theorem opposite (j : J) : Oriented (-transverse C j) := probe (.field j)

theorem fluctuation_nonneg (h : ∀ F G : Probe J, 0 ≤ fluctuation L R (F.matrix C) (G.matrix C))
    (hA : Oriented A) (hB : Oriented B) : 0 ≤ fluctuation L R A B := by
  induction hA with
  | scalar => rw [fluctuation_smul_left, fluctuation_one_left, mul_zero]
  | probe F =>
    induction hB with
    | scalar => rw [fluctuation_smul_right, fluctuation_one_right, mul_zero]
    | probe G => exact h F G
    | add _ _ ih ih' => rw [fluctuation_add_right]; exact add_nonneg ih ih'
    | smul hs _ ih => rw [fluctuation_smul_right]; exact mul_nonneg hs ih
  | add _ _ ih ih' => rw [fluctuation_add_left]; exact add_nonneg ih ih'
  | smul hs _ ih => rw [fluctuation_smul_left]; exact mul_nonneg hs ih

theorem covariance_nonneg (h : ∀ F G : Probe J, 0 ≤ fluctuation L R (F.matrix C) (G.matrix C))
    (hA : Oriented A) (hB : Oriented B) : 0 ≤ covariance L R A B :=
  div_nonneg (fluctuation_nonneg h hA hB) (sq_nonneg _)

end Oriented

end Quench.FK
