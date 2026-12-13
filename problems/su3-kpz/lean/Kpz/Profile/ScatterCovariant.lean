import Kpz.Profile.ScatterEvaluation

/-!
# Extending a polynomial identity from a cyclic vector

The entries of every polynomial in a matrix of generators transform
under the same commutator brackets. Their common kernel is therefore
stable under all entries. If it contains the distinguished cyclic
vector it is the entire space.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter

section Algebra

variable {d A : Type} [Fintype d] [DecidableEq d] [Ring A]
  {X Y Z : Matrix d d A}

lemma Brackets.one : Brackets X 1 := by
  intro i j k l
  by_cases h : i = l <;> by_cases g : k = j <;> simp [Matrix.one_apply, h, g]

lemma Brackets.sub (hy : Brackets X Y) (hz : Brackets X Z) : Brackets X (Y - Z) := by
  intro i j k l
  have h := congrArg₂ (· - ·) (hy i j k l) (hz i j k l)
  simp only [Matrix.sub_apply, mul_sub, sub_mul]
  split_ifs at * <;> exact (by abel : _ = _) |>.trans (h.trans (by abel))

lemma Brackets.smul [Algebra ℂ A] (c : ℂ) (hy : Brackets X Y) : Brackets X (c • Y) := by
  intro i j k l
  rw [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, hy]
  simp only [Matrix.smul_apply, smul_sub, smul_ite, smul_zero]

lemma Brackets.mul (hy : Brackets X Y) (hz : Brackets X Z) : Brackets X (Y * Z) := by
  intro i j k l
  have he (t : d) :
      X i j * (Y k t * Z t l) - Y k t * Z t l * X i j =
      ((if i = t then Y k j else 0) - (if k = j then Y i t else 0)) * Z t l +
      Y k t * ((if i = l then Z t j else 0) - (if t = j then Z i l else 0)) := by
    rw [← hy i j k t, ← hz i j t l]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, he]
  by_cases hk : k = j <;> by_cases hi : i = l <;>
    simp [hk, hi, sub_mul, mul_sub, ite_mul, mul_ite, sum_add_distrib, sum_sub_distrib]
  abel

end Algebra

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {ξ : ι → ℂ}

def jointKernel (Y : Matrix d d (Matrix ι ι ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ i j, Y i j *ᵥ v = 0}
  zero_mem' i j := mulVec_zero _
  add_mem' := by
    intro v w hv hw i j
    rw [mulVec_add, hv i j, hw i j, zero_add]
  smul_mem' := by
    intro c v hv i j
    rw [mulVec_smul, hv i j, smul_zero]

lemma Brackets.stable_kernel (h : Brackets X Y) : Stable (jointKernel Y) X := by
  intro i j v hv k l
  change ∀ i j, Y i j *ᵥ v = 0 at hv
  have he := congrArg (fun A => (A : Matrix ι ι ℂ) *ᵥ v) (h i j k l)
  rw [sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero] at he
  split_ifs at he <;> simpa only [hv, zero_mulVec, sub_zero, zero_sub, neg_eq_zero] using he

lemma Cyclic.vanish (h : Cyclic X ξ) (hy : Brackets X Y)
    (hξ : ∀ i j, Y i j *ᵥ ξ = 0) : Y = 0 := by
  apply Matrix.ext
  intro i j
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [Matrix.zero_apply, zero_mulVec]
  exact h (jointKernel Y) hξ hy.stable_kernel (Pi.single k 1) i j

end Kpz.Profile.Scatter
