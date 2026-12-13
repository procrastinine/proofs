module

public import Monitored.Decisive

/-!
# A swap and an independent replacement on two fair bits
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

def swap (p : ℝ) : Table Pair :=
  Matrix.of fun a b => (if a = b then (1-p)/4 else 0) + if a.swap = b then p/4 else 0

def refresh (p : ℝ) : Table Pair :=
  Matrix.of fun a b => (if a = b then (1-p)/4 else 0) + p/16

def Safe (M : Table Pair) := Joint M ∧ Floor M (1/8)

variable {p : ℝ}

theorem floor_pos {X : Type*} [DecidableEq X] {M : Table X} {d : ℝ}
    (h : Floor M d) (hd : 0 ≤ d) : M.PosSemidef := by
  have he := Matrix.PosSemidef.add h (Matrix.PosSemidef.one.smul hd)
  simpa using he

theorem swap_safe (hp : 0 ≤ p) (hq : p ≤ 1/4) : Safe (swap p) := by
  have hf : Floor (swap p) (1/8) := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · apply IsHermitian.ext
      intro a b
      have h : b.swap = a ↔ a.swap = b := by
        constructor <;> intro h <;> simp [← h]
      simp [swap, Matrix.one_apply, h, eq_comm (a := b) (b := a)]
    · intro x
      have h₁ : 0 ≤ (1/8:ℝ)-p/2 := by linarith
      have h := mul_nonneg h₁ (add_nonneg (sq_nonneg (x (true,false))) (sq_nonneg (x (false,true))))
      have h' := mul_nonneg hp (sq_nonneg (x (true,false)+x (false,true)))
      norm_num [star_trivial,mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,
        swap,one_apply]
      linarith only [h,h',sq_nonneg (x (true,true)),sq_nonneg (x (false,false))]
  refine ⟨⟨fun x y => ?_,?_,floor_pos hf (by norm_num)⟩,hf⟩
  · simp only [swap, of_apply]
    have : 0 ≤ 1-p := by linarith
    split_ifs <;> positivity
  · simp [swap,sum_add_distrib,Pair]; ring

theorem refresh_safe (hp : 0 ≤ p) (hq : p ≤ 1/4) : Safe (refresh p) := by
  have hf : Floor (refresh p) (1/8) := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · apply IsHermitian.ext
      intro a b
      simp [refresh,Matrix.one_apply,eq_comm]
    · intro x
      have h₁ : 0 ≤ (1/8:ℝ)-p/4 := by linarith
      have h := mul_nonneg h₁ (add_nonneg
        (add_nonneg (sq_nonneg (x (true,false))) (sq_nonneg (x (false,true))))
        (add_nonneg (sq_nonneg (x (true,true))) (sq_nonneg (x (false,false)))))
      have h' := mul_nonneg hp (sq_nonneg
        (x (true,false)+x (false,true)+x (false,false)+x (true,true)))
      norm_num [star_trivial,mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,
        refresh,one_apply]
      linarith only [h,h']
  refine ⟨⟨fun x y => ?_,?_,floor_pos hf (by norm_num)⟩,hf⟩
  · simp only [refresh, of_apply]
    have : 0 ≤ 1-p := by linarith
    split_ifs <;> positivity
  · simp [refresh,sum_add_distrib, Pair]; ring

theorem swap_zero : swap 0 = refresh 0 := by ext; simp [swap, refresh]

end Monitored.Exclusion
