import Kpz.ThermalTransport.Charge
import Kpz.ThermalTransport.Equilibrium

/-!
# Microscopic displacements relative to a cell

For each possible origin within a cell, a displacement determines
both the translated cell number and a new origin. Keeping all origins
will give a unitary translation by a single physical site.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {m : ℕ} [NeZero m]

namespace Offset

def slot (i : Fin m) (x : ℤ) : Fin m := ⟨(((i.val:ℤ) + x) % m).toNat,by
  have hm : (0:ℤ) < m := by exact_mod_cast NeZero.pos m
  have := Int.emod_lt_of_pos ((i.val:ℤ)+x) hm
  omega⟩

def carry (i : Fin m) (x : ℤ) := ((i.val:ℤ) + x) / m

lemma balance (i : Fin m) (x : ℤ) :
    ((slot i x).val:ℤ) + m * carry i x = i.val + x := by
  have hm : (0:ℤ) < m := by exact_mod_cast NeZero.pos m
  simp only [slot,Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]
  exact ((Int.ediv_emod_unique hm).mp ⟨rfl,rfl⟩).1

lemma unique (i : Fin m) (x k : ℤ) (j : Fin m)
    (he : (j.val:ℤ) + m*k = i.val + x) : carry i x = k ∧ slot i x = j := by
  have hm : (0:ℤ) < m := by exact_mod_cast NeZero.pos m
  obtain ⟨hq,hr⟩ := (Int.ediv_emod_unique hm).mpr ⟨he,by omega,by omega⟩
  refine ⟨hq,Fin.ext ?_⟩
  simp only [slot,hr,Int.toNat_natCast]

lemma origin (i : Fin m) : carry i 0 = 0 ∧ slot i 0 = i :=
  unique i 0 0 i (by ring)

lemma compose (i : Fin m) (x y : ℤ) :
    carry i (x+y) = carry i x + carry (slot i x) y ∧
      slot i (x+y) = slot (slot i x) y := by
  apply unique
  rw [mul_add,add_comm ((m:ℤ)*_),← add_assoc,balance]
  linear_combination balance i x

def perm (m : ℕ) [NeZero m] (x : ℤ) : Equiv.Perm (Fin m) where
  toFun i := slot i x
  invFun i := slot i (-x)
  left_inv i := by dsimp only; rw [← (compose i x (-x)).2,add_neg_cancel,(origin i).2]
  right_inv i := by dsimp only; rw [← (compose i (-x) x).2,neg_add_cancel,(origin i).2]

def travel (i : Fin m) : ℤ ≃ Fin m × ℤ where
  toFun x := (slot i x,carry i x)
  invFun p := (p.1.val:ℤ) + m*p.2 - i.val
  left_inv x := by dsimp only; rw [balance]; omega
  right_inv := by
    rintro ⟨j,k⟩
    obtain ⟨e,f⟩ := unique i ((j.val:ℤ) + m*k - i.val) k j (by ring)
    exact Prod.ext f e

lemma previous (i : Fin m) (hi : 0 < i.val) :
    carry i (-1) = 0 ∧ slot i (-1) = ⟨i.val-1,by omega⟩ :=
  unique _ _ _ _ (by simp only [mul_zero,add_zero]; omega)

def last (m : ℕ) [NeZero m] : Fin m := ⟨m-1,by have := NeZero.pos m; omega⟩

lemma previous_zero (m : ℕ) [NeZero m] :
    carry (0 : Fin m) (-1) = -1 ∧ slot (0 : Fin m) (-1) = last m := by
  apply unique
  have := NeZero.pos m
  simp only [last,Fin.val_zero,Nat.cast_zero,mul_neg_one]
  omega

lemma geometry (i : Fin m) (p : Fin m × ℤ) :
    1 + (((travel i).symm p : ℤ) : ℝ)^2 ≤ (1+2*(m:ℝ)^2)*(1+(p.2:ℝ)^2) := by
  have h₁ : (p.1.val:ℝ) ≤ m := by exact_mod_cast p.1.isLt.le
  have h₂ : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
  have hi : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  have hj : (0:ℝ) ≤ p.1.val := Nat.cast_nonneg _
  have ha : ((p.1.val:ℝ) - i.val)^2 ≤ (m:ℝ)^2 := by
    rw [sq_le_sq,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),abs_le]
    constructor <;> linarith
  change 1 + (((p.1.val:ℤ) + m*p.2 - i.val:ℤ):ℝ)^2 ≤ _
  push_cast
  nlinarith [sq_nonneg ((p.1.val:ℝ) - i.val - m*p.2),sq_nonneg (p.2:ℝ)]

end Offset
end Kpz.ThermalTransport.Equilibrium
