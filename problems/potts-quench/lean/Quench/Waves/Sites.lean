module

public import Quench.Waves.Arrows

/-!
# Ordering the doubled ring and exchanging neighbouring bits
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}

def site (j : Fin n) (b : Bool) : Fin (2*n) :=
  ⟨2*j.val + b.toNat, by cases b <;> simp; omega⟩

def sites (n : ℕ) : Fin n × Bool ≃ Fin (2*n) := Equiv.ofBijective
  (fun p => site p.1 p.2) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [Nat.mul_comm]⟩
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp [site,Fin.ext_iff] at h ⊢ <;> omega)

@[simp] theorem sites_apply (j : Fin n) (b : Bool) : sites n (j,b) = site j b := rfl

@[simp] theorem site_eq_site {i j : Fin n} {b c : Bool} :
    site i b = site j c ↔ i=j ∧ b=c := by
  rw [← sites_apply,← sites_apply,(sites n).injective.eq_iff,Prod.mk.injEq]

theorem sites_cases {P : Fin (2*n) → Prop} (h : ∀ j b, P (site j b)) (k : Fin (2*n)) :
    P k := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (sites n).surjective k
  exact h i b

theorem site_sum {K : Type*} [AddCommMonoid K] (f : Fin (2*n) → K) :
    ∑ k, f k = ∑ j, (f (site j false) + f (site j true)) := by
  rw [← Equiv.sum_comp (sites n) f,Fintype.sum_prod_type]
  simp [add_comm]

theorem rotate_val (j : Fin n) :
    (finRotate n j).val = if j.val+1=n then 0 else j.val+1 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    rw [coe_finRotate]
    simp [Fin.ext_iff]

@[simp] theorem next_first (j : Fin n) : finRotate (2*n) (site j false) = site j true := by
  apply Fin.ext
  rw [rotate_val]
  simp [site]
  omega

@[simp] theorem next_second (j : Fin n) :
    finRotate (2*n) (site j true) = site (finRotate n j) false := by
  apply Fin.ext
  rw [rotate_val]
  change (if 2*j.val + 1 + 1 = 2*n then 0 else 2*j.val + 1 + 1) =
    2 * (finRotate n j).val + 0
  rw [rotate_val]
  split_ifs <;> omega

/-- The first bit at each Potts site precedes the second bit. -/
def bits (y : Arrows n) (k : Fin (2*n)) : Bit :=
  let p := (sites n).symm k
  if p.2 then y.2 p.1 else y.1 p.1

@[simp] theorem bits_first (y : Arrows n) (j : Fin n) : bits y (site j false) = y.1 j := by
  simp [bits,← sites_apply]

@[simp] theorem bits_second (y : Arrows n) (j : Fin n) : bits y (site j true) = y.2 j := by
  simp [bits,← sites_apply]

theorem bits_injective : Function.Injective (bits (n := n)) := by
  intro y z he
  exact Prod.ext (funext fun j => by simpa using congrFun he (site j false))
    (funext fun j => by simpa using congrFun he (site j true))

theorem sum_bits (y : Arrows n) :
    (∑ k, (bits y k).val) = number y.1 + number y.2 := by
  rw [site_sum]
  simp [number,sum_add_distrib]

private theorem change_ne {u v : Bit} (h : u ≠ v) : u+1 = v := by
  rw [bit_flip] at h
  rw [← h,← add_assoc,bit_twice,zero_add]

theorem bits_odd {y : Arrows n} {j : Fin n} (h : vertical y j = 0) (k : Fin (2*n)) :
    bits (odd y j) k = bits y (Equiv.swap (site j false) (site j true) k) := by
  apply sites_cases _ k
  intro i b
  have he := (vertical_zero y j).mp h
  cases b <;> by_cases hi : i=j <;>
    simp [Equiv.swap_apply_def,odd,change_apply,hi,change_ne he,change_ne he.symm]

theorem bits_even {y : Arrows n} {j : Fin n} (h : horizontal y j = 0) (k : Fin (2*n)) :
    bits (even y j) k = bits y (Equiv.swap (site (prev j) true) (site j false) k) := by
  apply sites_cases _ k
  intro i b
  have he := (horizontal_zero y j).mp h
  cases b
  · by_cases hi : i=j <;> simp [Equiv.swap_apply_def,even,change_apply,hi,change_ne he]
  by_cases hi : i=prev j <;> simp [Equiv.swap_apply_def,even,change_apply,hi,change_ne he.symm]

end Quench.Bethe
end
