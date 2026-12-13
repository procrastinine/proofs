module

public import Quench.Network.Seam
public import Mathlib.Tactic.FinCases

/-!
# Four Potts colours as two binary spins

The first sign is transformed by the two-point Fourier transform.
Leaving the second sign in the original basis makes the bonds
between adjacent pairs of arrows visible.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

abbrev Bit := ZMod 2
abbrev Colour := ZMod 4
abbrev Row (n : ℕ) := Fin n → Bit
abbrev Spin (n : ℕ) := Fin n → Colour
abbrev Arrows (n : ℕ) := Row n × Row n

def sign (u : Bit) : ℝ := if u = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := ite_eq_left rfl
@[simp] theorem sign_one : sign 1 = -1 := ite_eq_right one_ne_zero
theorem bit (u : Bit) : u = 0 ∨ u = 1 := by
  revert u
  decide

theorem sign_add (u v : Bit) : sign (u+v) = sign u * sign v := by
  rcases bit u with rfl|rfl <;> rcases bit v with rfl|rfl <;>
    simp [show (1:Bit)+1=0 by decide]
@[simp] theorem bit_twice (u : Bit) : u+u = 0 := by
  rcases bit u with rfl|rfl <;> decide

theorem bit_sub (u v : Bit) : u-v = u+v := by
  rw [sub_eq_add_neg,neg_eq_iff_add_eq_zero.mpr (bit_twice v)]

theorem bit_eq (u v : Bit) : u=v ↔ u+v=0 := by rw [← bit_sub,sub_eq_zero]
theorem bit_flip (u v : Bit) : u≠v ↔ u+v=1 := by
  rw [Ne,bit_eq]
  rcases bit (u+v) with h|h <;> simp [h]

/-- The upper and lower bit, in that order. -/
def high (a : Colour) : Bit := if a.val < 2 then 0 else 1
def low (a : Colour) : Bit := ↑(a.val % 2)
def pack (u v : Bit) : Colour := 2 * u.val + v.val

theorem unpack : ∀ a : Colour, pack (high a) (low a) = a := by
  decide
@[simp] theorem high_pack : ∀ u v : Bit, high (pack u v) = u := by
  decide
@[simp] theorem low_pack : ∀ u v : Bit, low (pack u v) = v := by
  decide
theorem high_eq : ∀ a b : Colour, (a=b ↔ high a=high b ∧ low a=low b) := by
  decide

def seam (s : Bit) := pack s 0

@[simp] theorem high_shift : ∀ (a : Colour) (s : Bit), high (a+seam s) = high a+s := by
  decide
@[simp] theorem low_shift : ∀ (a : Colour) (s : Bit), low (a+seam s) = low a := by
  decide
theorem character_eq (a b : Bit) :
    (if a=b then (4:ℝ) else 0) = 2 * (1+sign (a+b)) := by
  by_cases h : a=b
  · simp [h]; norm_num
  simp [h,(bit_flip a b).mp h]

variable {n : ℕ}

def fstRow (x : Spin n) : Row n := high ∘ x
def sndRow (x : Spin n) : Row n := low ∘ x
def join (u v : Row n) : Spin n := fun i => pack (u i) (v i)
@[simp] theorem fst_join (u v : Row n) : fstRow (join u v) = u :=
  funext fun _ => high_pack _ _
@[simp] theorem snd_join (u v : Row n) : sndRow (join u v) = v :=
  funext fun _ => low_pack _ _
@[simp] theorem join_rows (x : Spin n) : join (fstRow x) (sndRow x) = x :=
  funext fun _ => unpack _

/-- Bit addition at a single site. -/
def change (u : Row n) (j : Fin n) : Row n := u + Pi.single j 1

theorem change_apply (u : Row n) (j i : Fin n) :
    change u j i = u i + (if i=j then 1 else 0) := by
  simp [change,Pi.single_apply,eq_comm]

@[simp] theorem change_twice (u : Row n) (i : Fin n) : change (change u i) i = u := by
  simp only [change,add_assoc,← Pi.single_add,bit_twice,Pi.single_zero,add_zero]

def phase (u v : Row n) := sign (∑ i, u i * v i)

theorem phase_add (u v w : Row n) : phase (u+v) w = phase u w * phase v w := by
  simp [phase,add_mul,sum_add_distrib,sign_add]

theorem phase_symm (u v : Row n) : phase u v = phase v u := by
  simp only [phase,mul_comm]

theorem phase_change (u v : Row n) (j : Fin n) :
    phase (change u j) v = phase u v * sign (v j) := by
  rw [change,phase_add]
  simp [phase,Pi.single_apply]

@[simp] theorem phase_zero (u : Row n) : phase 0 u = 1 := by simp [phase]


theorem phase_change_right (u v : Row n) (j : Fin n) :
    phase u (change v j) = phase u v * sign (u j) := by
  rw [phase_symm, phase_change, phase_symm v u]

theorem phase_sum (u : Row n) :
    ∑ v : Row n, phase u v = if u = 0 then (Fintype.card (Row n):ℝ) else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hu := (bit (u j)).resolve_left hj
  let e : Equiv.Perm (Row n) :=
    ⟨fun v => change v j,fun v => change v j,fun v => change_twice v j,
      fun v => change_twice v j⟩
  have he := Equiv.sum_comp e (phase u)
  have hc (v) : phase u (e v) = -(phase u v) := by
    change phase u (change v j) = _
    simp [phase_change_right,hu]
  simp only [hc,sum_neg_distrib] at he
  linarith

theorem phase_orthogonal (u v : Row n) :
    ∑ w : Row n, phase u w * phase v w =
      if u = v then (Fintype.card (Row n):ℝ) else 0 := by
  simp only [← phase_add,phase_sum]
  have h : u+v=0 ↔ u=v := by
    constructor
    · intro he
      exact funext fun j => (bit_eq _ _).mpr (congrFun he j)
    · rintro rfl
      exact funext fun j => bit_twice (u j)
  simp [h]

theorem high_fourier (u : Bit) (g : Bit → ℝ) :
    (∑ a : Colour, sign (u * high a) * g (low a)) =
        if u=0 then 2 * (g 0 + g 1) else 0 := by
  rw [show (univ : Finset Colour) = {0,1,2,3} by decide]
  have h : high 0=0 ∧ high 1=0 ∧ high 2=1 ∧ high 3=1 ∧
      low 0=0 ∧ low 1=1 ∧ low 2=0 ∧ low 3=1 := by decide
  rcases h with ⟨h₀,h₁,h₂,h₃,l₀,l₁,l₂,l₃⟩
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  rcases bit u with rfl|rfl <;> simp [h₀,h₁,h₂,h₃,l₀,l₁,l₂,l₃]
  ring

end Quench.Bethe.Four
end
