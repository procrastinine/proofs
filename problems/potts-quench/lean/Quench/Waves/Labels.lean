module

public import Quench.Waves.Steps

/-!
# Labelling occupied sites by rapidities
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
namespace Packet

variable {D : Packet n} {d t : ℂ}


abbrev Locations (n : ℕ) := Fin n → Fin (2*n)

/-- All bijections from rapidity labels to the occupied sites. -/
structure Places (y : Arrows n) (x : Locations n) : Prop where
  injective : Function.Injective x
  occupied : ∀ k, bits y k = 1 ↔ ∃ i, x i = k

def positions (y : Arrows n) := univ.filter (Places y)

theorem mem_positions {x : Locations n} {y : Arrows n} : x ∈ positions y ↔ Places y x := by
  simp [positions]

def point (D : Packet n) (x : Locations n) := D.term (fun i => (x i).val)

def value (D : Packet n) (y : Arrows n) := ∑ x ∈ positions y, D.point x

def wave (D : Packet n) (y : Half n) := D.value y.val

def exchange (x : Locations n) (k l : Fin (2*n)) := Equiv.swap k l ∘ x

variable {x : Locations n} {y z : Arrows n} {k l : Fin (2*n)}

theorem exchange_twice (x : Locations n) (k l : Fin (2*n)) :
    exchange (exchange x k l) k l = x := by
  ext i
  simp [exchange]

theorem exchange_inj (hx : Function.Injective x) (k l : Fin (2*n)) :
    Function.Injective (exchange x k l) := (Equiv.swap k l).injective.comp hx

theorem Places.exchange (hx : Places y x)
    (hs : ∀ p, bits z p = bits y (Equiv.swap k l p)) :
    Places z (exchange x k l) := by
  refine ⟨exchange_inj hx.injective k l,fun p => ?_⟩
  rw [hs,hx.occupied]
  refine exists_congr fun i => ?_
  rw [← (Equiv.swap k l).injective.eq_iff]
  simp [Packet.exchange]

theorem sum_exchange (f : Locations n → ℂ)
    (hs : ∀ p, bits z p = bits y (Equiv.swap k l p)) :
    ∑ x ∈ positions y, f (exchange x k l) = ∑ x ∈ positions z, f x := by
  have hs' (p : Fin (2*n)) : bits y p = bits z (Equiv.swap k l p) := by simp [hs]
  apply sum_bij' (fun x _ => exchange x k l) (fun x _ => exchange x k l)
  · exact fun _ hx => mem_positions.mpr ((mem_positions.mp hx).exchange hs)
  · exact fun _ hx => mem_positions.mpr ((mem_positions.mp hx).exchange hs')
  · exact fun x _ => exchange_twice x k l
  · exact fun x _ => exchange_twice x k l
  · exact fun _ _ => rfl

theorem no_slot (hx : Places y x) (hk : bits y k = 0) (i : Fin n) : x i ≠ k :=
  fun he => zero_ne_one (hk.symm.trans ((hx.occupied k).mpr ⟨i,he⟩))

theorem same_bits (he : bits y k = bits y l) (p : Fin (2*n)) :
    bits y p = bits y (Equiv.swap k l p) := by
  by_cases hp : p=k
  · simp [hp,he]
  by_cases hq : p=l
  · simp [hq,he]
  simp [Equiv.swap_apply_def,hp,hq]

theorem neighbouring (k : Fin (2*n)) : k ≠ finRotate (2*n) k := by
  intro h
  have hv := congrArg Fin.val h
  rw [rotate_val] at hv
  split at hv <;> omega

end Packet

end Quench.Bethe
end
