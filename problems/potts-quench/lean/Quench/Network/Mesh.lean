module

public import Quench.Network.Slabs
public import Quench.FK.NetworkPaths

/-!
# The free-end Potts path measure on a network
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

/-- Only the strictly positive exchanges are required to connect the graph. -/
def Connected [Fintype E] (P : Network J E) : Prop :=
  ∀ i j, links P.ends (univ.filter fun e => 0 < P.exchange e) i j

namespace Slab

abbrev Site (n : ℕ) (J : Type*) := Fin (n+1) × J
abbrev Edge (n : ℕ) (J E : Type*) := Fin n × (J ⊕ E)

variable (P : Network J E)

def ends : Edge n J E → Site n J × Site n J
  | (i,.inl j) => ((i.succ,j),(i.castSucc,j))
  | (i,.inr e) => ((i.succ,(P.ends e).1),(i.succ,(P.ends e).2))

variable (C : Type*) [Fintype C]

def odds (d : ℝ) : Edge n J E → ℝ
  | (_,.inl j) => (P.jump d j)⁻¹
  | (_,.inr e) => d * (P.exchange e * q C)

variable [Nonempty C] (hd : 0 < d) (n : ℕ)

def model : Model (Site n J) (Edge n J E) where
  q := q C
  one_le := by unfold q; exact_mod_cast Fintype.card_pos
  ends := ends P
  odds := odds P C d
  nonneg := by
    rintro ⟨i,j|e⟩
    · exact inv_nonneg.mpr (P.jump_pos hd j).le
    · exact mul_nonneg hd.le (mul_nonneg (P.exchange_nonneg e) (Nat.cast_nonneg _))

def cuts : Slices (model P C hd n) where
  row x := x.1.val
  step x := x.1.val
  first := by rintro ⟨i,j|e⟩ <;> exact ⟨Nat.le_succ _,le_rfl⟩
  last := by
    rintro ⟨i,j|e⟩
    · exact ⟨le_rfl,Nat.le_succ _⟩
    · exact ⟨Nat.le_succ _,le_rfl⟩

def left (j : J) : Site n J := (0,j)
def right (j : J) : Site n J := (Fin.last n,j)

def rows (J C : Type*) : (Site n J → C) ≃ (Fin (n+1) → J → C) :=
  Equiv.curry _ _ _

end Slab

end Quench.FK.Network
end
