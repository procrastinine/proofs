import Gacs.MeasuredSpins
import Gacs.Passage
import Gacs.ToomTorus

/-!
# Measured north-east-centre majority on the square torus

At each of `m` centres `(i,-i)` use the product of Pauli flips on the
whole row and column. Every centre is private. The total rate of clocks
whose read can distinguish one such flip is exactly `4m - 4`.
-/

open Finset

noncomputable section

namespace Gacs.Readout.Square

abbrev Cell (m : ℕ) := ZMod m × ZMod m

variable {m : ℕ} [NeZero m]

def north (x : Cell m) : Cell m := (x.1,x.2+1)
def east (x : Cell m) : Cell m := (x.1+1,x.2)

def arms (i : ZMod m) : Finset (Cell m) := univ.filter fun x => x.1 = i ∨ x.2 = -i

theorem mem_arms (i : ZMod m) (x : Cell m) : x ∈ arms i ↔ x.1 = i ∨ x.2 = -i := by
  simp [arms]

def spins (m : ℕ) [NeZero m] : Spins (Cell m) (ZMod m) where
  inputs x := {x,north x,east x}
  center := by simp
  rule := necStepTorus m
  local_rule := by
    intro c d x h
    change maj (c x) (c (north x)) (c (east x)) = maj (d x) (d (north x)) (d (east x))
    rw [h x (by simp),h (north x) (by simp),h (east x) (by simp)]
  arms := arms
  site i := (i,-i)
  private_site := by intro i j; simp [mem_arms]

def away (i : ZMod m) : Finset (ZMod m) := univ \ {i,i-1}

theorem away_card (hm : 2 ≤ m) (i : ZMod m) : (away i).card = m - 2 := by
  have : Fact (1 < m) := ⟨hm⟩
  have he : i ≠ i-1 := by simp [eq_sub_iff_add_eq]
  rw [away, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  simp [he]

theorem keep_eq (i : ZMod m) :
    (spins m).model.keep {i} = away i ×ˢ away (-i) := by
  ext x
  rw [Spins.kept]
  simp only [spins,mem_insert,mem_singleton,Spins.mask_singleton,decide_eq_false_iff_not,
    mem_arms,away,mem_product,mem_sdiff,mem_univ,eq_sub_iff_add_eq]
  simp [north,east]
  tauto

theorem loss_eq (hm : 2 ≤ m) (i : ZMod m) :
    (spins m).model.loss {i} = 4 * (m:ℝ) - 4 := by
  rw [Model.loss,keep_eq,card_product,away_card hm,away_card hm]
  simp only [Cell,Fintype.card_prod,ZMod.card,Nat.cast_mul,Nat.cast_sub hm]
  norm_num
  ring

theorem reads (hm : 2 ≤ m) : (spins m).model.Reads (4 * (m:ℝ) - 4) := by
  have he : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  exact (spins m).reads (by linarith) (loss_eq hm)

def ordered (m : ℕ) (b : Bool) : Config (Cell m) := fun _ => b

theorem fixed (b : Bool) : (spins m).rule (ordered m b) = ordered m b := by
  funext x
  change maj b b b = b
  cases b <;> rfl

def seed (i : ZMod m) (b : Bool) : Config (Cell m) := (spins m).flip i (ordered m (!b))

theorem on_cross {x : Cell m} {i : ZMod m} (b : Bool) (h : x ∈ arms i) :
    seed i b x = b := by
  simp [seed, Spins.flip, spins, ordered, h]

/-- The seed stays ordered on the whole cross, and any site that is
already correct has enough correct predecessors to stay correct. -/
def Growing (i : ZMod m) (b : Bool) (a : Config (Cell m)) : Prop :=
  (∀ x ∈ arms i, a x = b) ∧
  ∀ x, a x = b → necStepTorus m a x = b

omit [NeZero m] in
theorem along (a : Config (Cell m)) (b : Bool) (x : Cell m) (hc : a x = b)
    (h : a (north x) = b ∨ a (east x) = b) :
    necStepTorus m a x = b := by
  change maj (a x) (a (north x)) (a (east x)) = b
  rcases h with hn|he <;> cases b <;> simp [maj, *]

theorem grows (i : ZMod m) (b : Bool) : Growing i b (seed i b) := by
  refine ⟨fun _ h => on_cross b h, fun x hx => along _ _ _ hx ?_⟩
  have h : x ∈ arms i := by
    by_contra hn
    simp [seed,Spins.flip,spins,ordered,hn] at hx
  rcases (mem_arms i x).mp h with h|h
  · exact Or.inl (on_cross b ((mem_arms i (north x)).mpr (Or.inl h)))
  · exact Or.inr (on_cross b ((mem_arms i (east x)).mpr (Or.inr h)))


def write (x : Cell m) (a : Config (Cell m)) := (spins m).model.write x a

def active (a : Config (Cell m)) := (spins m).model.active a

def wrong (b : Bool) (a : Config (Cell m)) := univ.filter fun x => a x ≠ b

theorem write_same (x : Cell m) (a : Config (Cell m)) : write x a x = necStepTorus m a x :=
  Function.update_self ..

theorem write_other {x y : Cell m} (h : y ≠ x) (a : Config (Cell m)) :
    write x a y = a y := Function.update_of_ne h _ _

theorem mem_active (x : Cell m) (a : Config (Cell m)) : x ∈ active a ↔ write x a ≠ a := by
  simp only [active,Model.active,mem_filter,mem_univ,true_and,write]

theorem active_iff (x : Cell m) (a : Config (Cell m)) :
    x ∈ active a ↔ necStepTorus m a x ≠ a x := by
  rw [mem_active]
  constructor
  · intro h he
    apply h
    change Function.update a x (necStepTorus m a x) = a
    rw [he,Function.update_eq_self]
  · exact fun h he => h ((write_same _ _).symm.trans (congrFun he x))

variable {i : ZMod m} {b : Bool} {a : Config (Cell m)} {x : Cell m}

theorem wrong_iff : x ∈ wrong b a ↔ a x ≠ b := by simp [wrong]

theorem Growing.was_wrong (ha : Growing i b a) (hx : x ∈ active a) : a x ≠ b := by
  intro h
  exact (active_iff _ _).mp hx ((ha.2 x h).trans h.symm)

theorem Growing.new_value (ha : Growing i b a) (hx : x ∈ active a) : write x a x = b := by
  rw [write_same]
  have h₁ := ha.was_wrong hx
  have h₂ := (active_iff _ _).mp hx
  cases hn : a x <;> simp [hn] at h₁ h₂ <;> simp [h₁,h₂]

theorem Growing.retain (ha : Growing i b a) (hx : x ∈ active a) (y : Cell m) (hy : a y = b) :
    write x a y = b := by
  by_cases he : y = x
  · exact he.symm ▸ ha.new_value hx
  · exact (write_other he a).trans hy

theorem maj_mono {x x' y y' z z' b : Bool} (hm : maj x y z = b)
    (hx : x = b → x' = b) (hy : y = b → y' = b) (hz : z = b → z' = b) :
    maj x' y' z' = b := by
  cases b <;> simp only [maj] at * <;> grind

theorem Growing.next (ha : Growing i b a) (hx : x ∈ active a) :
    Growing i b (write x a) := by
  refine ⟨fun y hy => ha.retain hx y (ha.1 y hy), ?_⟩
  intro y hy
  have hh : necStepTorus m a y = b := by
    by_cases he : y = x
    · subst y
      exact (write_same _ _).symm.trans hy
    · exact ha.2 y ((write_other he a).symm.trans hy)
  exact maj_mono hh (ha.retain hx y) (ha.retain hx (north y)) (ha.retain hx (east y))

theorem Growing.erase (ha : Growing i b a) (hx : x ∈ active a) :
    wrong b (write x a) = (wrong b a).erase x := by
  ext y
  rw [wrong_iff,mem_erase,wrong_iff]
  by_cases he : y = x
  · subst y
    simp [ha.new_value hx]
  · simp [he,write_other he]

theorem Growing.smaller (ha : Growing i b a) (hx : x ∈ active a) :
    (wrong b (write x a)).card < (wrong b a).card := by
  rw [ha.erase hx]
  exact card_erase_lt_of_mem (wrong_iff.mpr (ha.was_wrong hx))

end Gacs.Readout.Square
