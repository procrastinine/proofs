module

public import Quench.Three.Characters.Trig

/-!
# Two factors of the inversion matrix

The translation phases separate into a third and a fifth root of
unity, up to a common scalar. The corresponding two-dimensional
inversion factors can be checked independently.
-/

@[expose] public section
noncomputable section

open Complex Finset
namespace Quench.Potts.Three.Modular

open FourPhase

def first : Index → Bool := ![false,false,true,true]
def second : Index → Bool := ![false,true,true,false]

def switch (z : ℂ) (b : Bool) : ℂ := if b then z else 1

def colour : Bool → Bool → ℂ
  | false, true => 2
  | true, true => -1
  | _, _ => 1

def golden : Bool → Bool → ℂ
  | false, false => 1
  | true, true => -1
  | _, _ => gold

theorem factor_phase (i : Index) :
    phases.z i = phase (-1) * switch rootThree (first i) * switch rootFive (second i) := by
  change phase (number i) = _
  fin_cases i <;> norm_num [number,first,second,switch,rootThree,rootFive,← phase_add]
  exact phase_eq.mpr ⟨-1,by decide⟩

theorem bit_injective (i j : Index) (h₁ : first i = first j) (h₂ : second i = second j) :
    i = j := by
  apply phases.inj
  rw [factor_phase,factor_phase,h₁,h₂]

theorem sum_pair (F G : Bool → ℂ) :
    ∑ i, F (first i) * G (second i) = (F false+F true)*(G false+G true) := by
  rw [(show Four 0 1 2 3 by decide).sum]
  norm_num [first,second]
  ring

theorem colour_ne (i j : Bool) : colour i j ≠ 0 := by
  cases i <;> cases j <;> norm_num [colour]

theorem golden_ne (i j : Bool) : golden i j ≠ 0 := by
  cases i <;> cases j <;> norm_num [golden,gold_ne]

theorem colour_sq (i j : Bool) :
    colour i false*colour false j + colour i true*colour true j =
      if i=j then 3 else 0 := by
  cases i <;> cases j <;> norm_num [colour]

theorem golden_sq (i j : Bool) :
    golden i false*golden false j + golden i true*golden true j =
      if i=j then 1+gold^2 else 0 := by
  cases i <;> cases j <;> simp [golden] <;> ring

theorem colour_forward (i j : Bool) :
    switch rootThree i * switch rootThree j *
      (colour i false * colour false j + rootThree * (colour i true * colour true j)) =
        (1+2*rootThree)*colour i j := by
  cases i <;> cases j <;> simp only [switch,colour, Bool.false_eq_true, ite_false,ite_true]
  · ring
  · linear_combination -2*rootThree_sq
  · linear_combination -rootThree_sq
  linear_combination (rootThree+1)*rootThree_sq

theorem golden_forward (i j : Bool) :
    switch rootFive i * switch rootFive j *
      (golden i false * golden false j + rootFive * (golden i true * golden true j)) =
        (1+gold^2*rootFive)*golden i j := by
  cases i <;> cases j <;> simp only [switch,golden,Bool.false_eq_true,ite_false,ite_true]
  · ring
  · linear_combination -gold*rootFive_sq-gold*rootFive*gold_sq
  · linear_combination -gold*rootFive_sq-gold*rootFive*gold_sq
  linear_combination (rootFive+1)*rootFive_sq+(rootFive+1)*rootFive*gold_sq

end Quench.Potts.Three.Modular
end
