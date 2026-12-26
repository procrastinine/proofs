import Mathlib

/-!
# One and two sites of the Hubbard chain

The four states of a site are empty, one up electron, one down electron and two electrons, in this order. The modes are ordered by site, so a hop between neighbours is a product of
two matrices on single sites. The test of the corrected spin current on two sites consists of identities between integer matrices, which are evaluated here.
-/

namespace Kpz.Hubbard
open Matrix Kronecker

abbrev Site := Matrix (Fin 4) (Fin 4) ℤ
abbrev Pair := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℤ

/-- The annihilation of an up electron. -/
def up : Site := !![0,1,0,0;0,0,0,0;0,0,0,1;0,0,0,0]
/-- The annihilation of a down electron. -/
def down : Site := !![0,0,1,0;0,0,0,-1;0,0,0,0;0,0,0,0]
/-- The parity of the number of electrons. -/
def parity : Site := !![1,0,0,0;0,-1,0,0;0,0,-1,0;0,0,0,1]
/-- The spin matrices of one site. -/
def raise : Site := upᵀ*down
def lower : Site := downᵀ*up
def weight : Site := upᵀ*up-downᵀ*down

/-- The hop from the second to the first site with a matrix on the spin, and the same hop back. -/
def hop (x : Matrix (Fin 2) (Fin 2) ℤ) : Pair :=
  x 0 0•((upᵀ*parity) ⊗ₖ up)+x 0 1•((upᵀ*parity) ⊗ₖ down)+x 1 0•((downᵀ*parity) ⊗ₖ up)+x 1 1•((downᵀ*parity) ⊗ₖ down)
def back (x : Matrix (Fin 2) (Fin 2) ℤ) : Pair :=
  x 0 0•((parity*up) ⊗ₖ upᵀ)+x 0 1•((parity*down) ⊗ₖ upᵀ)+x 1 0•((parity*up) ⊗ₖ downᵀ)+x 1 1•((parity*down) ⊗ₖ downᵀ)

def ee : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]
def ff : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;1,0]
def hh : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,-1]

/-- The current with a matrix on the spin. -/
def cur (x : Matrix (Fin 2) (Fin 2) ℤ) : Pair := back x-hop x

/-- The hops of a bond in both directions. -/
def kin : Pair := hop 1+back 1

/-- The number of electrons on a site minus one. -/
def charge : Site := !![-1,0,0,0;0,0,0,0;0,0,0,0;0,0,0,1]

def one : Site := 1
def left (X : Site) : Pair := X ⊗ₖ one
def right (X : Site) : Pair := one ⊗ₖ X

/-- Twice the ordered pairs. -/
def pe : Pair := weight ⊗ₖ raise-raise ⊗ₖ weight
def pf : Pair := lower ⊗ₖ weight-weight ⊗ₖ lower
def ph : Pair := 2•(raise ⊗ₖ lower-lower ⊗ₖ raise)

def com (X Y : Pair) : Pair := X*Y-Y*X

/-- The spin of both sites. -/
def se : Pair := left raise+right raise
def sf : Pair := left lower+right lower
def sh : Pair := left weight+right weight

/-- The terms with one, two and three factors in the relation for the ordered pairs `x` with a correction `y`. -/
def linearPart (xe xf xh ye yf yh qe qf qh : Pair) : Pair := com (com xe xf) yh+com (com xe yf+com ye xf) xh-4*((qf*ye-yf*qe)*qh)
def squarePart (xe xf xh ye yf yh : Pair) : Pair := com (com ye yf) xh+com (com xe yf+com ye xf) yh
def mixedPart (xe xf xh ye yf yh ze zf zh : Pair) : Pair := com (com ye zf+com ze yf) xh+com (com xe yf+com ye xf) zh+com (com xe zf+com ze xf) yh

set_option maxRecDepth 100000 in
/-- The internal pair does not contribute to the first commutator. -/
theorem pair_internal : com pe (cur ff)+com (cur ee) pf = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_free : com (com pe pf) ph-4*((sf*pe-pf*se)*sh) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_linear : linearPart pe pf ph (cur ee) (cur ff) (cur hh) se sf sh = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_square : squarePart pe pf ph (cur ee) (cur ff) (cur hh) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_cubic : com (com (cur ee) (cur ff)) (cur hh) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_left : mixedPart pe pf ph (cur ee) (cur ff) (cur hh) (left raise) (left lower) (left weight) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_right : mixedPart pe pf ph (cur ee) (cur ff) (cur hh) (right raise) (right lower) (right weight) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The commutator of the hops with the ordered pair of the two spins of a bond is half of the commutator of the parities with the current. -/
theorem pair_energy : com (left parity+right parity) (cur ee) = 2*com kin pe ∧ com (left parity+right parity) (cur ff) = 2*com kin pf ∧
    com (left parity+right parity) (cur hh) = 2*com kin ph := by decide +kernel

set_option maxRecDepth 100000 in
/-- Hops conserve the number of electrons and the spin. -/
theorem pair_conserved : com (left charge+right charge) (cur ee) = 0 ∧ com (left charge+right charge) (cur ff) = 0 ∧ com (left charge+right charge) (cur hh) = 0 ∧
    com kin se = 0 ∧ com kin sf = 0 ∧ com kin sh = 0 ∧ kinᵀ = kin := by decide +kernel

/-- The hops of the up electrons and of the down electrons. -/
def kinUp : Pair := (upᵀ*parity) ⊗ₖ up+(parity*up) ⊗ₖ upᵀ
def kinDown : Pair := (downᵀ*parity) ⊗ₖ down+(parity*down) ⊗ₖ downᵀ

set_option maxRecDepth 100000 in
theorem kin_split : kin = kinUp+kinDown ∧ kinUpᵀ = kinUp ∧ kinDownᵀ = kinDown ∧ kinUp*kinUp*kinUp = kinUp ∧ kinDown*kinDown*kinDown = kinDown := by decide +kernel

/-- The parity and the number of electrons commute with the spin of the site. -/
theorem site_conserved : parity*raise = raise*parity ∧ parity*lower = lower*parity ∧ parity*weight = weight*parity ∧ charge*raise = raise*charge ∧
    charge*lower = lower*charge ∧ charge*weight = weight*charge ∧ parityᵀ = parity ∧ chargeᵀ = charge := by decide

end Kpz.Hubbard
