module

public import Quench.Potts.Transfer
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.Perm.Fin

/-!
# A periodic row over a commutative semiring

To form the complex transfer and its transpose at independent spectral
parameters, extend the polynomial entries of the physical row. The product
around an auxiliary space is ordered by the sites on the ring.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

/-- The ordered product from site zero to the last site. -/
def ringProduct {n : ℕ} {A : Type*} [Monoid A] (M : Fin n → A) : A :=
  (List.ofFn M).prod

variable {J C K : Type*} [Fintype C] [DecidableEq C] [Fintype J] [CommSemiring K]

/-- The row as a polynomial in the weight. -/
def transfer (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) (r : K) :
    Matrix (J → C) (J → C) K :=
  Matrix.of fun b a => ∏ i, ((if a i = b i then 1 else 0) + r) *
    (1 + (Fintype.card C : K) * r * (if a (s i) = b i then 1 else 0))

theorem transfer_real [DecidableEq J] (s : Equiv.Perm J) (r : ℝ) :
    transfer C s r = T s r := rfl

/-- The auxiliary matrix associated with a pair of physical colours. -/
def auxiliary (u r : K) (a b : C) : Matrix C C K :=
  Matrix.of fun j k => (1 + (Fintype.card C : K) * u * (if a = j then 1 else 0)) *
    (1 + (Fintype.card C : K) * r * (if b = j then 1 else 0)) *
    ((if a = k then 1 else 0) + u) * ((if b = k then 1 else 0) + r)

end Quench.Potts
end
