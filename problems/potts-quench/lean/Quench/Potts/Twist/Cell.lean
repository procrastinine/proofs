module

public import Quench.Potts.Twist.Polynomial

/-!
# A double Potts transfer in square coordinates

The half-site displacement of each elementary step cancels against one
inverse translation after two steps. Summing the intermediate colours
then gives a product of four-corner weights. The two corners adjacent
to the initial corner can be interchanged.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix

variable {J C K : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (D : Twist J C) [CommSemiring K]

/-- Double transfer with its shift removed. -/
def square (a d : K) := (D.shiftK K)ᵀ * (D.homogeneous a d)^2

def short (a d : K) (x y : C) : K := a * (if x = y then 1 else 0) + d

def long (a d : K) (x y : C) : K := a + (Fintype.card C : K) * d * (if x = y then 1 else 0)

/-- The corners are read as origin, spatial neighbour, time neighbour
and opposite corner. -/
def cell (a d : K) (x y z w : C) : K :=
  ∑ u, long a d u x * short a d u y * short a d z u * long a d w u

theorem cell_swap (a d : K) (x y z w : C) : cell a d x y z w = cell a d x z y w := by
  refine sum_congr rfl fun u _ => ?_
  have hs (v : C) : short a d v u = short a d u v := by simp only [short, eq_comm]
  rw [hs z, hs y]
  ac_rfl

theorem square_apply (a d : K) (b c : J → C) :
    D.square a d b c =
      ∏ i, cell a d (b i) (D.advance b i) (c i) (D.advance c i) := by
  rw [square, shiftK_inverse_mul, sq, Matrix.mul_apply]
  unfold cell
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  have he (i : J) : D.advance u i = D.advance b i ↔ u (D.next i) = b (D.next i) :=
    (D.link i).injective.eq_iff
  simp only [homogeneous, Matrix.of_apply, he, long, short, prod_mul_distrib]
  rw [Equiv.prod_comp D.next (fun i => a + (Fintype.card C : K) * d *
      (if u i = b i then 1 else 0))]
  ac_rfl

/-- Moving a scalar through a full double step. -/
theorem square_scale (a d e : K) :
    D.square (e * a) (e * d) = (e^(2 * Fintype.card J))^2 • D.square a d := by
  rw [square, square, homogeneous_mul, smul_pow, Matrix.mul_smul]

theorem square_real (r : ℝ) : D.square 1 r = D.physicalᵀ * D.T r ^ 2 := by
  rw [square, homogeneous_one]
  rfl

end Quench.Potts.Twist
