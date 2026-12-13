module

public import Quench.Three.Fusion.Fusion
public import Quench.Potts.InversionRemainder

/-!
# Coordinates for the three-colour inversion remainder

The projected colour vectors sum to zero. Express the first two as the
coordinate basis of the plane and the third as minus their sum. With
these coordinates the blocks in the inversion trace have size two.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts.Three

variable {K : Type*} [Field K] [CharZero K]

/-- Columns of projected colour vectors in the original colour basis. -/
def embed : Matrix Colour Plane K := Matrix.of fun a i => dual a i

/-- Coordinate functionals on the mean-zero plane. -/
def coords : Matrix Plane Colour K := gᵀ

theorem coords_embed : coords (K := K) * embed (K := K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coords, embed, g, dual, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

theorem embed_g (a j : Colour) :
    ∑ i, (embed j i : K) * g a i = meanZero a j := by
  fin_cases a <;> fin_cases j <;> norm_num [embed, dual, g, meanZero, Fin.sum_univ_two]

theorem dual_coords (a j : Colour) :
    ∑ i, (dual a i : K) * coords i j = meanZero a j := by
  rw [meanZero_symm]
  exact embed_g j a

/-- The projected block, now a matrix in the basis of the first two colours. -/
def block (u r : K) (a b : Colour) : Matrix Plane Plane K :=
  if a = b then 0 else Matrix.of fun i j =>
    3 * (u * g a i + r * g b i) * (r * dual a j + u * dual b j)

theorem projected_block (u r : K) (a b : Colour) :
    projected u r a b = embed * block u r a b * coords := by
  by_cases h : a = b
  · simp [projected, block, h]
  ext i j
  simp only [projected, block, ite_eq_right h, Matrix.of_apply, Matrix.mul_apply,
    Fintype.card_fin, Nat.cast_ofNat]
  rw [← embed_g a i, ← embed_g b i, ← dual_coords a j, ← dual_coords b j]
  simp only [Fin.sum_univ_two]
  ring

variable {n : ℕ} {u r : K}

theorem block_trace (hn : 0 < n) (h : u + r = -3 * u * r) (a b : Fin n → Colour) :
    remainder Colour n u r a b =
      (ringProduct fun i => block u r (a i) (b i)).trace := by
  rw [remainder, projected_trace hn (by simpa using h)]
  exact ringProduct_restrict hn _ _ embed coords coords_embed
    (fun i => projected_block u r (a i) (b i))

/-- A quarter-turn of the auxiliary plane, multiplied by √3 to keep the
entries integral. -/
def turn : Matrix Plane Plane K := !![-1, 2; -2, 1]

def unturn : Matrix Plane Plane K := -(1/3 : K) • turn

theorem turn_unturn : turn (K := K) * unturn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, turn, unturn, Fin.sum_univ_two]

end Quench.Potts.Three
end
