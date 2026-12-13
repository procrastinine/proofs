module

public import Squeezing.GraphEnergyClippedCells
public import Squeezing.GraphEnergyClippedCentered

@[expose] public section

/-!
# A cell-size independent bound on the total exchange cost

The right side grows with the number of cells, even though each cell
contains a variable number of spins.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)
variable {Λ : Type} [Fintype Λ] [AddCommGroup Λ] {C : ℝ}


theorem cell_energy (q : Fin N ≃ Γ × Λ) (hp : p.connected) (h : p.trace 0 ≤ C * volume Γ)
    (hg : 0 < g) (hs : g ≤ 1/144) (t : ℝ) :
    let W := (p.cells Λ).matrix q
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 288*C*g^2*volume Γ := by
  have he := ((p.cells Λ).centered_quench q (p.cells_connected hp Λ)
    (le_rfl : (1:ℝ) ≤ 1) hg hs t).1
  rw [cells_cost] at he
  exact he.trans ((mul_le_mul_of_nonneg_left
    ((p.inverseCost_le zero_le_one le_rfl).trans h) (by positivity : 0 ≤ 288*g^2)).trans_eq
      (by ring))

open Radius.Cells (Sites neighborBonds neighbor_bond direction)
open Torus (Point)
variable {d L s : ℕ} [NeZero d] [NeZero L] [NeZero s]

theorem nearest_matrix (q : Fin N ≃ Sites d L s) (hL : 2 ≤ L) :
    ((nearest d hL).cells (Fin s)).matrix q = neighborBonds q := by
  ext i j
  rw [matrix_apply,neighbor_bond]
  simp only [cells,nearest,Prod.fst_sub,sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp only [eq_sub_iff_add_eq,add_comm (direction a L),volume,Fintype.card_fin]
  split
  · simp only [mul_inv,div_eq_mul_inv]
  simp

theorem neighbor_energy (q : Fin N ≃ Sites d L s) (hd : 3 ≤ d) (hL : 2 ≤ L)
    (hg : 0 < g) (hs : g ≤ 1/144) (t : ℝ) :
    let W := neighborBonds q
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 288*nearestCost d*g^2*(L:ℝ)^d := by
  have hp := (nearest d hL).scales_connected ((nearest d hL).scales (nearest_boxes d hL))
  simpa only [nearest_matrix q hL,volume,Torus.point_card,Nat.cast_pow] using
    (nearest d hL).cell_energy q hp (nearest_trace hd hL le_rfl) hg hs t

end Walk


end Squeezing.GraphEnergy.Clipped
