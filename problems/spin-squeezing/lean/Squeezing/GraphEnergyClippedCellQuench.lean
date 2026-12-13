module

public import Squeezing.GraphEnergyClippedCellCost

@[expose] public section

/-!
# Physical spins of length s over two

The slot permutation symmetry of the physical interaction keeps the
time evolved state inside the spin s/2 representation at every cell.
For small fixed anisotropy the exchange cost and the full axial
discrepancy per spin both decrease at least inversely in s.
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


theorem cell_quench (q : Fin N ≃ Γ × Λ) (hp : p.connected) (h : p.trace 0 ≤ C * volume Γ)
    (hg : 0 < g) (hs : g ≤ 1/144) (t : ℝ) :
    let W := (p.cells Λ).matrix q
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 288*C*g^2*volume Γ ∧
      ∑ k, |structureFactor q u k-1/4| ≤ 492*(C+1)*g*volume Γ := by
  refine ⟨p.cell_energy q hp h hg hs t,?_⟩
  let u := Radius.flow ((p.cells Λ).matrix q) (1-g) t (plusX N)
  obtain ⟨hv,h0,he⟩ := (p.cells Λ).quench_balance q g t
  obtain ⟨b,hb⟩ := p.cell_flat q g t
  have hz := (p.cells Λ).estimate q hv
  have ha : 1/4 ≤ (p.cells Λ).average (structureFactor q u) := by
    by_contra! hu
    exact (not_lt_of_ge hz.energy) (he.trans_lt (mul_neg_of_pos_of_neg hg
      (mul_neg_of_pos_of_neg (vol_pos _) (sub_neg.mpr hu))))
  have hu : Radius.singletCost ((p.cells Λ).matrix q) u ≤ 288*g^2*p.trace 0 := by
    have hh := ((p.cells Λ).centered_quench q (p.cells_connected hp Λ)
      (le_rfl : (1:ℝ) ≤ 1) hg hs t).1
    rw [cells_cost] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (p.inverseCost_le zero_le_one le_rfl)
      (by positivity))
  refine (p.cell_discrepancy hp hz hb h0 ha hg hs hu).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h hg.le]

open Radius.Cells (Sites neighborBonds)
open Torus (Point)
variable {d L s : ℕ} [NeZero d] [NeZero L] [NeZero s]

theorem neighbor_quench (q : Fin N ≃ Sites d L s) (hd : 3 ≤ d) (hL : 2 ≤ L)
    (hg : 0 < g) (hs : g ≤ 1/144) (t : ℝ) :
    let W := neighborBonds q
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 288*nearestCost d*g^2*(L:ℝ)^d ∧
      ∑ k, |structureFactor q u k-1/4| ≤ 492*(nearestCost d+1)*g*(L:ℝ)^d := by
  have hp := (nearest d hL).scales_connected ((nearest d hL).scales (nearest_boxes d hL))
  simpa only [nearest_matrix q hL,volume,Torus.point_card,Nat.cast_pow] using
    (nearest d hL).cell_quench q hp (nearest_trace hd hL le_rfl) hg hs t

omit [NeZero d] in
theorem power_cell_quench (q : Fin N ≃ Sites d L s) (hd : 0 < d) (hL : 2 ≤ L)
    {α : ℝ} (ha : (d:ℝ) < α) (hα : α < 2*d)
    (hg : 0 < g) (hs : g ≤ 1/144) (t : ℝ) :
    let W := ((power hd hL ((Nat.cast_nonneg d).trans ha.le)).cells (Fin s)).matrix q
    let u := Radius.flow W (1-g) t (plusX N)
    Radius.singletCost W u ≤ 288*powerCost d α*g^2*(L:ℝ)^d ∧
      ∑ k, |structureFactor q u k-1/4| ≤ 492*(powerCost d α+1)*g*(L:ℝ)^d := by
  have h₀ := (Nat.cast_nonneg d).trans ha.le
  let w := power hd hL h₀
  have hp := w.scales_connected (w.scales (power_boxes hd hL h₀ ha))
  simpa only [volume,Torus.point_card,Nat.cast_pow] using
    w.cell_quench q hp (power_trace hd hL h₀ ha hα le_rfl) hg hs t

end Walk


end Squeezing.GraphEnergy.Clipped
