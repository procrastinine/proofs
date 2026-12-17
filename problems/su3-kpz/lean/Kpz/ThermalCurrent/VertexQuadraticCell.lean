import Kpz.ThermalCurrent.VertexQuadraticMixing
import Kpz.ThermalCells.CellRotations
import Kpz.ThermalCells.CellSweep

/-!
# The tracial singleton for a cell

The tracial channel on a cell is the composition of microscopic
tracial channels. A single microscopic loss therefore already gives
a lower bound for the full loss. This argument leaves the constants
unchanged for every positive cell size.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.Yangian.Cells Kpz.ThermalState.Block.Segment
open Mixing

variable {m : ℕ} {R : Gate α d} [Nonempty α]


omit [Nonempty α] in
lemma singleton_cell (R : Gate α d) (m : ℕ) (X : Mat α) :
    singleton (cellGate R m) X = transfer R (mixed m) X := by
  rw [← mixed_one]
  change contract (1 : Obs (d^m) 1) (registerSweep (cellGate R m) X 1) =
    contract (1 : Obs d m) (registerSweep R X m)
  rw [← map_one (cellMap d m 1),contract_cellGate,Nat.mul_one]

lemma singleton_nonexpansive (R : Gate α d) (X : Mat α) :
    hn (singleton R X)^2 ≤ hn X^2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos d))
  rw [singleton_square R X]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma mixed_decreasing (R : Gate α d) (X : Mat α) :
    Antitone (fun n => hn (transfer R (mixed n) X)^2) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Nat.add_comm n 1,← join_mixed,transfer_join,mixed_one]
  exact singleton_nonexpansive R _

lemma singleton_cell_le (R : Gate α d) (m : ℕ) [NeZero m] (X : Mat α) :
    hn (singleton (cellGate R m) X)^2 ≤ hn (singleton R X)^2 := by
  rw [singleton_cell,← mixed_one]
  exact mixed_decreasing R X (NeZero.pos m)

def Register.cell {P : Quadratic V α s h} (W : P.Register d u) (m : ℕ) [NeZero m] :
    P.Register (d^m) u where
  U i := cellSpin (W.U i) m
  R := cellGate W.R m
  rotate i := rotate_group (W.rotate i) m
  loss := by
    intro _ _ hN hv hr X hx
    exact (W.loss hN hv hr hx).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (singleton_cell_le W.R m X) _) (by positivity))

def cell (m : ℕ) [NeZero m] (u : ℝ) : P.Register (d^m) u := (P.base u).cell m

theorem cell_strict (m : ℕ) [NeZero m] (hv : 0 < V.cT) (hu : 32*width s h ≤ u) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ X : Mat α, ntr X = 0 →
      hn (singleton (cellGate (P.gate u) m) X) ≤ θ*hn X := by
  obtain ⟨θ,hp,hq,he⟩ := P.strict hv hu
  refine ⟨θ,hp,hq,fun X hx => ?_⟩
  exact (le_of_sq_le_sq (singleton_cell_le (P.gate u) m X) (hn_nonneg _)).trans (he X hx)

variable {P} {S : Scale (Z η β)}

theorem cell_limit {m : ℕ} [NeZero m] {η : Bond (d^m)} {S : Scale (Z η β)}
    (H : (P.cell m u).Equilibrium η β (law η β S) ρ)
    (hv : 0 < V.cT) (hu : 32*width s h ≤ u) (hn : ntr ρ = 1) (X : Mat α) :
    Filter.Tendsto (fun n =>
      contract (freeState η β n) (registerSweep (cellGate (P.gate u) m) X n))
      Filter.atTop (nhds (ntr (ρ*X) • 1)) :=
  H.limit_of_strict (P.cell_strict m hv hu) hn X

end Quadratic
end Kpz.ThermalCurrent
