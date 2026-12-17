import Kpz.ThermalCurrent.SpinCommutant
import Kpz.ThermalCurrent.VertexReachCells

/-!
# Exponential loss of the register at fixed gate

No Yangian relation or spectral data are needed. Conservation of
one simple spin, irreducibility on both sites and a non-scalar
unitary gate suffice. The rate can depend on the gate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalCurrent.Reach

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}

open Kpz.Yangian.Mixed
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Setting Kpz.Yangian.Cells

theorem spin_triangular (hr : ∀ i, Commute R.R (pair (A.T i) (V.T i))) :
    Triangular R A.T (fun _ => 1) (fun i => pair (A.T i) (V.T i))
      (fun i => pair (A.T i) (V.T i)) := by
  have ht (i) : pair (A.T i) (V.T i) - A.T i ⊗ₖ (1 : One d) ∈ lower A.T (fun _ => 1) d 1 := by
    rw [Mixed.pair,auxHom_apply,add_sub_cancel_left]
    exact lower_mem A.T (w:=[]) (by simp [degree]) (V.T i)
  exact ⟨fun i => (hr i).eq,ht,ht⟩

variable [NeZero d] [Nonempty α]

theorem spin_absorption (hr : ∀ i, Commute R.R (pair (A.T i) (V.T i)))
    (hn : ∀ z : ℂ, R.R ≠ z • 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ R.Absorbs C c 1 :=
  (spin_triangular hr).absorbs A.herm (fun X hx => A.irred X (fun i => (hx i).eq))
    (scalar_commutant hr hn)

theorem spin_fresh (hr : ∀ i, Commute R.R (pair (A.T i) (V.T i)))
    (hn : ∀ z : ℂ, R.R ≠ z • 1) (η : Bond d) (β : ℝ) :
    Fresh η β R := by
  obtain ⟨_,_,_,hc,ha⟩ := spin_absorption hr hn
  exact fresh_of_absorbs η β ha hc zero_lt_one

theorem spin_cell_fresh (hr : ∀ i, Commute R.R (pair (A.T i) (V.T i)))
    (hn : ∀ z : ℂ, R.R ≠ z • 1) (m : ℕ) [NeZero m] (η : Bond (d^m)) (β : ℝ) :
    Fresh η β (cellGate R m) := by
  obtain ⟨_,_,hC,hc,ha⟩ := spin_absorption hr hn
  exact fresh_of_absorbs η β (cell_absorbs ha hC.le m)
    (mul_pos hc (Nat.cast_pos.mpr (NeZero.pos m))) zero_lt_one

end Kpz.ThermalCurrent.Reach
