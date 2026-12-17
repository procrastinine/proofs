import Kpz.ThermalCells.EncodeGate
import Kpz.ThermalCells.Scattering
import Kpz.ThermalCells.Physical
import Kpz.ThermalTransport.RegisterMean

/-!
# Symmetries on a cell

A sum of one-site commutators is still a sum of commutators for
the total spin on a cell. The same auxiliary matrices implement
the rotations before and after grouping.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalTransport Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.Yangian Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Setting
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalTransport

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {R : Gate α d} {T : Fin N → One d} {B : Fin N → Mat α} {q : One d}

lemma cellSpin_ad (p q : One d) (m : ℕ) :
    adM (cellSpin p m) (cellSpin q m) = cellSpin (adM p q) m := by
  change adM (encode d m (charge p)) (encode d m (charge q)) =
    encode d m (∑ i : Fin m, loc i (adM p q))
  have he : adM (charge p) (charge q : ChainOp d m) = ∑ i : Fin m, loc i (adM p q) := by
    change adM (∑ i : Fin m, loc i p) (∑ j, loc j q) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => total_ad i p q
  rw [← he,ad_apply,ad_apply,map_sub,map_mul,map_mul]

theorem CommutatorDirection.cell (h : CommutatorDirection T q) (m : ℕ) :
    CommutatorDirection (fun i => cellSpin (T i) m) (cellSpin q m) := by
  obtain ⟨a,ha,Z,hZ⟩ := h
  refine ⟨a,ha,fun i => cellSpin (Z i) m,?_⟩
  simp only [cellSpin_ad]
  simp only [cellSpin_sum]
  rw [sum_comm,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j, encode d m (loc i (adM (T j) (Z j)))) = a • encode d m (loc i q)
  rw [← map_sum,← loc_sum,hZ,loc_smul,map_smul]

lemma rotate_group {b : Mat α} {p : One d}
    (hr : Commute R.R (auxHom α (Fin d) b + siteHom α _ p)) (m : ℕ) :
    Commute (cellGate R m).R (auxHom α _ b + siteHom α _ (cellSpin p m)) := by
  have h := (sweep_commutes hr m).map (Cells.extend α (encode d m).toAlgHom)
  rw [map_add,extend_aux,extend_site] at h
  exact h

variable [NeZero d] {η : Bond (d^m)}

theorem ConservedRotations.cell (hc : ∀ i, η.Conserves (cellSpin (T i) m))
    (hr : ∀ i, Commute R.R (auxHom α _ (B i) + siteHom α _ (T i))) :
    ConservedRotations η (cellGate R m) (fun i => cellSpin (T i) m) B :=
  ⟨hc,fun i => rotate_group (hr i) m⟩

theorem CurrentSymmetry.cell (hc : ∀ i, η.Conserves (cellSpin (T i) m))
    (hr : ∀ i, Commute R.R (auxHom α _ (B i) + siteHom α _ (T i)))
    (hq : CommutatorDirection T q) :
    CurrentSymmetry η (cellSpin q m) (cellGate R m) :=
  (ConservedRotations.cell hc hr).current (hq.cell m)

end Kpz.ThermalTransport

namespace Kpz.Yangian.RationalSquare

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {c : Flows} (Q : RationalSquare V) (hc : width c + 1 ≤ m)

theorem conserves_direction (v : Fin N → ℝ) :
    (Q.cellEnergy hc).Conserves (cellSpin (V.act v) m) := by
  rw [cellSpin_sum]
  exact GibbsLimit.sum_conservation rfl _ (Q.cell_conserves v (Nat.le_of_succ_le hc))

theorem conserves_cell (i : Fin N) :
    (Q.cellEnergy hc).Conserves (cellSpin (V.T i) m) := by
  simpa only [V.act_single_smul,Complex.ofReal_one,one_smul] using
    Q.conserves_direction hc (Pi.single i 1)

theorem current_symmetry {α : Type} [Fintype α] [DecidableEq α]
    {R : Gate α d} {B : Fin N → Mat α}
    (hr : ∀ i, Commute R.R (auxHom α _ (B i) + siteHom α _ (V.T i)))
    (v : Fin N → ℝ) :
    CurrentSymmetry (Q.cellEnergy hc) (cellSpin (V.act v) m) (cellGate R m) :=
  CurrentSymmetry.cell (Q.conserves_cell hc) hr (CommutatorDirection.of_act V v)

end Kpz.Yangian.RationalSquare
