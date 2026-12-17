import Kpz.ThermalFlow.SpinUpper
import Kpz.ThermalRegister.HierarchyResponse

/-!
# Transport from two independent estimates on cells

For the upper estimate one needs only the current of an entire cell.
The response fixes the coefficient in the lower estimate. The
conclusions use original site coordinates and physical time.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.ThermalCurrent
open scoped Topology

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0)

/-- The upper current estimate for each Hamiltonian in the hierarchy. -/
def HierarchyUpper (Q : RationalSquare V) : Prop :=
  ∀ {c : Flows} {m : ℕ} [NeZero m] (hc : width c + 1 ≤ m) (v : Fin N → ℝ),
    V.act v ≠ 0 → ∀ β, (Q.cellLimit hc β).SpinUpper (cellSpin (V.act v) m)

variable (hu : Q.HierarchyUpper) (hr : Q.HierarchyResponses)
include hu hv

theorem HierarchyUpper.upper :
    UpperArc (Q.physicalCharge hc v β hv).spectrum.currentMass :=
  (Q.cellLimit hc β).component_upper_of_spin (Q.cell_eq hc)
    (fun i : Fin m => inside i (V.act v)) (Q.cell_conserves v (Nat.le_of_succ_le hc))
    (Q.cell_positive hc v β hv) (by rw [← cellSpin_sum]; exact hu hc v hv β)

theorem HierarchyUpper.spatial {p δ : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      (Q.physicalCharge hc v β hv).correlation.moment p t ≤ C * t^((2/3+δ)*p) := by
  let A := Q.physicalCharge hc v β hv
  exact A.correlation.spatial_upper A.transform (A.spectrum.symm_upper (hu.upper hc v β hv))
    hp hp' hd

include hr

theorem HierarchyUpper.arcs (hn : overlap (Q.moment v) G.Cadj c β ≠ 0) :
    Arcs (Q.physicalCharge hc v β hv).spectrum.currentMass :=
  (Q.cellLimit hc β).component_arcs_of_spin (Q.cell_eq hc)
    (fun i : Fin m => inside i (V.act v)) (Q.cell_conserves v (Nat.le_of_succ_le hc))
    (Q.cell_positive hc v β hv) (by rw [← cellSpin_sum]; exact hu hc v hv β)
    (by rw [← cellSpin_sum]; exact hr hc v hv β)
    (Complex.ofReal_ne_zero.mpr hn)

theorem HierarchyUpper.laws (hn : overlap (Q.moment v) G.Cadj c β ≠ 0) :
    Laws (Q.physicalCharge hc v β hv).spectrum.symm
      (Q.physicalCharge hc v β hv).correlation :=
  Charge.laws _ (hu.arcs hc v β hv hr hn)

theorem HierarchyUpper.site_laws
    (hn : ¬ Tendsto (Q.windowOverlap hc v β) atTop (𝓝 0)) :
    ∃ Y : Correlation,
      (∀ (n : ℕ), width c < n → ∀ t x,
        Tendsto (fun L : ℕ => (Q.siteRing c (V.act v) (V.act v) β t x (n*L)).re)
          atTop (𝓝 (Y.C t x))) ∧
      Y.χ = Q.susceptibility v (β • c) ∧ RecurrentSpreading Y ∧
      Laws (Q.physicalCharge hc v β hv).spectrum.symm Y := by
  refine ⟨_,?_,Q.physical_susceptibility hc v β hv,
    Charge.recurrent_spreading _ (hr.recurrent hc v β hv hn),
    hu.laws hc v β hv hr (mt (Q.microscopic_zero hc v β).mpr hn)⟩
  intro n hn' t x
  let _ : NeZero n := ⟨by omega⟩
  rw [Q.cell_independent hc v β hv (show width c + 1 ≤ n from hn')]
  exact Q.spin_limit hn' v β hv t x

end Kpz.Yangian.RationalSquare

