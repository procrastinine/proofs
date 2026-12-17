import Kpz.ThermalCells.SiteLimit
import Kpz.YangianBoundary.Static

/-!
# Spreading at every finite temperature

For a nonzero finite combination of a regular hierarchy, the second
moment of the infinite chain grows at least linearly. The conclusion
uses the thermodynamic limit of the physical spins. No nonvanishing
condition on the ordered-pair overlap is needed.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (v : Fin N → ℝ) (hv : V.act v ≠ 0)

include hv

/-- The successor has nonzero velocity at every nonzero inverse
temperature, even where the ordered-pair overlap cancels. -/
theorem successor_response (hc : c ≠ 0) (β : ℝ) :
    0 < hess (Q.moment v) (β • c) (shift c) (shift c) ∧
    Q.drift v (shift c) (β • c) =
      β * (G.Cadj / 2 * hess (Q.moment v) (β • c) (shift c) (shift c)) ∧
    (β ≠ 0 → 0 < β * (Q.drift v (shift c) (β • c) / Q.susceptibility v (β • c))) := by
  let S := Q.statics v hv
  have R : Regular (Q.moment v) := Q.moment_regular v
  have D := Q.microscopic_drift v
  refine ⟨S.potential.flow_curvature R S.trace.boost hc β,D.successor_drift S R c β,?_⟩
  intro hβ
  rw [← mul_div_assoc]
  exact div_pos (D.successor_sign S R hc hβ) (S.positive _)

/-- A positive linear lower bound for the physical second moment.
The correlation is the same on all sequences of rings divisible by
a fixed admissible cell length. -/
theorem spreading_floor (hc : c ≠ 0) (β : ℝ) :
    ∃ Y : Correlation,
      (∀ (m : ℕ), width c < m → ∀ t x,
        Tendsto (fun L : ℕ => (Q.siteRing c (V.act v) (V.act v) β t x (m*L)).re)
          atTop (𝓝 (Y.C t x))) ∧
      Y.χ = Q.susceptibility v (β • c) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b*t ≤ Y.moment 2 t := by
  have hw : width c + 1 ≤ width c + 1 := le_rfl
  refine ⟨(Q.physicalCharge hw v β hv).correlation,?_,Q.physical_susceptibility hw v β hv,
    Q.physical_lower hw v β hv (Q.statics v hv) (Q.moment_regular v) hc⟩
  intro m hm t x
  let _ : NeZero m := ⟨by omega⟩
  rw [Q.cell_independent hw v β hv (show width c + 1 ≤ m from hm)]
  exact Q.spin_limit hm v β hv t x

end Kpz.Yangian.RationalSquare
