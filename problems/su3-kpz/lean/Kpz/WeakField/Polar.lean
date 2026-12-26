import Kpz.WeakField.TwoTests
import Kpz.YangianBoundary.CellMeans
import Kpz.YangianBoundary.UniformCurrent
import Kpz.ThermalTransport.StaticMass
import Kpz.ThermalCells.CellOverlap

/-!
# The microscopic spin density in a polarized Gibbs state

The field in the exponent is the sum of the spins in a cell.
The dynamics still uses the original Hamiltonian. Resolving the
cell into its individual sites gives the susceptibility and current
with the microscopic length normalization.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.ThermalTransport Kpz.Singlet
variable (μ : ℝ) (hv : V.act v ≠ 0)

lemma conserved : (Q.cellEnergy hc).Conserves (μ • cellSpin (V.act v) m) := by
  rw [← Complex.coe_smul,Bond.Conserves,Kpz.Lax.loc_smul,Kpz.Lax.loc_smul,← smul_add]
  exact Commute.smul_right (Q.cell_conservation hc v) _

def state : GibbsLimit (Q.cellEnergy hc) β (μ • cellSpin (V.act v) m) :=
  GibbsLimit.polar (Q.cellEnergy hc) β (conserved Q hc v μ)
    (by rw [conjTranspose_smul,star_trivial,cellSpin_star (V.act_herm v)])

include hv in
lemma positive :
    let g := state Q hc v β μ
    0 < (g.equilibrium.phi (g.probe ((∑ i : Fin m, inside i (V.act v)) ⊗ₖ 1))
      (g.probe ((∑ i : Fin m, inside i (V.act v)) ⊗ₖ 1)) 0 0).re := by
  intro g
  have hx := g.susceptibility_positive (cellSpin (V.act v) m)
    (cellSpin_trace (V.ntr_act v)) (cellSpin_ne_zero (V.ntr_act v) hv)
  rw [g.susceptibility_eq_zero_mode] at hx
  rw [← cellSpin_sum,g.probe_left,← g.momentum_inner,inner_self_eq_norm_sq_to_K]
  change 0 < ((‖(g.momentum 0).embed (spinDensity (cellSpin (V.act v) m))‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact hx

def physical (hv : V.act v ≠ 0) : Charge ((state Q hc v β μ).equilibrium.induced m) :=
  (state Q hc v β μ).componentCharge (Q.cell_eq hc) (fun i : Fin m => inside i (V.act v))
    (Q.cell_conserves v (Nat.le_of_succ_le hc)) (positive Q hc v β μ hv)

def measured (W : Two (d^m)) (t : ℝ) :=
  let g := state Q hc v β μ
  (g.equilibrium.phi (g.form.embed (bondDensity W)) (g.form.embed (bondDensity W)) 0 t).re / m

theorem susceptibility :
    (physical Q hc v β μ hv).correlation.χ = measured Q hc v β μ (experiment Q hc v β).q 0 := by
  have he : (experiment Q hc v β).q =
      (∑ i : Fin m, inside i (V.act v)) ⊗ₖ (1 : One (d^m)) := Q.spin_probe (m:=m) v
  rw [physical,GibbsLimit.component_susceptibility,he]
  rfl

theorem flux (t : ℝ) :
    let g := state Q hc v β μ
    let A := physical Q hc v β μ hv
    ((g.equilibrium.induced m).phi A.j A.j 0 t).re = measured Q hc v β μ (experiment Q hc v β).j t := by
  dsimp only [physical]
  rw [GibbsLimit.component_current,Q.cell_current hc v,← Complex.ofReal_natCast,
    Complex.div_ofReal_re]
  rfl

theorem spin_energy (hn : 4 ≤ n) :
    let E := experiment Q hc v β
    ringEnergy hn E.h β (μ • cellSpin (V.act v) m) =
      tilt (hamiltonian hn E.h) β (hamiltonian hn E.q) (-μ) := by
  intro E
  have he : E.q = cellSpin (V.act v) m ⊗ₖ (1 : One (d^m)) := by
    rw [cellSpin_sum]
    exact Q.spin_probe (m:=m) v
  rw [he,hamiltonian_left,ringEnergy,tilt,neg_smul,← sub_eq_add_neg,← Complex.coe_smul,
    ← Complex.coe_smul,charge,charge,Finset.smul_sum]
  simp only [← Complex.coe_smul μ,Kpz.Lax.loc_smul]


end Kpz.WeakField
