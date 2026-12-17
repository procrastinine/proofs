import Kpz.ThermalCells.StaticResponse

/-!
# The physical spin charge for any hierarchy Hamiltonian

The continuity equation is on individual sites. The susceptibility
agrees with the derivative obtained on periodic chains, and the
total-current correlation has the same normalization as the spin
moment. The second-moment estimate needs only static information.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open scoped Kronecker

variable (hv : V.act v ≠ 0)

include hv in
lemma cell_positive :
    0 < ((Q.cellLimit hc β).equilibrium.phi
      ((Q.cellLimit hc β).probe ((∑ i : Fin m, inside i (V.act v)) ⊗ₖ 1))
      ((Q.cellLimit hc β).probe ((∑ i : Fin m, inside i (V.act v)) ⊗ₖ 1)) 0 0).re := by
  have hx := Q.susceptibility_pos v hv (β • c)
  rw [Q.susceptibility_cell hc v β] at hx
  exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (NeZero.pos m))).mp hx

lemma cell_eq : (Q.cellEnergy hc).h = toCfg (Q.localTerm (Nat.le_of_succ_le hc)).bond := rfl

def physicalCharge (hv : V.act v ≠ 0) :
    Charge ((Q.cellLimit hc β).equilibrium.induced m) :=
  (Q.cellLimit hc β).componentCharge (Q.cell_eq hc) (fun i : Fin m => inside i (V.act v))
    (Q.cell_conserves v (Nat.le_of_succ_le hc)) (Q.cell_positive hc v β hv)

theorem physical_susceptibility :
    (Q.physicalCharge hc v β hv).correlation.χ = Q.susceptibility v (β • c) := by
  rw [physicalCharge,GibbsLimit.component_susceptibility,Q.susceptibility_cell hc v β]

theorem physical_current (t : ℝ) :
    Q.cellCorrelation hc v β t =
      (((Q.cellLimit hc β).equilibrium.induced m).phi (Q.physicalCharge hc v β hv).j
        (Q.physicalCharge hc v β hv).j 0 t).re := by
  rw [physicalCharge,GibbsLimit.component_current,Q.cell_current hc v,← Complex.ofReal_natCast,
    Complex.div_ofReal_re]
  rfl

theorem physical_pair (t : ℝ) (x : ℤ) :
    (Q.physicalCharge hc v β hv).correlation.C t x =
      (∑ i : Fin m, (⟪(Q.cellLimit hc β).form.embed (spinDensity (inside i (V.act v))),
        (Q.cellLimit hc β).form.T (Equilibrium.Offset.carry i x)
          ((Q.cellLimit hc β).form.U t ((Q.cellLimit hc β).form.embed
            (spinDensity (inside (Equilibrium.Offset.slot i x) (V.act v)))))⟫_ℂ).re) / m := by
  rw [physicalCharge,GibbsLimit.componentCharge,Equilibrium.Balance.correlation]
  rfl

/-- The real-time hypotheses of the lower bound follow from the
periodic hierarchy, with the physical susceptibility fixed. -/
theorem physical_lower {M : Flows → ℝ} {C : ℝ}
    (S : Static M (Q.susceptibility v) C) (R : Regular M) (hc' : c ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop,
      b*t ≤ (Q.physicalCharge hc v β hv).correlation.moment 2 t :=
  Q.lower_of_cell hc v β _ S R hc' (Q.physical_current hc v β hv)

end Kpz.Yangian.RationalSquare
