import Kpz.YangianEnergy.Spin
import Kpz.YangianEnergy.Observation

/-!
# A physical ring for the finite-temperature lower bound

The Hamiltonian, the spin and the total spin current are fixed by
the bond. A spin-invariant conserved charge can be centered at any
temperature. This gives the finite-volume observables for the
drift derivative, including their zero-field means. The quantitative
variance and comparison estimates are distinct analytic questions.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.ThermalState
open Kpz.ThermalHierarchy (Ring)
open scoped ComplexConjugate

namespace Kpz.Yangian.Periodic

variable {d N L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h Y : Two d} (hL : 4 ≤ L) (hi : Invariant V h) (hh : hᴴ = h)
    (β : ℝ) (v : Fin N → ℝ)

def measured (hi : Invariant V h) (hh : hᴴ = h) (β : ℝ) (v : Fin N → ℝ)
    {X : ChainOp d L} (hx : Xᴴ = X) (hc : Commute (hamiltonian hL h) X)
    (hq : Commute X (charge (V.act v))) : Ring :=
  Ring.observe β (hamiltonian_star hL hh) (charge_star (V.act_herm v)) hx
    (spinCurrent_star hL hh (V.act_herm v))
    (hamiltonian_charge hL (show Commute h (total (V.act v)) from hi.act v)) hc hq.symm

variable {X : ChainOp d L} (hx : Xᴴ = X) (hc : Commute (hamiltonian hL h) X)
    (hq : Commute X (charge (V.act v)))

theorem zero_means :
    let P := measured hL hi hh β v hx hc hq
    gibbs P.H β P.Q = 0 ∧ gibbs P.H β P.X = 0 ∧ gibbs P.H β P.J = 0 := by
  have he (a) : Commute (hamiltonian hL h) (charge (V.T a)) :=
    hamiltonian_charge hL (show Commute h (total (V.T a)) from hi a)
  refine ⟨gibbs_charge he v β, ?_, gibbs_spinCurrent hL he hi v β⟩
  exact Ring.observe_centered ..

/-- Only the variance bound remains in the small-field hypothesis. -/
theorem smallFields_iff (B : ℝ) :
    let P := measured hL hi hh β v hx hc hq
    P.SmallFields β L B ↔
      ∀ W ∈ ({P.Q, P.X} : Set (Matrix P.ι P.ι ℂ)),
        ∀ t ∈ Set.Icc (-(Real.sqrt L)⁻¹) (Real.sqrt L)⁻¹,
          |(connected (ThermalHierarchy.tilt P.H β W t) 1 W W).re| ≤ B * L := by
  intro P
  obtain ⟨ha, hb, _⟩ := zero_means hL hi hh β v hx hc hq
  exact P.smallFields_of_zero ha hb L B

/-- The ordinary product determines the derivative even before
any small-field variance estimate is available. -/
theorem drift_derivative :
    let P := measured hL hi hh β v hx hc hq
    (-deriv (P.drift β L) 0) = (gibbs P.H β (P.Q * P.X * P.J)).re / L := by
  intro P
  exact P.derivative_of_zero (zero_means hL hi hh β v hx hc hq).2.1 L

/-- For a passing Hamiltonian the successor is the energy current. -/
def successor (hr : Reshetikhin h Y) : Ring :=
  measured hL hi hh β v (energyCurrent_star hL hh) ((hr.periodic hL).conserved hL)
    (energyCurrent_charge hL (show Commute h (total (V.act v)) from hi.act v))

/-- The fourth charge gives another admissible conserved insertion. -/
def fourthInsertion (hr : Reshetikhin h Y) (hy : Invariant V Y) (hy' : Yᴴ = Y)
    (hl : 12 ≤ L) : Ring :=
  measured hL hi hh β v (fourthCharge_star hL hh hy') (hr.fourth hL hl hh)
    (fourthCharge_charge hL (show Commute h (total (V.act v)) from hi.act v)
      (show Commute Y (total (V.act v)) from hy.act v))

end Kpz.Yangian.Periodic
