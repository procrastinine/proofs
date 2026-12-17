import Kpz.ThermalCurrent.Contraction
import Kpz.Rows.Stack

/-!
# Repeated scattering in a prescribed product of invariant blocks

The interior estimate tests an iterated channel in the state norm
of a fixed composition. The exterior estimate leaves all registers
open and takes the expectation on the complete blocks containing
the current bond.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d]

/-- The block lengths in a composition are one greater than their codes. -/
def InsideBound (η : Bond d) (β : ℝ) (q : One d) (R : Gate α d)
    (s : ℕ) (C θ : ℝ) (p : ℕ) : Prop :=
  ∀ n J l r x : ℕ, 1 ≤ n → 3 ≤ J →
    C * ((1+J+l+n:ℕ):ℝ)^p * Real.sqrt r ≤ s →
    ∀ js : List ℕ, span js 0 = r → (∀ j ∈ js, j+1 ≤ l) → x+2 ≤ r →
    let P := (chain η β js).atLength r
    let X := padL d 0 r x 2 (η.jcur2 q)
    let Y := (R.TcU^[n]) X
    Real.sqrt (ntr (P * (Yᴴ * Y))).re ≤ C * (θ^n + (r:ℝ)^2 / 2^J)

/-- Exterior test after averaging the one or two marked blocks. -/
def OutsideBound (η : Bond d) (β : ℝ) (q : One d) (R : Gate α d)
    (s : ℕ) (C : ℝ) (p : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ b : Mark, C * ((1+Mark.width b+n:ℕ):ℝ)^p ≤ s →
    let P := Mark.matrix η β b
    let X := padL d 0 (Mark.width b) (Mark.left b) 2 (η.jcur2 q)
    let U := (R.pow n).Ug (r := Mark.width b)
    ‖contract P (Uᴴ * siteHom _ _ X * U)‖ ≤ C * ((1+Mark.width b+n:ℕ):ℝ)^p / (s:ℝ)^2

end Kpz.ThermalCurrent
