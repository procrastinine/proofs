import Kpz.ThermalCurrent.GradedEstimates
import Kpz.ThermalCurrent.VertexGradeWindows
import Kpz.ThermalVertex.HighestSpin

/-!
# Finite-temperature transport from graded rational gates

The physical interaction is specified by the two-site test. The
additional assumptions concern only the representations and finite
matrices. They impose no conditions on the equilibrium state or
long-time dynamics. The site and register can be inequivalent.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalVertex Filter
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} [NeZero d] {η : Bond d}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {A : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)}
    {β τ : ℝ} {y v : Fin N → ℝ}


/-- The same conclusion as for two scattering eigenvalues, allowing
any bounded number of spectral bands. -/
theorem graded_transport (he : η.h = toCfg S.h)
    (hV : SingleSpin S.V) (hf : GradedHyp X)
    (hy : y ≠ 0) (ht : Test S.V S.h τ (S.V.act y)) (hτ : τ ≠ 0)
    (hv : S.V.act v ≠ 0) (β : ℝ) : ThreeHalves η (S.V.act v) β := by
  have hp := passes_of_direction he S.h_inv hy ht hτ hv
  have hu := graded_windows (β := β) X he hy ht hv hV hf (hf.gap hV)
  exact hp.transport (hu.packets _ he S.h_inv hv)
    (graph_responses _ X he hy ht hv hV hf.growth)

/-- Exchange symmetry of every invariant two-site matrix, in
particular commutativity of the invariant algebra, supplies the
single adjoint condition. -/
theorem graded_of_commutative (he : η.h = toCfg S.h)
    (hf : GradedHyp X)
    (hc : ∀ M L, Invariant S.V M → Invariant S.V L → Commute M L)
    (hy : y ≠ 0) (ht : Test S.V S.h τ (S.V.act y)) (hτ : τ ≠ 0)
    (hv : S.V.act v ≠ 0) (β : ℝ) : ThreeHalves η (S.V.act v) β :=
  graded_transport he (singleSpin_of_commutative S.cV_pos.ne' hc)
    hf hy ht hτ hv β

/-- The highest-root line supplies the single spin copy from the local
test. No tensor products of fundamental site representations are needed. -/
theorem graded_of_test {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {R : RootBasis S.V I J} {ν : I → ℝ} {x : Matrix (Fin d) Unit ℂ}
    (he : η.h = toCfg S.h) (hx : R.HighestColumn ν x)
    (hr : ∀ j, R.E j ≠ 0) (hp : ∃ u, ∀ j, 0 < R.values u j)
    (hf : GradedHyp X) (hy : y ≠ 0) (ht : Test S.V S.h τ (S.V.act y)) (hτ : τ ≠ 0)
    (hv : S.V.act v ≠ 0) (β : ℝ) : ThreeHalves η (S.V.act v) β :=
  graded_transport he (singleSpin_of_test ht S.h_inv S.h_herm S.cV_pos hy hτ hx hr hp)
    hf hy ht hτ hv β

end Kpz.ThermalCurrent
