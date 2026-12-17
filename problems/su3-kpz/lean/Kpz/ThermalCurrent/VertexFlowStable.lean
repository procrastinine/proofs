import Kpz.ThermalCurrent.VertexOnSpin
import Kpz.ThermalCurrent.VertexCovariance
import Kpz.ThermalCurrent.SparseFlow
import Kpz.ThermalCurrent.VertexFlowSize

/-!
# Current stability for a gate close to a spin rotation

A single sweep on a current is close to the spin multiplet map.
Promoting the estimate to arbitrary spectator registers costs only
a fixed two-site norm.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

open Sparse Kpz.ThermalState.Block Kpz.ThermalRegister
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {R : Gate α d} {P : Obs d n}
    {η : Bond d} {x : ℕ} {M s : ℝ} {T : Fin N → Obs d 2}
    {H : Fin N → Matrix α α ℂ} {c z : ℂ} {Z : Sparse.Local α d}

def spinCost (η : Bond d) (V : Rep G (Fin d)) (M : ℝ) (T : Fin N → Obs d 2) :=
  flowCost V * (2*M) * ‖fun a => η.jcur2 (V.T a)‖ * ∑ a, ‖T a‖

theorem spinCost_nonneg (η : Bond d) (V : Rep G (Fin d))
    (hM : 0 ≤ M) (T : Fin N → Obs d 2) : 0 ≤ spinCost η V M T := by
  have hh := flowCost_nonneg V
  unfold spinCost
  positivity

variable [Nonempty α]

theorem flow_stable (h : LocalForm V H c Z) (hr : Valid R.R) (hz : Zᴴ = -Z)
    (hu : ‖z‖ = 1) (hp : ‖R.R - z • flow Z 1‖ ≤ M/s) (hv : 0 < V.cT)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ M/s)
    (hi : ∀ a, η.Conserves (V.T a)) (ht : CurrentDual η V T) (hx : x+2 ≤ n) :
    Stable R (currents η V n x) (spinCost η V M T * (1+(n:ℝ))^2 / s) := by
  have hε := (norm_nonneg _).trans hp
  have hm := flowCost_nonneg V
  let D := ‖fun a => η.jcur2 (V.T a)‖
  have hd : 0 ≤ D := norm_nonneg _
  have he (a : Fin N) : ‖currents η V n x a‖ ≤ D :=
    (norm_le_pi_norm _ a).trans (currents_norm η V n x hx)
  have hc' (a : Fin N) : OnSites univ (currents η V n x a) :=
    fun i hi' => False.elim (hi' (mem_univ i))
  have hh := h.compare_flow hr hz hu hp hv hc hε (current_adjoint hi hx) hc' hd he
  simp only [card_univ,Fintype.card_fin] at hh
  rw [show spinCost η V M T * (1+(n:ℝ))^2 / s =
      flowCost V * (1+(n:ℝ))^2 * (M/s+M/s) * D * ∑ a, ‖T a‖ by
        unfold spinCost D
        ring]
  intro γ _ _ X hX
  exact current_stable ht hx (by positivity) (fun b => R.Rᴴ * siteHom α _ (V.T b) * R.R) hh X hX

end Turn
end Kpz.ThermalCurrent
