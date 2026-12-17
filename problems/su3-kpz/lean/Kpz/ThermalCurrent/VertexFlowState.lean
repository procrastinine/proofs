import Kpz.ThermalCurrent.VertexFlowStable

/-!
# A repeatedly scattered current in a correlated state

The one-step expectation vanishes by symmetry. A departure from
the current multiplet is small by the comparison with the linear
spin flow. Its later contribution to the mean is smaller by an
additional factor from the approximate invariance of the state.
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

def flowStateCost (η : Bond d) (V : Rep G (Fin d)) (M : ℝ)
    (T : Fin N → Obs d 2) (v : Fin N → ℝ) :=
  sizeCost (driftCost V M) (spinCost η V M T) ‖η.jcur2 (V.act v)‖

theorem flowStateCost_pos (η : Bond d) (V : Rep G (Fin d)) (hM : 0 ≤ M)
    (T : Fin N → Obs d 2) (v : Fin N → ℝ) : 0 < flowStateCost η V M T v :=
  sizeCost_pos (driftCost_nonneg V hM) (spinCost_nonneg η V hM T) (norm_nonneg _)

theorem flow_state [Nonempty α] {b : Two d} (he : η.h = toCfg b) (hi : Invariant V b)
    (ht : CurrentDual η V T) (hv : 0 < V.cT) (hM : 0 ≤ M) (hs : 0 < s)
    (h : LocalForm V H c Z) (hr : Valid R.R) (hz : Zᴴ = -Z)
    (hu : ‖z‖ = 1) (hp : ‖R.R - z • flow Z 1‖ ≤ M/s)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ M/s)
    (hP : 0 ≤ P) (hn : ntr P = 1) (hw : SpinInvariant V P) (hx : x+2 ≤ n)
    (hzero : ∀ v, currentOut η R P x (V.act v) = 0)
    (v : Fin N → ℝ) (k : ℕ) (hsize : flowStateCost η V M T v * ((1+n+k:ℕ):ℝ)^6 ≤ s) :
    ‖contract P (stackValue R k (padL d 0 n x 2 (η.jcur2 (V.act v))))‖ ≤
      flowStateCost η V M T v * ((1+n+k:ℕ):ℝ)^6 / s^2 := by
  have hδ := (norm_nonneg _).trans hp
  have hU := driftCost_nonneg V hM
  have hW := spinCost_nonneg η V hM T
  have hξ := meanLoss_nonneg V n hδ hδ
  have hD : 0 ≤ spinCost η V M T * (1+(n:ℝ))^2 / s := by positivity
  obtain ⟨hsmall,hh⟩ := flow_arithmetic hU hW (norm_nonneg _) hs n k
    (drift_bound V n hM hs.le) le_rfl hD hsize
  have ha : Averaged R P (meanLoss V n (M/s) (M/s)) :=
    flow_averaged (h.linear n) hP hn hw hr hz hu hδ hp hδ hc
  have hw' : Stable R (currents η V n x) (spinCost η V M T * (1+(n:ℝ))^2 / s) :=
    flow_stable h hr hz hu hp hv hc (invariant_conserves_basis he hi) ht hx
  exact (stack_current he hi hw hx hzero ha hw' hξ hD v k hsmall).trans hh

end Turn
end Kpz.ThermalCurrent
