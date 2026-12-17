import Kpz.ThermalCurrent.Applications
import Kpz.ThermalCurrent.FastSweep
import Kpz.ThermalCurrent.MarkedFactor

/-!
# The current coefficient of the fast row

The two-site test fixes the coefficient in terms of the equilibrium
susceptibility. Neither the rapidity nor the length of the register
appears in the constants controlling the phase and width errors.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block Kpz.ThermalTransport ScalarBlock

variable [NeZero d] {η : Bond d} {β σ : ℝ}

def phaseCost (η : Bond d) (q : One d) (L : Law) :=
  ‖η.jcur2 q‖ * (2 * ‖q‖) * L.widthMoment 2

def widthCost (η : Bond d) (q : One d) (L : Law) :=
  ‖η.jcur2 q‖ * ‖q‖ * L.widthMoment 3

theorem moment_nonneg (L : Law) (j : ℕ) : 0 ≤ L.widthMoment j :=
  tsum_nonneg fun m => mul_nonneg (L.mark_pos m).le (by positivity)

theorem phaseCost_nonneg (η : Bond d) (q : One d) (L : Law) :
    0 ≤ phaseCost η q L :=
  mul_nonneg (by positivity) (moment_nonneg ..)

theorem widthCost_nonneg (η : Bond d) (q : One d) (L : Law) :
    0 ≤ widthCost η q L :=
  mul_nonneg (by positivity) (moment_nonneg ..)


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

variable [Nonempty (ι s)] {y : Fin N → ℝ}

theorem current_factor (he : η.h = toCfg S.h) (hy : y ≠ 0)
    (ht : Test S.V S.h σ (S.V.act y)) (v : Fin N → ℝ)
    (g : GibbsLimit η β) (hp : 0 < g.susceptibility (S.V.act v))
    (T : Scale (Z η β)) (k : ℝ) :
    let L := law η β T
    let q := S.V.act v
    let f := currentFunctional g q (laxGate F h₁ s hs u) ((F.aux s).act v) L k
    ‖f 1 * (g.susceptibility q:ℂ) - (pairFactor F s u:ℂ) * weight η q σ β‖ ≤
      |k| * phaseCost η q L + errorFactor F s u * widthCost η q L := by
  let R := laxGate F h₁ s hs u
  let B := fun n => ptrA (registerSweep R ((F.aux s).act v) n)
  have hb (n : ℕ) : ‖B n‖ ≤ 2 * ‖S.V.act v‖ * (n:ℝ)^1 := by
    rw [pow_one, mul_comm]
    exact (ptr_sweep R ((F.aux s).ntr_act v) n).trans (mul_le_mul_of_nonneg_left
      (vertex_cost_le (chargeGate_lax F h₁ hs u v).comm) (by positivity))
  have hj := marked_current_yangian he S.h_inv hy ht v β T
  rw [← Complex.ofReal_mul] at hj
  have h := marked_average η β (η.jcur2 (S.V.act v)) (law η β T) hb
    (fast_sweep F h₁ hs u v) (marked_current_spin he S.h_inv v v β T) hj
    (current_eval g (S.V.act_herm v) hp R ((F.aux s).act v) (law η β T) k)
  refine h.trans_eq ?_
  unfold phaseCost widthCost
  ring

end Kpz.ThermalCurrent
