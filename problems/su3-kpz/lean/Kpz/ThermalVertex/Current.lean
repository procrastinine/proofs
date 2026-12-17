import Kpz.ThermalVertex.Sweep
import Kpz.ThermalCurrent.UniformCurrent

/-!
# Thermal current of a general auxiliary spin

The current coefficient uses the amplitude of the ordered Yangian
charge in the finite sweep. The single-spin term averages to zero.
The trace estimate controls the error by the third moment of the
marked width at every real inverse temperature.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {a b E σ β : ℝ} {v y : Fin N → ℝ}

theorem rotates_act (h : Rotates R A V) (v : Fin N → ℝ) :
    Commute R.R (auxHom α (Fin d) (A.act v) + siteHom α (Fin d) (V.act v)) := by
  simp only [Rep.act,map_sum,map_smul,← Finset.sum_add_distrib,← smul_add]
  exact Commute.sum_right _ _ _ fun b _ => (h b).smul_right _

variable [NeZero d] {η : Bond d} {h : Two d}

def markCost (η : Bond d) (q : One d) (L : Law) := ‖η.jcur2 q‖ * L.widthMoment 3

theorem markCost_nonneg (η : Bond d) (q : One d) (L : Law) :
    0 ≤ markCost η q L := mul_nonneg (norm_nonneg _) (ThermalCurrent.moment_nonneg ..)

/-- A fixed normalization of the physical and ordered-pair terms. -/
def SweepEstimate (V : Rep G (Fin d)) (v : Fin N → ℝ) (A : Rep G α) (R : Gate α d)
    (a b E : ℝ) : Prop :=
  ∀ n : ℕ, ‖ptrA (registerSweep R (A.act v) n) -
    (a:ℂ) • sumSpin (V.act v) n - (b:ℂ) • ordered V (V.act v) n‖ ≤
      E * (n:ℝ)^3

variable [Nonempty α]

theorem current_factor (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0)
    (ht : Test V h σ (V.act y)) (v : Fin N → ℝ)
    (g : GibbsLimit η β) (hp : 0 < g.susceptibility (V.act v))
    (T : Scale (Z η β)) (k : ℝ) (hR : Rotates R A V)
    (he' : SweepEstimate V v A R a b E) :
    let L := law η β T
    let q := V.act v
    let f := currentFunctional g q R (A.act v) L k
    ‖f 1 * (g.susceptibility q:ℂ) - (b:ℂ) * ThermalCurrent.weight η q σ β‖ ≤
      |k| * phaseCost η q L + E * markCost η q L := by
  let B := fun n => ptrA (registerSweep R (A.act v) n)
  have hb (n : ℕ) : ‖B n‖ ≤ 2 * ‖V.act v‖ * (n:ℝ)^1 := by
    rw [pow_one,mul_comm]
    exact (ptr_sweep R (A.ntr_act v) n).trans (mul_le_mul_of_nonneg_left
      (vertex_cost_le (rotates_act hR v)) (by positivity))
  have hr (n : ℕ) : ‖B n - (a:ℂ) • sumSpin (V.act v) n -
      (b:ℂ) • ordered V (V.act v) n‖ ≤ E * (n:ℝ)^3 :=
    he' n
  have hj := marked_current_yangian he hi hy ht v β T
  rw [← Complex.ofReal_mul] at hj
  have h' := marked_average η β (η.jcur2 (V.act v)) (law η β T) hb hr
    (marked_current_spin he hi v v β T) hj
    (current_eval g (V.act_herm v) hp R (A.act v) (law η β T) k)
  refine h'.trans_eq ?_
  unfold phaseCost markCost
  ring

end Kpz.ThermalVertex
