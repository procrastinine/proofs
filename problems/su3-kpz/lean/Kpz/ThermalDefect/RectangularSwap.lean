import Kpz.ThermalDefect.RectangularTop
import Kpz.ThermalState.FusionLeviDegree
import Kpz.ThermalPressure.SwapChart

/-!
# The gate at zero rapidity

On equal rectangular spins, the parity of the coordinate sum gives
both the normalized phase at zero and the action of exchange. The
result is the actual tensor swap on the entire space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalDefect.Slots

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a s b m : ℕ}
  [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)

open Kpz.ThermalState.Fusion

namespace Rectangular

variable (hS : IsDefiningSU S) (ha : a ≤ d) (hb : b ≤ d)

def sign (j : Index R R) : ℝ := (-1:ℝ) ^ ∑ i : Levi.Axis d a a, Levi.position j.val i

omit [Nonempty ι] [NeZero d] in
lemma swap_comm (i j : Fin d) : Commute swapM (R.pairAction i j) := by
  change swapM * _ = _ * _
  apply Matrix.ext_of_mulVec_single
  intro t
  rw [← mulVec_mulVec,← mulVec_mulVec,RectangleModule.swap_action,RectangleModule.swap_action]
  exact (flip_action _ _ _).symm

include ha in
omit [Nonempty ι] [NeZero d] in
lemma sign_sector (j : Index R R) :
    swapM * P R.pairAction j.val = (sign R j : ℂ) • P R.pairAction j.val := by
  have hc := Sectors.comm R.pair_bracket R.pair_star j.val
  apply sub_eq_zero.mp
  apply test R.pair_bracket R.pair_star
  · intro i k
    exact ((swap_comm R i k).mul_left (hc i k)).sub_left ((hc i k).smul_left _)
  intro x hn μ hx
  rw [sub_mulVec,← mulVec_mulVec,smul_mulVec,sub_eq_zero]
  by_cases he : μ = j.val
  · subst μ
    rw [fixes hx,Levi.swap_highest R ha hn hx,sign]
    push_cast
    rfl
  rw [kills R.pair_star hx he,mulVec_zero,smul_zero]

lemma sign_gate (j : Index R R) :
    rawComplex (chart R R hS ha ha) 0 j = (sign R j : ℂ) := by
  have he := raw_real (chart R R hS ha ha) 0
  rw [Complex.ofReal_zero] at he
  rw [he,Coordinates.raw,sign]
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  have hp (n : ℕ) (hn : n ∈ range ((chart R R hS ha ha).pos j i)) :
      phase ((chart R R hS ha ha).diff i n) 0 = -1 :=
    phase_zero (sub_ne_zero.mpr ((chart R R hS ha ha).gap j i n (mem_range.mp hn)))
  rw [prod_congr rfl hp,prod_const,card_range]
  rfl

theorem at_zero : gate R R hS ha ha 0 = swapM := by
  let T := spectrum R R hS ha ha
  calc
    _ = ∑ j, swapM * T.P j := by
      rw [gate,spectralGate,PairSpectrum.op]
      refine sum_congr rfl fun j _ => ?_
      rw [sign_gate]
      exact (sign_sector R ha j).symm
    _ = swapM := by rw [← Finset.mul_sum,T.complete,Matrix.mul_one]

theorem swap_chart : Kpz.ThermalPressure.SwapChart (unitScale (R.aux S hS ha)) :=
  ⟨_,_,_,_,_,_,matches_chart R R hS ha ha,phases R R hS ha ha,at_zero R hS ha⟩

end Rectangular
end Kpz.ThermalDefect.Slots
