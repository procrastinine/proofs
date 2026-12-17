import Mathlib.Analysis.Calculus.LogDeriv
import Kpz.ThermalState.FusionSlotGate

/-!
# The top coefficient as a logarithmic derivative
-/

noncomputable section

open Kpz.Lax Matrix
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


variable {a s b m : ℕ} {z : ℂ}

lemma topFactor_regular (p : Fin (b*m)) (hz : z.re ≠ 0) :
    topFactor a s z p ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [topFactor] at hr
  exact hz hr

lemma topPolynomial_regular (hz : z.re ≠ 0) :
    topPolynomial a s b m z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => topFactor_regular p hz

lemma topFactor_deriv (p : Fin (b*m)) :
    HasDerivAt (fun x => topFactor a s x p) 1 z :=
  (hasDerivAt_id' z).add_const _

lemma slotSum (a s b m : ℕ) (f : ℝ → ℂ) :
    ∑ p : Fin (b*m), f (position a s b m p.divNat.val p.modNat.val) =
      slots f a s b m := by
  let g (p : Fin b × Fin m) := f (position a s b m p.1.val p.2.val)
  let e : Fin (b*m) ≃ Fin b × Fin m := finProdFinEquiv.symm
  have h : (∑ p, g (e p)) = ∑ p, g p := e.sum_comp g
  refine h.trans ?_
  rw [Fintype.sum_prod_type_right]
  unfold slots
  symm
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun c _ =>
    Finset.sum_range (fun r => f (position a s b m r c.val))

lemma topPolynomial_log (a s b m : ℕ) (hz : z.re ≠ 0) :
    Complex.I * logDeriv (topPolynomial a s b m) z =
      slots (phaseDerivative z) a s b m := by
  have ht := logDeriv_fun_prod (s:=Finset.univ)
    (f:=fun p : Fin (b*m) => fun w => topFactor a s w p)
    (fun p _ => topFactor_regular p hz)
    (fun p _ => (topFactor_deriv p).differentiableAt)
  unfold topPolynomial
  rw [ht,Finset.mul_sum,← slotSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [logDeriv_apply,(topFactor_deriv p).deriv,← mul_div_assoc,mul_one]
  rfl

open Kpz.Profile.Cut in
lemma phase_ratio {r : ℝ} {z : ℂ} (hz : Jet.Strip.inside z)
    (h : 1/2 < r) :
    Complex.I * logDeriv (fun u : ℂ => (u-Complex.I*r)/(u+Complex.I*r)) z =
      -pairPhase r z := by
  have hm : z - Complex.I*r ≠ 0 := by
    intro he
    have hn := congrArg Complex.im he
    simp at hn
    linarith [le_abs_self z.im,show |z.im| ≤ 1/2 from hz]
  have hp : z + Complex.I*r ≠ 0 := by
    intro he
    have hn := congrArg Complex.im he
    simp at hn
    linarith [neg_le_abs z.im,show |z.im| ≤ 1/2 from hz]
  have h₁ := (hasDerivAt_id' z).sub_const (Complex.I*r)
  have h₂ := (hasDerivAt_id' z).add_const (Complex.I*r)
  have hh := logDeriv_div z (f:=fun w => w-Complex.I*r) (g:=fun w => w+Complex.I*r)
    hm hp h₁.differentiableAt h₂.differentiableAt
  rw [show (fun u : ℂ => (u-Complex.I*r)/(u+Complex.I*r)) =
    ((fun u : ℂ => u-Complex.I*r)/(fun u => u+Complex.I*r)) from rfl,hh,
    logDeriv_apply,logDeriv_apply,h₁.deriv,h₂.deriv,pairPhase,phaseDerivative,phaseDerivative]
  push_cast
  ring

end Kpz.ThermalState.Fusion
