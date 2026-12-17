import Kpz.ThermalState.FusionShift

/-!
# Rapidity differentiation of rational tails
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


namespace Fraction

variable {k : ℕ} {f : ScalarField}

lemma analytic (h : Fraction k f) :
    Large fun n z => AnalyticAt ℂ (f n) z := by
  induction h with
  | zero k => exact Large.of_forall fun _ _ => analyticAt_const
  | const c => exact Large.of_forall fun _ _ => analyticAt_const
  | inv e v =>
    refine (factor_bound e v).mono fun n z h => ?_
    have hd : AnalyticAt ℂ (fun z => lineFactor e n z + v) z :=
      (analyticAt_id.add analyticAt_const).add analyticAt_const
    exact hd.inv h.1
  | add _ _ hi hj => exact (hi.and hj).mono fun _ _ ⟨hf,hg⟩ => hf.add hg
  | mul _ _ hi hj => exact (hi.and hj).mono fun _ _ ⟨hf,hg⟩ => hf.mul hg
  | congr _ he hi => exact (hi.and he.locally).mono fun _ _ ⟨hf,he⟩ => hf.congr he

lemma derivative (hf : Fraction k f) :
    Fraction (k+1) (fun n => deriv (f n)) := by
  induction hf with
  | zero k => exact (zero _).congr (Large.of_forall fun _ _ => by simp)
  | const c => exact (zero _).congr (Large.of_forall fun _ _ => by simp)
  | inv e v =>
    refine (((inv e v).mul (inv e v)).smul (-1)).congr ?_
    refine (factor_bound e v).mono fun n z h => ?_
    have hd : HasDerivAt (fun z => lineFactor e n z + v) 1 z :=
      ((hasDerivAt_id' z).add_const _).add_const _
    have hx : deriv (reciprocal e v n) z = -1 / (lineFactor e n z + v)^2 :=
      (hd.inv h.1).deriv
    rw [hx]
    simp [reciprocal,div_eq_mul_inv,pow_two]
  | add hf hg hi hj =>
    refine (hi.add hj).congr ((hf.analytic.and hg.analytic).mono fun n z ⟨hx,hy⟩ => ?_)
    exact (deriv_add hx.differentiableAt hy.differentiableAt).symm
  | @mul k l f g hf hg hi hj =>
    have h₀ := hi.mul hg
    have h₁ := hf.mul hj
    rw [Nat.succ_add] at h₀
    rw [←Nat.add_assoc] at h₁
    refine (h₀.add h₁).congr ((hf.analytic.and hg.analytic).mono fun n z ⟨hx,hy⟩ => ?_)
    exact (deriv_mul hx.differentiableAt hy.differentiableAt).symm
  | congr _ he hi =>
    exact hi.congr (he.locally.mono fun _ _ h => Filter.EventuallyEq.deriv_eq h)

lemma derivatives (hf : Fraction k f) (j : ℕ) :
    Fraction (k+j) (fun n => iteratedDeriv j (f n)) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    simp only [iteratedDeriv_succ,Nat.add_succ]
    exact ih.derivative

end Fraction

end Kpz.ThermalState.Fusion
