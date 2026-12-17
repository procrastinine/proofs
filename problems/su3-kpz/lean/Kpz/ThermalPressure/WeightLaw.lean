import Kpz.ThermalPressure.GreenWeights

/-!
# Cancellation of the leading coefficient for linear combinations of weights
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


/-- The physical weight is the r-th rapidity derivative of F.
The coefficient J multiplies that same derivative of 2π times the
fundamental Green function. -/
structure WeightLaw (P F : Family d) (r : ℕ) (J : ℂ) : Prop where
  probability : ProbabilityBound P
  regular : SmoothAxis P
  smooth : SmoothAxis F
  expansion : GreenExpansion F J
  balance : GreenBalance P (species F r)

variable {F G P Q : Family d} {J K : ℂ} {r : ℕ}

lemma GreenBalance.congr (h : GreenBalance P F)
    (hp : ∀ i (u : ℝ), P i u = Q i u) (hf : ∀ i (u : ℝ), F i u = G i u) :
    GreenBalance Q G := by
  obtain ⟨X,hx,ha,hb⟩ := h
  refine ⟨X,hx,ha.mono fun i u e => e.trans (hf i u),hb.mono ?_⟩
  intro i u he
  rw [he]
  simp only [greenDrift,hor,ver,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,
    Pi.add_apply,Pi.smul_apply,hp,hf]

namespace WeightLaw

lemma add (h : WeightLaw P F r J) (g : WeightLaw P G r K) :
    WeightLaw P (F+G) r (J+K) := by
  refine ⟨h.probability,h.regular,fun i u => (h.smooth i u).add (g.smooth i u),
    h.expansion.add g.expansion,(h.balance.add g.balance).congr (fun _ _ => rfl) ?_⟩
  exact fun i u => (iteratedDeriv_add (n:=r)
    (h.smooth i u).contDiffAt (g.smooth i u).contDiffAt).symm

lemma smul (h : WeightLaw P F r J) (c : ℂ) : WeightLaw P (c • F) r (c*J) := by
  refine ⟨h.probability,h.regular,h.smooth.smul _,h.expansion.smul c,
    (h.balance.smul c).congr (fun _ _ => rfl) ?_⟩
  exact fun i u => (iteratedDeriv_const_smul (n:=r) (h.smooth i u).contDiffAt c).symm

lemma asymptotic (h : WeightLaw P F r J) :
    AxisBound 1 (4+r) (species F r - J • species greenFamily r) ∧
    AxisBound 0 (4+r) (forward (species F r - J • species greenFamily r)) :=
  h.expansion.asymptotic h.smooth r

lemma vacancy (h : WeightLaw P F r J) :
    AxisBound 1 (4+r) ((1-P)*species F r - J • species greenFamily r) ∧
    AxisBound 0 (4+r) (forward ((1-P)*species F r - J • species greenFamily r)) :=
  h.expansion.vacancy h.smooth h.probability r

lemma drift (h : WeightLaw P F r J) :
    AxisBound 2 (6+r) (greenDrift P (species F r)) :=
  h.expansion.drift h.smooth h.regular r h.balance

lemma cancellation (h : WeightLaw P F r 0) :
    AxisBound 1 (6+r) (greenDrift P (species F r)) :=
  h.expansion.cancel h.smooth h.regular r h.balance

end WeightLaw


end Kpz.ThermalPressure
