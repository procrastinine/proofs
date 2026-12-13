import Kpz.Profile.WaveUniformGridSecant

/-!
# Recognizing the two phases on the grid

The exponent of the difference of the two clocks is unchanged
when a common phase is removed. What remains is one positive
reading at the fine step and two negative readings whose
durations add to the positive duration.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}

open Kpz.Profile.UniformColour.Certificate.Segment Filter Set
open scoped Topology

variable {x : ℝ}


variable {S : Sampling n x}

def phasePair (D : Cut Ω) {d : ℝ} (S : Sampling d x) :=
  displacement D (fineStep d) (finishTime d x+S.r*S.s) -
    displacement D (middleStep d) (finishTime d x) * displacement D 0 (S.r*S.s)

lemma phasePair_norm {d : ℝ} (S : Sampling d x) (hp : ∀ t, Measurable (D.p t)) :
    lpNorm (phasePair D S) 2 D.ν =
      lpNorm (basePhase D d x - Clock.centre D (middleStep d/2) (middleStep d) x) 2 D.ν := by
  have hm (u t : ℝ) : Measurable (displacement D u t) := by
    unfold displacement phase
    fun_prop
  have ha : Measurable (phasePair D S) :=
    (hm _ _).sub ((hm _ _).mul (hm _ _))
  have hb : Measurable (basePhase D d x - Clock.centre D (middleStep d/2) (middleStep d) x) := by
    refine Measurable.sub ?_ ?_
    · unfold basePhase Cut.slope phase
      fun_prop
    unfold Clock.centre phase
    fun_prop
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_norm_ae ha.aestronglyMeasurable hb.aestronglyMeasurable
    (.of_forall fun y => pointwise S y)
where
  pointwise {d x : ℝ} (S : Sampling d x) (y : Ω) :
      ‖phasePair D S y‖ = ‖(basePhase D d x - Clock.centre D (middleStep d/2) (middleStep d) x) y‖ := by
    have he (a b : ℝ) : phase a * phase b = phase (a+b) := by
      simp [phase,Complex.exp_add,mul_add]
    simp only [phasePair,Pi.sub_apply,Pi.mul_apply,displacement,he,basePhase,Clock.centre,
      show middleStep d/2+middleStep d/2 = middleStep d by ring,sub_self,Cut.slope]
    rw [phase_sub,phase_sub]
    apply congrArg (fun t => ‖1 - phase t‖)
    rw [← S.balance]
    unfold finishTime
    ring

def panelError {d : ℝ} (S : Sampling d x) (δ : ℝ) :=
  (δ+δ+S.r*(δ+δ))+(δ+δ+S.r*(δ+δ))

omit [NeZero n] in
theorem Panel.phase (P : BoardAt D F n S δ) (hf : Regular D.ν F)
    (hp : ∀ t, Measurable (D.p t)) :
    Close D.ν (signal F P.s P.upper - signal F P.s P.lower)
      (phasePair D S) (panelError S δ) := by
  have h₁ := Passage.steps P.A P.along hf hp (below S)
  have h₂ := Passage.steps P.B P.across hf hp (below S)
  have hu := P.lastA.append h₁ hf hp
  have hv := P.lastB.close.multiply h₂.close (signal_measurable hf.measurable _ _)
    (signal_unit hf.unit _ _) (by unfold displacement UniformColour.phase; fun_prop)
    (fun _ => Complex.norm_exp_I_mul_ofReal _)
  rw [← signal_append] at hv
  exact hu.close.sub hv

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
