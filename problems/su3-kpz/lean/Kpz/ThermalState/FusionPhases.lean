import Kpz.ThermalState.FusionSpectral

/-!
# Rectangular phases on and beyond the regular strip
-/

noncomputable section

open Matrix Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.Operator Topology

namespace Kpz.ThermalState.Fusion

variable {J I : Type*} [Fintype J] [Fintype I]
variable {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
variable {N : ℕ} {G : LieAlg N} {A : Rep G α} {B : Rep G γ}


open Kpz.Profile.Cut

def RegularPoint (z : ℂ) := z.re ≠ 0 ∨ Jet.Strip.inside z

def rationalPhase (x : ℝ) (z : ℂ) : ℂ := (z + tip*x)/(z - tip*x)

def rawComplex (C : Coordinates J I) (z : ℂ) (j : J) :=
  ∏ i, ∏ n ∈ Finset.range (C.pos j i), rationalPhase (C.diff i n) z

def spectralGate (P : PairSpectrum A B J) (C : Coordinates J I) (z : ℂ) :=
  P.op (rawComplex C z)

def Phases (C : Coordinates J I) : Prop :=
  ∀ j i, ∀ n < C.pos j i, ∃ k : ℤ, 2 ≤ k ∧ C.diff i n = -(k:ℝ)

def gapIndex (C : Coordinates J I) (i : I) (n : ℕ) : ℤ := ⌊-C.diff i n⌋

variable {C : Coordinates J I} {z : ℂ}

omit [Fintype I] [Fintype J] in
lemma Phases.gap (h : Phases C) (j : J) (i : I) (n : ℕ) (hn : n < C.pos j i) :
    2 ≤ gapIndex C i n ∧ C.diff i n = -(gapIndex C i n:ℝ) := by
  obtain ⟨k,hk,he⟩ := h j i n hn
  simp [gapIndex,he,hk]

lemma RegularPoint.nonzero (hz : RegularPoint z) {k : ℤ} (hk : 2 ≤ k) :
    z - tip*k ≠ 0 ∧ z + tip*k ≠ 0 := by
  have he : (2:ℝ) ≤ k := by exact_mod_cast hk
  rcases hz with hz|hz
  · constructor <;> intro h <;> apply hz <;>
      simpa [tip] using congrArg Complex.re h
  obtain ⟨hl,hr⟩ := abs_le.mp (show |z.im| ≤ 1/2 from hz)
  constructor <;> intro h <;> have him := congrArg Complex.im h <;>
    simp [tip] at him <;> linarith

lemma phase_negative (k : ℤ) :
    rationalPhase (-(k:ℝ)) = fun z => (z - tip*k)/(z + tip*k) := by
  funext z
  simp [rationalPhase,sub_eq_add_neg]

lemma RegularPoint.phase (hz : RegularPoint z) {k : ℤ} (hk : 2 ≤ k) :
    rationalPhase (-(k:ℝ)) z ≠ 0 ∧ AnalyticAt ℂ (rationalPhase (-(k:ℝ))) z := by
  rw [phase_negative]
  obtain ⟨hl,hr⟩ := hz.nonzero hk
  have h₁ : AnalyticAt ℂ (fun w => w-tip*k) z := analyticAt_id.sub analyticAt_const
  have h₂ : AnalyticAt ℂ (fun w => w+tip*k) z := analyticAt_id.add analyticAt_const
  exact ⟨div_ne_zero hl hr,h₁.div h₂ hr⟩

lemma RegularPoint.log (hz : RegularPoint z) {k : ℤ} (hk : 2 ≤ k) :
    Complex.I * logDeriv (rationalPhase (-(k:ℝ))) z = - read z (atom k) := by
  obtain ⟨hl,hr⟩ := hz.nonzero hk
  have h₁ := (hasDerivAt_id' z).sub_const (tip*k)
  have h₂ := (hasDerivAt_id' z).add_const (tip*k)
  rw [phase_negative,show (fun w : ℂ => (w-tip*k)/(w+tip*k)) =
      ((fun w : ℂ => w-tip*k)/(fun w => w+tip*k)) from rfl,
    logDeriv_div z hl hr h₁.differentiableAt h₂.differentiableAt,logDeriv_apply,
    logDeriv_apply,h₁.deriv,h₂.deriv,read_atom,pairPhase,phaseDerivative,phaseDerivative]
  unfold tip
  push_cast;ring

omit [Fintype J] in
lemma raw_real (C : Coordinates J I) (u : ℝ) : rawComplex C u = C.raw u := rfl

omit [Fintype J] in
lemma raw_labels (C : Coordinates J I) (r : J) (hr : ∀ i, C.pos r i = 0) (u : ℝ) :
    rawComplex C u = C.labels r u := by
  rw [raw_real]
  funext j
  simp [Coordinates.labels,Coordinates.raw,hr]

end Kpz.ThermalState.Fusion
