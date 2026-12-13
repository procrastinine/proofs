import Kpz.Headline.TraceMixed
import Kpz.Profile.ScatterGaugeWindowLaw

/-!
# A moving measurement window

A translation by at most one in the scaled rapidity leaves all the
width and sign constraints intact. Testing the original tails at half
the separation scale pays for this translation, so the same coupling
works with twice the budget.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y}
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Correlation

open Kpz.Profile.Cut.JointRows


variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {b x t R N H B ε : ℝ} {C : Cutoff}

def displaced (u : SignedLaw X) (b : ℝ) : SignedLaw X :=
  {u with l := fun y => ⟨(u.l y).v+b,(u.l y).r,(u.l y).positive⟩}

omit [Nonempty X] in
private lemma shifted_bounds {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {v : X → ℝ} {W : Set X} {L : ℝ} (h : MarkBounds r ν v W N (R/2) L)
    (hn : 0 < N) (hR : 2 ≤ R) (hb : |b| ≤ 1) :
    MarkBounds r ν (fun x => v x + b) W N R (2*L) := by
  have hr : 0 < R := by linarith
  have hL : 0 ≤ L := (NNReal.coe_nonneg _).trans h.count_le
  have h₁ : L ≤ 2*L := by linarith
  refine ⟨h.rapidity.add_const b,h.unmatched,h.count_le.trans h₁,
    h.unmatched_le.trans (div_le_div_of_nonneg_right h₁ hn.le),?_,fun a => ?_⟩
  · rw [show 2*L/R = L/(R/2) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (NNReal.coe_nonneg _))
      h.large_le
    intro y hy
    change R < |v y + b| at hy
    change R/2 < |v y|
    linarith [abs_add_le (v y) b]
  rw [show 2*L/R = L/(R/2) by ring]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (NNReal.coe_nonneg _))
    (h.interval_le (a-b))
  intro y hy
  change |a-(v y+b)| < 1/R at hy
  change |a-b-v y| < 1/(R/2)
  rw [show a-b-v y = a-(v y+b) by ring]
  exact hy.trans_le (one_div_le_one_div_of_le (by linarith) (by linarith))

def displacedField (J : JointRows hS q Q κ) (C : Cutoff) (he : 0 < ε) (N x t b : ℝ) :=
  J.field (under (quantumRate C d ε N x t)) (markIndex he N)
    (fun y => N*(rapidity y+b))

def displacedMean (J : JointRows hS q Q κ) (hb : UniformBounds C d B) (he : 0 < ε)
    (N x t b : ℝ) :=
  (windowLaw C d hb.one he x t).mean (displacedField J C he N x t b)

lemma displaced_realization (J : JointRows hS q Q κ) (w : Cell.Window C d B ε N)
    (hR : 2 ≤ R) (hD : 16*d*B ≤ H) (he : 2/ε ≤ R) (hb : |b| ≤ 1) (x t : ℝ) :
    (displaced (windowLaw C d w.bounds.one w.positive x t) b).Realization J
      (displacedField J C w.positive N x t b) N R (2*(H*((1+|x|+|t|)/ε)^6)) := by
  let v := w.distribution Q (by linarith : 0 < R/2) hD x t
  let y : Cell.Mark d → RowLabel := fun z => ⟨(v.l z).v+b,(v.l z).r,(v.l z).positive⟩
  let Ψ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ =>
    ∫ s, classicalSample v.B v.P v.a y Q s ∂sampleLaw v.r v.ν
  have hm := shifted_bounds v.marks w.scale hR hb
  let v' : CoupledDistribution (Cell.Mark d) Q Ψ 6 (2*H) N ε R x t :=
    {v with l := y, marks := by rw [mul_assoc (2:ℝ)]; exact hm, classical_law := rfl}
  refine ⟨v.heights,v.widths,v.small,v.active,J.marked_measurable v',J.marked_unit v',
    v.A,v.W,J.marked_action v',hm,?_,v.matched⟩
  intro z hz
  have hu := mul_le_mul_of_nonneg_left (v.band z hz).1 (by linarith : 0 ≤ R)
  change 1 ≤ R*(v.l z).r
  linarith only [hu,(div_le_iff₀ w.positive).mp he]

end Correlation
end Kpz.Headline.Static
