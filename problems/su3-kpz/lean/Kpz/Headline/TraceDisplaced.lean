import Kpz.Headline.TraceShift
import Kpz.Headline.TraceDual
import Kpz.Headline.TraceDisplacedLaw

/-!
# A common test for displaced measurements

The law with translated labels on the lattice pairs with the classical
field translated by the same amount. Products of independently
sampled tests can therefore use one classical field and one lattice.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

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

def displace (b : ℝ) (h : Measurement u (shiftedField G b) A P T) :
    Measurement (displaced u b) G A P T := by
  refine ⟨h.index,h.G,h.heights,h.widths,h.rapidities.add_const _,h.active,h.sign,
    h.small,h.id,?_,h.joint,h.unit,h.skipped,h.forward,h.backward,h.exponent⟩
  intro a
  have hs : (fun x => ((displaced u b).l x).v) ⁻¹' {a} =
      (fun x => (u.l x).v) ⁻¹' {a-b} := by
    ext y
    exact (eq_sub_iff_add_eq).symm
  rw [hs]
  exact h.diffuse _

variable {δ : ℝ}

lemma displaced_dual (J : JointRows hS q Q κ) (hf : Version D F G) (w : Cell.Window C d B ε N)
    (hR : 2 ≤ N^δ) (hD : 16*d*B ≤ H) (he : 2/ε ≤ N^δ) (hb : |b| ≤ 1) (x t : ℝ) :
    Measurable (displacedMean J w.bounds w.positive N x t b) ∧
      Dual (Cell.Mark d) G J (signal C (shiftedField G b) ε x t)
        (pull N (displacedMean J w.bounds w.positive N x t b))
        N δ (2*(H*((1+|x|+|t|)/ε)^6)) := by
  have hr := displaced_realization J w hR hD he hb x t
  have h := hf.translate b
  exact ⟨quantum_measurable hr.measurable,
    _,_,_,_,_,displace b (strip h.measurable h.unit w x t),hr,strip_mean h w x t,rfl⟩

omit [NeZero (d-1)] in
/-- An unused list can keep its original labels and intensity with no
active marks, preserving all separation and measurability estimates. -/
lemma Dual.blank {f : Ω → ℂ} {g : ℝ × Y → ℂ} (h : Dual X G J f g N δ R) :
    Dual X G J 1 1 N δ R := by
  obtain ⟨v,A,P,T,V,m,hv,_,_⟩ := h
  let w := {v with B := ∅}
  let hm : Measurement w G 0 0 0 := by
    refine ⟨m.index,fun _ _ => 1,m.heights,m.widths,m.rapidities,MeasurableSet.empty,
      m.sign,m.small,m.id,m.diffuse,measurable_const,fun _ _ => norm_one,fun _ _ _ => rfl,
      fun _ hu => False.elim hu,fun _ hu => False.elim hu,?_⟩
    intro y
    simp [sampleProduct]
  obtain ⟨A',W,hM,hs,hw,_⟩ := hv.matching
  have hV : w.Realization J (fun _ _ => 1) N (N^δ) R := by
    refine ⟨hv.heights,hv.widths,hv.small,MeasurableSet.empty,measurable_const,
      fun _ _ => norm_one,∅,W,?_,hs,hw,fun _ _ => Iff.rfl⟩
    exact ⟨hM.upper,hM.lower,hM.sign,fun _ hu => False.elim hu,
      fun _ hu => False.elim hu,fun _ _ => .of_forall fun _ => rfl⟩
  refine ⟨_,_,_,_,_,hm,hV,?_,?_⟩
  · funext y
    rw [Measurement.mean,hm.exponent]
    simp
  · funext p
    simp [pull,SignedLaw.mean,meanProduct,sampleProduct]

end Correlation

end Kpz.Headline.Static
