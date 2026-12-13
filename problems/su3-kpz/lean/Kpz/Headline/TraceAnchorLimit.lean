import Kpz.Headline.TraceAnchor
import Kpz.Headline.TraceAdjacent

/-!
# Marked products tested against finitely many fixed rapidities

The rapidities in a Poisson sample avoid any prescribed finite set
almost surely. The finite product isometry therefore applies even when
we compare each sample with the same fixed test.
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
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Anchor

open Kpz.Profile.Cut.JointRows

omit [NeZero d] [NeZero (d-1)] in
lemma vacant (h : Measurement u F A P T) (a : ℝ) :
    ∀ᵐ s ∂sampleLaw u.ρ.mass u.ρ.normalize,
      ∀ i, (sampleMarks u.l s i).v ≠ a := by
  let U := (fun x => (u.l x).v) ⁻¹' {a}
  have hU : MeasurableSet U := h.rapidities (measurableSet_singleton a)
  have hb := sample_excluded u.ρ.mass (u.ρ.normalize : Measure X) hU
    (MeasurableSet.empty : MeasurableSet (∅ : Set (X × X)))
  rw [show (u.ρ.mass:ℝ) * (u.ρ.normalize : Measure X).real U = 0 from h.diffuse a] at hb
  simp only [measureReal_empty,mul_zero,add_zero] at hb
  have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm hb measureReal_nonneg)
  refine ae_iff.mpr (measure_mono_null (fun s hs => ?_) hz)
  change ¬ ∀ i, (sampleMarks u.l s i).v ≠ a at hs
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  exact Or.inl ⟨i.val,i.isLt,hi⟩

def cost (μ : Measure Ω) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (h : Measurement u F A P T) (B : Board d) (s : Sample X) :=
  ∫ y, ‖sampleProduct (h.G y) s-word B F y‖^2 ∂μ

lemma word_measurable (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (B : Board d) : Measurable (word B F) :=
  signal_measurable (fun _z => (hm 0).comp (measurable_id.prodMk measurable_const)) _ _

lemma joint (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (h : Measurement u F A P T) (B : Board d) :
    Measurable (fun z : Sample X × Ω => ‖sampleProduct (h.G z.2) z.1-word B F z.2‖^2) :=
  ((joint_sampleProduct h.joint).sub ((word_measurable hm B).comp measurable_snd)).norm.pow_const _

lemma cost_measurable {μ : Measure Ω} [SFinite μ]
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (h : Measurement u F A P T) (B : Board d) :
    Measurable (cost μ F h B) :=
  (joint hm h B).stronglyMeasurable.integral_prod_right'.measurable

theorem quantum_limit {C : Cutoff} {b e K : ℝ} (J : JointRows hS q Q κ)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hi : Isometry D F Q)
    (w : Cell.Window C d b e K) (x : ℝ) (B : Board d) :
    let u := windowLaw C d w.bounds.one w.positive x 0
    let h := strip hm hu w x 0
    ∀ᵐ s ∂sampleLaw u.ρ.mass u.ρ.normalize,
      Integrable (fun y => ‖sampleProduct (h.G y) s-word B F y‖^2) D.ν ∧
      Tendsto (fun N => cost (momentumMeasure ⊗ₘ chartKernel κ N) (modes J N)
        (strip (modes_measurable J N) (modes_unit J N) w x 0) B s) atTop
        (𝓝 (cost D.ν F h B s)) := by
  intro u h
  have ha : ∀ᵐ s ∂sampleLaw u.ρ.mass u.ρ.normalize,
      ∀ j, ∀ i, (sampleMarks u.l s i).v ≠ (B.s j).v :=
    ae_all_iff.mpr fun j => vacant h _
  filter_upwards [distinct_sample h.rapidities h.diffuse,ha] with s hs hB
  have hn := distinct (signedLists_nodup u.B u.P s) (List.nodup_append.mp B.rect.distinct).1
  have hr := joined hs B.injective (fun i j => hB j i)
  have hw := widths (r := sampleMarks u.l s) (fun _ => h.small _) B.widths
  let a := Fin.append (sampleMarks h.index s) (fun _ : Fin B.count => 0)
  obtain ⟨hf,hg⟩ := hi _ a _ _ _ hn hr hw
  refine ⟨hf.congr (.of_forall (distance_word h hu s B)),?_⟩
  have he : cost D.ν F h B s = _ := (integral_congr_ae
    (.of_forall (distance_word h hu s B))).symm.trans hg
  rw [he]
  refine (chart_limit J a hn hr hw).congr' (.of_forall fun N => ?_)
  exact integral_congr_ae (.of_forall
    (distance_word (strip (modes_measurable J N) (modes_unit J N) w x 0)
      (modes_unit J N) s B))

end Anchor

end Kpz.Headline.Static
