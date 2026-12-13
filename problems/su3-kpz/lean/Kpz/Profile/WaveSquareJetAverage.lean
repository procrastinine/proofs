import Kpz.Profile.WaveSegmentLeading
import Kpz.Profile.WaveSquareJetApply
import Kpz.Profile.WaveSquareContourMean
import Kpz.Profile.WaveSquareJetMeasurable
import Kpz.Profile.WaveSquareAuxiliary

/-!
# Integration of the leading variation on two coupled rectangles

The input increment is independent of both rectangles. Their joint law
need not be a product, since the high moment estimate applies separately
to each of the three matrix factors.
-/

noncomputable section

open MeasureTheory Real Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement

open Square Square.Disk Square.Disk.Table Square.Rotation

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {l L : ℝ}

private lemma joint_wave {A : Ω → Table n} (hA : Measurable A) (e : Bool) :
    Coefficients (fun p : Ω × ℂ => wave e (A p.1) p.2) := by
  apply loop_coefficients (hA.comp measurable_fst)
  cases e
  · exact measurable_snd
  · exact measurable_snd.inv

private lemma scalar_measurable {A V : Ω → Table n} (hA : Measurable A)
    (hV : Measurable V) (e : Bool) (a b : ℂ) :
    Measurable (Function.uncurry fun (p : Edge n × Ω) z =>
      normalized (loop 1 b (A p.2) * (loop 1 a (A p.2))⁻¹ *
        wave e (V p.2) z * jet p.1 * (wave e (V p.2) z)⁻¹)) := by
  let f : (Edge n × Ω) × ℂ → Ω := fun p => p.1.2
  have hf : Measurable f := measurable_fst.snd
  have hb := loop_coefficients (hA.comp hf) (measurable_const (a := b))
  have ha := loop_coefficients (hA.comp hf) (measurable_const (a := a))
  have hv := (joint_wave hV e).along (hf.prodMk measurable_snd)
  have hj := (jet_coefficients (n:=n)).along
    (show Measurable (fun p : (Edge n × Ω) × ℂ => p.1.1) from measurable_fst.fst)
  exact ((((hb.mul ha.inv).mul hv).mul hj).mul hv.inv).normalized_measurable

private lemma high_on_square [NeZero n] (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ L) {a : ℂ} (ha : |a.im| ≤ thickness L)
    {A : Ω → Table n} (hm : MeasurePreserving A μ (distributionAt n l)) :
    High μ L (extreme ∘ (fun x => loop 1 (spectral 1 a) (A x))) := by
  obtain ⟨_,_,hr,hs⟩ := Angular.arc_size hL
  obtain ⟨hd,ha⟩ := annulus hL hl₀ hl₁ (ha.trans (hs.trans hr))
  have hg := (norm_law n hl₀).high hL hn hl₀ (spectral_ne 1 a) hd ha
  exact hg.pull hm (Coefficients.continuous (loop_continuous _ _)).extreme_measurable

theorem lead_mean (n : ℕ) [NeZero n] {l L t : ℝ} (hL : 10^27 ≤ L)
    (hn : L^9 ≤ n) (hl₀ : 0 ≤ l) (hl₁ : l ≤ L) (ht : 0 ≤ t) (ht' : t ≤ l)
    (e : Bool) (a b : ℂ) (ha : |a.im| ≤ thickness L) (hb : |b.im| ≤ thickness L)
    (hi : Integrable (Square.lengthOn (Table.loop 1) b) (distributionAt n l))
    (hs : (∫ A, Square.lengthOn (Table.loop 1) b A ∂distributionAt n l) ≤
      10^4 * L * Real.log L)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A V : Ω → Table n) (hm : MeasurePreserving A μ (distributionAt n l))
    (hv : MeasurePreserving V μ (timed n (update (fun _ => l) e t))) :
    ∃ R : ℝ, Real.exp (1/(100*L)) ≤ R ∧ R ≤ 100*L ∧ ∀ c : ℂ,
      ‖c‖ ≤ Real.exp (thickness L) →
      let F := fun p : Edge n × Ω =>
        ‖lead c R (bridge e (A p.2) (A p.2) (atEdge e (spectral 1 a))
          (atEdge e (spectral 1 b))) (wave e (V p.2)) p.1‖^2
      Integrable F ((axisLaw n 1).prod μ) ∧
        (∫ p, F p ∂(axisLaw n 1).prod μ) ≤ (6*(Real.log L*Variation.scale L n))^2 := by
  obtain ⟨R,hr,hR,haux⟩ := auxiliary_high n hL hn hl₀ hl₁ ht ht' e
  refine ⟨R,hr,hR,fun c hc => ?_⟩
  let F := fun (p : Edge n × Ω) z =>
    normalized (loop 1 (spectral 1 b) (A p.2) * (loop 1 (spectral 1 a) (A p.2))⁻¹ *
      wave e (V p.2) z * jet p.1 * (wave e (V p.2) z)⁻¹)
  have he (z : ℂ) (hz : ‖z‖ = R) :
      Integrable (fun p => ‖F p z‖^2) ((axisLaw n 1).prod μ) ∧
        (∫ p, ‖F p z‖^2 ∂(axisLaw n 1).prod μ) ≤ (Variation.scale L n)^2 := by
    have hx := (haux z hz).pull hv
      (Coefficients.continuous (loop_continuous _ _)).extreme_measurable
    have hy := high_on_square hL hn hl₀ hl₁ ha hm
    have hw := high_on_square hL hn hl₀ hl₁ hb hm
    rw [← hm.map_eq] at hi hs
    rw [integral_map hm.measurable.aemeasurable hi.aestronglyMeasurable] at hs
    exact variance_jet n (V := fun p => wave e (V p) z)
      (A := fun p => loop 1 (spectral 1 a) (A p))
      (B := fun p => loop 1 (spectral 1 b) (A p)) hL hn
      (loop_coefficients hv.measurable (measurable_const (a := atEdge e z))).entry
      (loop_coefficients hm.measurable (measurable_const (a := spectral 1 a))).entry
      (loop_coefficients hm.measurable (measurable_const (a := spectral 1 b))).entry
      hx hy hw (hi.comp_measurable hm.measurable) hs
  have hn' : 0 ≤ Variation.scale L n := by
    have hp := cap_pos (lt_of_lt_of_le (by norm_num) hL)
    unfold Variation.scale
    positivity
  have hp := Contour.averaged (μ := (axisLaw n 1).prod μ) hL hr hc hn' F
    (scalar_measurable hm.measurable hv.measurable e (spectral 1 a) (spectral 1 b))
    (fun z hz => (he z hz).1) (fun z hz => (he z hz).2)
  simpa only [lead,bridge,wave,atEdge_twice,F,← mul_assoc] using hp

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement
