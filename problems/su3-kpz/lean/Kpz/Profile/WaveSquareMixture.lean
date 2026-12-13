module

public import Kpz.Profile.WaveSquareHaar
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Averaging the coordinate law

Suppose that for each fixed rotation a statistic has the same
distribution, and that for almost every sample the rotated statistic
has a fixed beta law. Fubini then gives this beta law for the statistic
itself. This avoids any measurable selection of complementary bases.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Z : Ω → Ξ → ℝ} {Y : Ω → ℝ} {a D : ℕ}

omit [IsProbabilityMeasure μ] in
theorem BetaLaw.congr {T : Ω → ℝ} (h : BetaLaw μ Y a D) (hm : Measurable T)
    (he : Y =ᵐ[μ] T) : BetaLaw μ T a D := by
  refine ⟨h.positive,h.size,hm,fun ha => ?_,fun hd => ?_⟩
  · exact he.symm.trans (h.full ha)
  rw [← Measure.map_congr he,h.distribution hd]

theorem BetaLaw.average (hm : Measurable Y) (hz : Measurable (Function.uncurry Z))
    (he : ∀ ξ, μ.map (fun ω => Z ω ξ) = μ.map Y)
    (hb : ∀ᵐ ω ∂μ, BetaLaw ν (Z ω) a D) : BetaLaw μ Y a D := by
  have eqn (s : Set ℝ) (hs : MeasurableSet s) :
      μ (Y ⁻¹' s) = ∫⁻ ω, ν ((Z ω) ⁻¹' s) ∂μ := by
    let t := Function.uncurry Z ⁻¹' s
    have ht : MeasurableSet t := hz hs
    have hh := (Measure.prod_apply (μ:=μ) (ν:=ν) ht).symm.trans (Measure.prod_apply_symm ht)
    symm
    apply hh.trans
    have hξ (ξ) : μ ((fun ω => (ω,ξ)) ⁻¹' t) = μ (Y ⁻¹' s) := by
      have hz' : Measurable (fun ω => Z ω ξ) :=
        hz.comp (measurable_id.prodMk measurable_const)
      change μ ((fun ω => Z ω ξ) ⁻¹' s) = _
      rw [← Measure.map_apply hz' hs,he ξ,Measure.map_apply hm hs]
    simp_rw [hξ]
    simp
  obtain ⟨ω,hω⟩ := hb.exists
  refine ⟨hω.positive,hω.size,hm,fun ha => ?_,fun hd => ?_⟩
  · apply ae_iff.mpr
    change μ (Y ⁻¹' ({1} : Set ℝ)ᶜ) = 0
    rw [eqn _ (measurableSet_singleton _).compl]
    have ht : (fun ω => ν ((Z ω) ⁻¹' ({1} : Set ℝ)ᶜ)) =ᵐ[μ] fun _ => 0 :=
      hb.mono fun _ h => ae_iff.mp (h.full ha)
    rw [lintegral_congr_ae ht]
    simp
  ext s hs
  rw [Measure.map_apply hm hs,eqn s hs]
  have ht : ∀ᵐ ω ∂μ, ν ((Z ω) ⁻¹' s) = ProbabilityTheory.betaMeasure a ((D:ℝ)-a) s := by
    filter_upwards [hb] with ω h
    rw [← Measure.map_apply h.measurable hs,h.distribution hd]
  rw [lintegral_congr_ae ht]
  simp

end Kpz.Profile.UniformColour.Certificate.Square

