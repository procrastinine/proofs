module

public import Kpz.Profile.WaveUniformRayMoments
public import Kpz.Profile.WaveSquareIsometry

/-!
# Uniform lines and volume increments

Unitary invariance is enough for the distribution of every
projected mass on a fixed plane. A column independent of the
previous frame can thus be appended to its transport.
-/

@[expose] public section

noncomputable section

open Matrix ProbabilityTheory MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {n k : ℕ} {X : Ξ → Fin n → ℂ}

theorem FrameLaw.of_unitary (h : Square.UnitaryLaw ν X) : FrameLaw ν X :=
  fun _ ha V hv => Square.BetaLaw.of_isometry h V hv ha

theorem Track.next_unitary {V W : Ξ → PairFrame n k} {a t : ℝ} {G : Ξ → SquareMatrix n}
    (prev : Track ν V a G t) (h : Square.UnitaryLaw ν X)
    (hm : Measurable (weighted V a G t)) (hw : ∀ i j, Measurable (fun ξ => W ξ i j))
    (hc : ∀ᵐ ξ ∂ν, Carries (G ξ) (V ξ) (W ξ))
    (hind : IndepFun (input (weighted V a G t) W) X ν)
    {z : ℂ} (hs : Fine n k z.re) :
    Track ν V a (fun ξ => site (rayOf (X ξ)) z * G ξ) (t + clock n z.re) :=
  prev.next_fresh (.of_unitary h) hm hw hc h.measurable h.unit hind hs

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
