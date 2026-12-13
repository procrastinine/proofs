module

public import Kpz.Profile.WaveSquareWindowBounds

/-!
# Moments of the two-term expansion

Taking each polynomial on the product of the old rectangle and the
unit edge allows Fubini's theorem to be applied to the operator itself.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

namespace Disk.PolynomialMoments

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {u : Ω → E}

lemma neg (h : PolynomialMoments μ u) : PolynomialMoments μ (fun x => -u x) :=
  h.mono h.measurable.neg (.of_forall fun _ => (norm_neg _).le)

lemma scale {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [IsFiniteMeasure μ] (h : PolynomialMoments μ u) (c : 𝕜) :
    PolynomialMoments μ (fun x => c • u x) := by
  refine ((constant μ ‖c‖).mul h.norm).mono (h.measurable.const_smul c) ?_
  exact .of_forall fun _ => by rw [norm_smul,Real.norm_of_nonneg (by positivity)]

lemma remainder {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [IsFiniteMeasure μ]
    {B T J K : Ω → R} (hB : PolynomialMoments μ B) (hT : PolynomialMoments μ T)
    (hJ : PolynomialMoments μ J) (hK : PolynomialMoments μ K) (e : Bool) (r : ℝ) :
    PolynomialMoments μ (fun x => Cauchy.predict e r (B x) (T x) (J x) (K x)) := by
  have h₁ := (constant μ (1:R)).sub hB
  have hD : PolynomialMoments μ (fun x => Cauchy.firstVariation e (B x) (T x)) := by
    cases e
    · exact (hB.mul hT).mul h₁
    exact ((h₁.mul hT).mul hB).neg
  exact (((hB.mul hT).sub (hT.mul hB)).scale r).add
    (((((hB.mul hK).sub (hJ.mul hB)).add ((hT.mul hB).mul hT)).add
      ((hD.mul hT).sub (hT.mul hD))).scale (r^2))

lemma drift {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [IsFiniteMeasure μ]
    {A : Ω → R} (h : PolynomialMoments μ A) (n : ℕ) (e : Bool) (f : R) :
    PolynomialMoments μ (fun x => Cauchy.source n e f (A x)) := by
  have hf := constant μ f
  have h₂ := constant μ (f*f)
  have hb := (h.mul hf).mul h
  have hp := ((hb.mul hf).sub (hf.mul hb)).add (((h₂.mul h).sub (h.mul h₂)).scale (1/2:ℂ))
  have hc := (h.mul hf).sub (hf.mul h)
  have hs := ((hc.mul hf).sub (hf.mul hc)).scale (Cauchy.weight n/2)
  cases e
  · exact hp.add hs
  exact hp.neg.add hs

end Disk.PolynomialMoments

namespace Cauchy

open Disk Disk.Table Schur Square.Circle

variable {n : ℕ} {μ : Measure (Edge n)} [IsProbabilityMeasure μ]

lemma paint_moments {B : Edge n → MatrixAt n}
    (hb : ∀ i j, PolynomialMoments μ (fun X => B X i j)) (f : Op Space) :
    PolynomialMoments μ (fun X => paint f (B X)) := by
  let t (i j : Fin n) : ℂ →L[ℂ] Colours n (Op Space) :=
    ContinuousLinearMap.toSpanSingleton ℂ (Matrix.single i j f)
  refine (PolynomialMoments.sum Finset.univ fun i =>
    PolynomialMoments.sum Finset.univ fun j => (hb i j).linear (t i j)).congr ?_
  filter_upwards with X
  change (∑ i, ∑ j, B X i j • Matrix.single i j f) = _
  ext i j : 1
  simp [Matrix.sum_apply,Matrix.single_apply,paint,ite_and]

variable {ρ : Measure (Table n)} [IsProbabilityMeasure ρ]

lemma impulse_moments (h : IncrementLaw μ) (hg : Local ρ) (ha : ∀ᵐ A ∂ρ, A.Factorization)
    (K₀ : Op Space) (e : Bool) (r : ℝ) (f : Op Space) :
    PolynomialMoments (ρ.prod μ) (fun p => av (localChange e r f (rotor K₀ p.1) p.2)) := by
  have hT : PolynomialMoments μ (linearEdge f) :=
    paint_moments (jet_moments h.ready h.size_bound) f
  have hJ (b : Bool) : PolynomialMoments μ (secondEdge b f) :=
    paint_moments (bend_moments h.ready h.size_bound b) (f*f)
  exact (((rotor_moments hg ha K₀).pull measurePreserving_fst).remainder
    (hT.pull measurePreserving_snd) ((hJ e).pull measurePreserving_snd)
    ((hJ (!e)).neg.pull measurePreserving_snd) e r).linear av

end Cauchy

end Kpz.Profile.UniformColour.Certificate.Square
