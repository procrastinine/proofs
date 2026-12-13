import Kpz.Profile.WaveStepLp
import Kpz.Profile.WaveStepSobolev

/-!
# Strong convergence in Lʳ and fractional Sobolev spaces

For every real representative of the limiting step, a single positive
exponent controls all finite Lʳ norms with r at least two. The same
exponent controls the fractional Sobolev norms below order one half
and the responses against tests of conjugate exponent.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

variable {T : ℝ → ℝ} {s δ B : ℝ}

def SobolevBound (f : ℝ → ℝ) (s E : ℝ) : Prop :=
  ∃ u : Signal, (⇑u =ᵐ[volume] fun x => (f x : ℂ)) ∧
    Integrable (sobolevEnergy (𝓕⁻ u) s) ∧
    Real.sqrt (∫ ξ, sobolevEnergy (𝓕⁻ u) s ξ) ≤ E

lemma sobolev_rate (hs : 0 ≤ s) (hs' : s < 1/2) (hδ : 0 < δ) (hB : 0 < B)
    {t : ℝ} (ht : 1 ≤ |t|) {f : ℝ → ℝ} {w : Signal}
    (hw : ⇑(𝓕 w : Signal) =ᵐ[volume] fun x => (f x : ℂ))
    (hb : ∀ᵐ ξ, ‖w ξ‖ ≤ B*|ξ|/(|t|^(δ/2))^2 ∧ |ξ| * ‖w ξ‖ ≤ B) :
    SobolevBound f s (Real.sqrt (sobolevFactor B s) * |t|^(-δ*(1-2*s)/4)) := by
  have ht' := zero_lt_one.trans_le ht
  have hL : 1 ≤ |t|^(δ/2) := Real.one_le_rpow ht (by positivity)
  obtain ⟨hi,he⟩ := sobolev_bound hL hs hs' w hb
  refine ⟨𝓕 w,hw,?_⟩
  rw [fourierInv_fourier_eq]
  refine ⟨hi,(Real.sqrt_le_sqrt he).trans_eq ?_⟩
  rw [Real.sqrt_mul (sobolevFactor_pos hB hs hs').le,Real.sqrt_eq_rpow ((|t|^(δ/2))^_),
    ← Real.rpow_mul ht'.le,← Real.rpow_mul ht'.le,show δ/2 * -(1-2*s)*(1/2) =
      -δ*(1-2*s)/4 by ring]

structure Convergence (q : Matrix (Fin d) (Fin d) ℂ) (T : ℝ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  lp : ∀ r : ℝ, 2 ≤ r → ∃ C : ℝ, 0 < C ∧
    (∀ t : ℝ, t ≠ 0 → eLpNorm (finite q t - T) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (C * |t|^(-δ/(2*r)))) ∧ Tests q T δ r C
  sobolev : ∀ s : ℝ, 0 ≤ s → s < 1/2 → ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 1 ≤ |t| → SobolevBound (finite q t - T) s (C * |t|^(-δ*(1-2*s)/4))

theorem convergence (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hT : Represents G T) :
    ∃ δ : ℝ, Convergence q T δ := by
  obtain ⟨u,hu,hT⟩ := hT
  have hg := density_memLp h hd hH h0 ht
  have hu' : hg.toLp _ = u := Lp.ext (hg.coeFn_toLp.trans hu.symm)
  obtain ⟨δ,B,hδ,hB,he⟩ := spectrum_rate h hd hH h0 ht hg
  let w (t : ℝ) : Signal := 𝓕⁻ ((finite_memLp hH h0 ht t).toLp _) - u
  have hw (t : ℝ) : ⇑(𝓕 (w t) : Signal) =ᵐ[volume] fun x => ((finite q t - T) x : ℂ) :=
    error_ae (finite_memLp hH h0 ht t).coeFn_toLp hT
  have hb (t : ℝ) (ht' : t ≠ 0) :
      ∀ᵐ ξ, ‖w t ξ‖ ≤ B*|ξ|/(|t|^(δ/2))^2 ∧ |ξ| * ‖w t ξ‖ ≤ B := by
    unfold w
    rw [← hu']
    exact he t ht'
  refine ⟨δ,hδ,?_,?_⟩
  · intro r hr
    have hC := lpFactor_pos hB hr
    have hl (t : ℝ) (ht' : t ≠ 0) :=
      lp_bound (f := finite q t) (T := T) hr hB ht' (hw t) (hb t ht')
    exact ⟨_,hC,hl,tests_of_lp hH h0 ht hr hC hl⟩
  intro s hs hs'
  refine ⟨_,Real.sqrt_pos.mpr (sobolevFactor_pos hB hs hs'),?_⟩
  exact fun t ht' => sobolev_rate hs hs' hδ hB ht' (hw t)
    (hb t (abs_pos.mp (zero_lt_one.trans_le ht')))

end Kpz.Profile.Step
