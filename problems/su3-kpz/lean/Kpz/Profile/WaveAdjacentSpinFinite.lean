module

public import Kpz.Profile.WaveAdjacentSpin
public import Kpz.Headline.Defs

/-!
# The adjacent test in a finite open chain

The correlation weights can have either sign. The identity below
is linear in each weight, so it expresses the finite test directly
through the three shifted moments of the chain. Convergence along every
admissible choice of radii gives a single late-time bound for all radii.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Adjacent.Spin

open Kpz.Headline Painleve UniformColour.Certificate.Reference

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {V C : ℝ → ℝ}

/-- The normalized overlap of two adjacent windows at scale N²,
evaluated on the correlation in the open chain of radius n. -/
def finiteWindow (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (N y : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(n:ℤ)) n, window y (j/N^2) * (correlation q n (N^3) j).re

theorem finiteWindow_eq (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (N y : ℝ) :
    finiteWindow q n N y =
      ratio (fun x => (∑ j ∈ Finset.Icc (-(n:ℤ)) n,
        ((|x-(j:ℝ)/N^2| : ℝ) : ℂ) * correlation q n (N^3) j).re) y := by
  simp only [finiteWindow,ratio,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [window,← UniformColour.Certificate.Clock.tent_abs,
    show y+(y-j/N^2) = 2*y-j/N^2 by ring,sub_sub_cancel,zero_sub,abs_neg]
  ring

theorem finiteWindow_limit {n : ℝ → ℕ} (y : ℝ)
    (h : ∀ x : ℝ, Tendsto (fun N : ℝ => (∑ j ∈ Finset.Icc (-(n N:ℤ)) (n N),
      ((|x-(j:ℝ)/N^2| : ℝ) : ℂ) * correlation q (n N) (N^3) j).re)
      atTop (𝓝 (V x))) :
    Tendsto (fun N => finiteWindow q (n N) N y) atTop (𝓝 (ratio V y)) := by
  simp_rw [finiteWindow_eq,ratio]
  exact (((h (2*y)).sub ((h y).const_mul 2)).add (h 0)).div_const (2*y)

/-- Uniformity includes a choice of radius made after seeing the
correlations at the current time. -/
private lemma uniform_radii (P : ℝ → ℕ → Prop)
    (h : ∀ n : ℝ → ℕ, (∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) → ∀ᶠ N : ℝ in atTop, P N (n N)) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → P N n := by
  have hp (N : ℝ) : ∃ n : ℕ, 128*N^3 ≤ n ∧ (P N n → ∀ m : ℕ, 128*N^3 ≤ m → P N m) := by
    by_cases hall : ∀ m : ℕ, 128*N^3 ≤ m → P N m
    · exact ⟨_,Nat.le_ceil _,fun _ => hall⟩
    push Not at hall
    obtain ⟨m,hm,hm'⟩ := hall
    exact ⟨m,hm,fun hp' => (hm' hp').elim⟩
  choose n hn using hp
  filter_upwards [h n (.of_forall fun N => (hn N).1)] with N hN
  exact (hn N).2 hN

/-- This form of the height convergence hypothesis is definitionally
the convergence of the finite shifted moment at every fixed offset. -/
theorem Comparison.finite_lower (h : Comparison d V C) (hd : 10^200 ≤ d) (hC : ColourLaw C)
    (hlim : ∀ n : ℝ → ℕ, (∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) → ∀ x : ℝ,
      Tendsto (fun N : ℝ => (∑ j ∈ Finset.Icc (-(n N:ℤ)) (n N),
        ((|x-(j:ℝ)/N^2| : ℝ) : ℂ) * correlation q (n N) (N^3) j).re)
        atTop (𝓝 (V x))) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → 0.24590 < finiteWindow q n N (7/4) := by
  refine uniform_radii (fun N n => 0.24590 < finiteWindow q n N (7/4)) ?_
  intro n hn
  exact (finiteWindow_limit (7/4) (hlim n hn)).eventually (lt_mem_nhds (h.lower hd hC))

universe u

/-- The random width and its law may depend on the chain and the time.
There is a uniform strict margin even for a width law of infinite mean. -/
theorem Comparison.finite_gap (h : Comparison d V Schur.Rectangle.colour) (hd : 10^200 ≤ d)
    (hlim : ∀ n : ℝ → ℕ, (∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) → ∀ x : ℝ,
      Tendsto (fun N : ℝ => (∑ j ∈ Finset.Icc (-(n N:ℤ)) (n N),
        ((|x-(j:ℝ)/N^2| : ℝ) : ℂ) * correlation q (n N) (N^3) j).re)
        atTop (𝓝 (V x)))
    (hk : Calibrated stationaryHeight) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ.map (fun z => -z) = μ →
        (∀ x ∈ Icc (0:ℝ) 2.5, height μ x = stationaryHeight x) →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
          (w : Ω → ℝ), Measurable w → (∀ᵐ ω ∂ν, 0 ≤ w ω) →
          0.000173 < finiteWindow q n N (7/4) - (∫ ω, ∫ z, window (7/4) (w ω*z) ∂μ ∂ν) := by
  filter_upwards [h.finite_lower hd Schur.Rectangle.colour_law hlim] with N hN
  intro n hn μ _ hs he Ω _ ν _ w hm hw
  linarith only [hN n hn,(stationary_ceiling hk hs he (y:=7/4) (by norm_num)).2 ν w hm hw]

end Kpz.Profile.Adjacent.Spin
