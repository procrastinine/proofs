module

public import Mbl.Front.Entropy

/-!
# A common time scale for finite intervals and the line

No order of the time and volume limits is imposed on the finite conclusion.
The lower bound also holds for the pointwise limiting entropy after taking
the thermodynamic limit first.
-/

@[expose] public section
noncomputable section

namespace Mbl.Front

open Filter Real
open scoped Topology

open Matrix Mbl.Memory Mbl.LateTime Mbl.Localization.Entanglement
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {J : Type*} [SemilatticeSup J] [Nonempty J] [(atTop : Filter J).IsCountablyGenerated]
    {A D : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (D j)] [∀ j, Nonempty (D j)]
    {Y : ∀ j, ℝ → Matrix (A j) (D j) ℂ} {R : ℕ → ℝ} {width : J → ℝ}
    {a p c C : ℝ}

/-- Conditional on interior expansions and convergence of the states, the
min-entropy estimate holds simultaneously on every sufficiently large
interval and on the line. There is no common exceptional set of times
in the hypotheses. -/
theorem Scales.quench (h : Scales R) (ha : 0 < a) (hap : a < p) (hp : p < 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hw : Tendsto width atTop atTop)
    (hy : ∀ j, Continuous (Y j)) (hu : ∀ j t, frobSq (Y j t) = 1)
    (hlim : ∀ t, CutCauchy (fun j => Y j t))
    (hex : ∀ᶠ k in atTop, ∀ j, 3 * R k ≤ width j → Resolved (Y j) (R k) p c C) :
    ∀ᶠ T : ℝ in atTop,
      (∀ j, (log (log T))^p ≤ width j →
        timeFraction {t | minEntropy (Y j t) < (log (log T))^a} T ≤
          exp (-((log (log T))^a))) ∧
      timeFraction {t | limitEntropy (fun j => Y j t) < (log (log T))^a} T ≤
        exp (-((log (log T))^a)) := by
  filter_upwards [h.at_time ha hap hp hc hC hex] with T ht
  obtain ⟨hT,k,hk,hfit⟩ := ht
  have hpos := zero_lt_one.trans hT
  constructor
  · intro j hj
    exact (hk j (hfit.fits.trans hj)).fraction (hy j) (hu j) hfit hT hc hC
  · have hm : ∀ᶠ j in atTop, mean (fun t => ‖Y j t‖^4) T ≤ fourthBound T (R k) p c C := by
      filter_upwards [hw.eventually (eventually_ge_atTop (3 * R k))] with j hj
      exact (hk j hj).fourth (hy j) hpos
    exact (limit_fraction hpos hy hu hlim hm _).trans (hfit.fourthBound_le hT hc hC)

end Mbl.Front
