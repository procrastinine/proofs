module

public import Kpz.Profile.WaveSchurNormalizer
public import Kpz.Profile.WaveSchurExistence

/-!
# A normalized probability law at every finite side length
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology

namespace Kpz.Profile.Schur.Axis

open HalfLine



/-- The unique solution on the positive half-line with boundary value one. -/
abbrev coeff := Picard.coefficient Picard.solution

def law (L t : ℝ) := mass (coeff L) L (scale coeff L) t

def spread (L t : ℝ) := mixed (coeff L) L (scale coeff L) t

lemma initial_scale (L : ℝ) (hL : 0 ≤ L) :
    K (coeff L) L (scale coeff L) 0 0 = 1 := normalization Picard.flow hL

theorem probability {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    (∀ n, 0 ≤ law L t n) ∧ HasSum (law L t) 1 ∧
    (∀ r : ℝ, Summable (fun n : ℕ => exp ((n:ℝ)*r) * law L t n)) ∧
    HasSum (fun n : ℕ => (n:ℝ)*law L t n) (perimeter L t) ∧
    HasSum (fun n : ℕ => ((n:ℝ)-perimeter L t)^2 * law L t n) (spread L t) := by
  have hn := initial_scale L hL
  exact ⟨mass_nonneg Picard.flow hL _ _,mass_one Picard.flow hL hn t,
    exponential_moments Picard.flow hL _ _,expectation Picard.flow hL hn t,
    variance_identity Picard.flow hL hn t⟩

theorem distribution {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (n : ℕ) :
    ((∑ i ∈ Finset.range (n+1), law L t i:ℝ):ℂ) =
      -(exp t:ℂ) * g (coeff L) L (scale coeff L) (-(exp t:ℂ)) n *
        j (coeff L) L (scale coeff L) (-(exp t:ℂ)) n := by
  rw [law,coeff,cumulative Picard.flow hL,event]

theorem exact_zero {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), law L 0 i) =
      exp (-2 * (accum coeff n L + accum coeff (n+1) L)) := by
  rw [law,coeff,cumulative Picard.flow hL,product_zero,zero_coordinate Picard.flow hL,sq,
    ← exp_add]
  congr 1
  ring

end Kpz.Profile.Schur.Axis
