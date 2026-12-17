import Kpz.ThermalState.FusionStrip
import Kpz.ThermalState.FusionSource

/-!
# The unique polar rectangle in the rational source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- The trace means are indexed also at the trivial boundary rectangles. -/
abbrev Means := ℕ → ℕ → ℂ → ℂ

def fromMeans (d : ℕ) (M : Means) : Family d :=
  fun i z => boundaryDifference (fun a s => M a s z) i.1.val i.2

/-- Passing from normalization on the top summand to the scalar convention
of a product over the slots. -/
def shifted (site : RowIndex d) (T : Means) (N : ℕ → ℂ → ℂ) : Means :=
  fun a s z => T a s z + (slots (phaseDerivative z) a s (site.1.val+1) (site.2+1) + N (a+s) z)

lemma shifted_eq (site : RowIndex d) (T : Means) (N : ℕ → ℂ → ℂ) (i : RowIndex d) (z : ℂ) :
    fromMeans d (shifted site T N) i z =
      fromMeans d T i z +
      (if site.1.val = i.1.val then
        ∑ k ∈ Finset.range (min (i.2+1) (site.2+1)),
          pairPhase (distance (i.2+1) (site.2+1) k) z else 0) := by
  have h := slot_source (phaseDerivative z) (fun n => N n z)
    i.1.val i.2 (site.1.val+1) (site.2+1)
  simp only [Nat.add_right_cancel_iff] at h
  unfold fromMeans shifted pairPhase
  rw [← h]
  unfold boundaryDifference
  ring

lemma StripReal.difference {T : Means} (ht : ∀ a s, StripReal (T a s)) (i : RowIndex d) :
    StripReal (fromMeans d T i) :=
  (((ht _ _).add (ht _ _)).sub (ht _ _)).sub (ht _ _)

variable {T : Means} (ht : ∀ a s, StripReal (T a s))
    (site : RowIndex d) (N : ℕ → ℂ → ℂ)

include ht

lemma shifted_regular (i : RowIndex d) (hi : i ≠ site) :
    StripReal (fromMeans d (shifted site T N) i) := by
  rw [show fromMeans d (shifted site T N) i = _ from funext (shifted_eq site T N i)]
  apply (StripReal.difference ht i).add
  by_cases he : site.1.val = i.1.val
  · simp only [he,ite_true]
    have hw : i.2+1 ≠ site.2+1 := by
      intro h
      exact hi (Prod.ext (Fin.ext he.symm) (Nat.add_right_cancel h))
    exact StripReal.sum _ fun k _ =>
      pair_regular (by
        unfold distance
        have hh := abs_pos.mpr (sub_ne_zero.mpr
          (show ((i.2+1:ℕ):ℝ) ≠ ((site.2+1:ℕ):ℝ) by exact_mod_cast hw))
        linarith [Nat.cast_nonneg (α:=ℝ) k])
  · simp only [he,ite_false]
    exact ⟨fun _ _ => analyticAt_const,fun _ => rfl⟩

lemma shifted_pole :
    ∃ G, Pole (fromMeans d (shifted site T N) site) 0 G := by
  let A := fun z => ∑ k ∈ Finset.range site.2, pairPhase ((k:ℝ)+1+1/2) z
  have hr : StripReal A := StripReal.sum _ fun k _ =>
    pair_regular (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have he : fromMeans d (shifted site T N) site =
      fun z => (fromMeans d T site z + A z) + pairPhase (1/2) z := by
    funext z
    rw [shifted_eq,ite_eq_left rfl,min_self,Finset.sum_range_succ',← add_assoc]
    simp [distance,A]
  rw [he]
  exact half_pole ((StripReal.difference ht site).add hr)

open ThermalHierarchy in
theorem strict_shifted {a c : Flows} (hc : c ≠ 0)
    {Z : ℝ → Family d} (hz : Regular Z)
    (he : ∀ t, Equation (Z t) (source (fromMeans d (shifted site T N)) (a+t • c)))
    (t : ℝ)
    (hp : Small (tilt (logarithm (Z t))
      (source (fromMeans d (shifted site T N)) (a+t • c))))
    {J : ℝ} (hd : Expansion (second Z t) J) :
    0 < J := by
  obtain ⟨_,h⟩ := shifted_pole ht site N
  exact strict_flow h hc hz he t hp hd

end Kpz.ThermalState.Fusion
