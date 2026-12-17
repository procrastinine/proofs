import Kpz.ThermalState.FusionPole

/-!
# Scalar phases from ordered rectangular slots
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- Twice the shifted content divided by two, using rows and columns
numbered from zero. The two lines coincide at width zero. -/
def position (a s b m r c : ℕ) : ℝ :=
  (c:ℝ)-r+((b:ℝ)-m+a+s)/2 - (if r < a then 0 else (s:ℝ))

def slots (F : ℝ → ℂ) (a s b m : ℕ) : ℂ :=
  ∑ c ∈ Finset.range m, ∑ r ∈ Finset.range b, F (position a s b m r c)

def boundaryDifference (f : ℕ → ℕ → ℂ) (a s : ℕ) : ℂ :=
  f (a+1) s + f (a+1) (s+2) - f a (s+1) - f (a+2) (s+1)

lemma sum_only (F : ℕ → ℕ → ℕ → ℂ) (a s k : ℕ) :
    boundaryDifference (fun x y => ∑ r ∈ Finset.range k, F r x y) a s =
      ∑ r ∈ Finset.range k, boundaryDifference (F r) a s := by
  simp only [boundaryDifference,Finset.sum_sub_distrib,Finset.sum_add_distrib]

lemma slot_pair (F : ℝ → ℂ) (a s b m r c : ℕ) :
    let A := F (position (a+1) s b m a c) - F (position a (s+1) b m a c)
    boundaryDifference (fun x y => F (position x y b m r c)) a s =
      (if r = a then A else 0) - (if r = a+1 then A else 0) := by
  dsimp only [boundaryDifference]
  rcases lt_trichotomy r a with hr|rfl|hr
  · simp [position,hr,show r < a+1 by omega,show r < a+2 by omega,
      hr.ne,show r ≠ a+1 by omega]
    ring_nf
  · simp [position]
    ring_nf
  · by_cases hh : r = a+1
    · subst r
      simp [position]
      ring_nf
    · simp [position,hr.not_gt,show ¬ r < a+1 by omega,show ¬ r < a+2 by omega,hr.ne',hh]
      ring_nf

def segment (F : ℝ → ℂ) (s m : ℕ) : ℂ :=
  ∑ c ∈ Finset.range m, (F ((c:ℝ) + ((s:ℝ)-m+1)/2) -
    F ((c:ℝ) + (1-(s:ℝ)-m)/2))

lemma slot_difference (F : ℝ → ℂ) (a s b m : ℕ) :
    boundaryDifference (fun x y => slots F x y b m) a s =
      if b = a+1 then segment F (s+1) m else 0 := by
  unfold slots
  rw [sum_only (fun c x y => ∑ r ∈ Finset.range b, F (position x y b m r c))]
  rw [segment,show (0:ℂ) = ∑ _ ∈ Finset.range m, (0:ℂ) by simp,← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro c _
  rw [sum_only (fun r x y => F (position x y b m r c))]
  simp only [slot_pair, Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_range]
  by_cases he : b = a+1
  · subst b
    simp [position]
    ring_nf
  by_cases ha : a < b
  · simp [he,ha,show a+1 < b by omega]
  · simp [he,ha,show ¬ a+1 < b by omega]

end Kpz.ThermalState.Fusion
