import Kpz.ThermalState.FusionResolvent

/-!
# The regular part of the physical source relation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- The two shifted logarithmic trace means, with the degenerate
rectangles included. They are only used off the imaginary axis. -/
def shiftedSum (M : Means) (z : ℂ) (a s : ℕ) :=
  M a s (z+tip) + M a s (z-tip)

structure TraceRelation (d : ℕ) (M : Means) : Prop where
  interior : ∀ (a : Jet.Plane d) (n : ℕ) (z : ℂ), z.re ≠ 0 →
    shiftedSum M z (a.val+1) (n+1) =
    (1-base (a,n)) * (M (a.val+1) n z + M (a.val+1) (n+2) z) +
    base (a,n) * (M a.val (n+1) z + M (a.val+2) (n+1) z)
  bottom : ∀ (a : Jet.Plane d) (z : ℂ), z.re ≠ 0 →
    shiftedSum M z (a.val+1) 0 = M a.val 0 z + M (a.val+2) 0 z
  side : ∀ (a n : ℕ), a = 0 ∨ a = d → ∀ (z : ℂ), z.re ≠ 0 →
    shiftedSum M z a (n+1) = M a n z + M a (n+2) z

def horizontalTerm (M : Means) (z : ℂ) (n a : ℕ) :=
  M a n z + M a (n+2) z - shiftedSum M z a (n+1)

def verticalTerm (M : Means) (z : ℂ) (a : Jet.Plane d) (n : ℕ) :=
  shiftedSum M z (a.val+1) n - (M a.val n z + M (a.val+2) n z)

lemma across_adjacent {K : Type*} [AddCommMonoid K] (a : Jet.Plane d) (f : ℕ → K) (hl : f 0 = 0) (hr : f d = 0) :
    ∑ b ∈ adjacent a, f (b.val+1) = f a.val + f (a.val+2) := by
  have split (b : Jet.Plane d) :
      (if b.val+1 = a.val ∨ a.val+1 = b.val then f (b.val+1) else 0) =
        (if b.val+1 = a.val then f (b.val+1) else 0) +
        (if a.val+1 = b.val then f (b.val+1) else 0) := by
    by_cases he : b.val+1 = a.val
    · simp [he,show a.val+1 ≠ b.val by omega]
    · simp [he]
  rw [adjacent,Finset.sum_filter]
  simp_rw [split,Finset.sum_add_distrib]
  congr 1
  · by_cases h : a.val = 0
    · simp [h,hl]
    let b : Jet.Plane d := ⟨a.val-1,by omega⟩
    have he : b.val+1=a.val := by dsimp [b];omega
    rw [Finset.sum_eq_single b]
    · simp [he]
    · intro c _ hc
      exact ite_eq_right (fun hx => hc (Fin.ext (by omega)))
    · simp
  by_cases h : a.val+1 < d-1
  · let b : Jet.Plane d := ⟨a.val+1,h⟩
    rw [Finset.sum_eq_single b]
    · simp [b]
    · intro c _ hc
      exact ite_eq_right (fun hx => hc (Fin.ext hx.symm))
    · simp
  have hh (b : Jet.Plane d) : a.val+1 ≠ b.val := by omega
  simp [hh,show a.val+2 = d by omega,hr]

variable {M : Means} {z : ℂ}

def hField (F : Family d) (n : ℕ) (a : Jet.Plane d) (z : ℂ) :=
  (1-base (a,n)) * F (a,n) z

lemma TraceRelation.vertical (h : TraceRelation d M) (hz : z.re ≠ 0)
    (a : Jet.Plane d) (n : ℕ) :
    verticalTerm M z a (n+1) = hField (fromMeans d M) n a z := by
  rw [verticalTerm,h.interior a n z hz,hField,fromMeans,boundaryDifference]
  ring

lemma TraceRelation.horizontal (h : TraceRelation d M) (hz : z.re ≠ 0)
    (a : Jet.Plane d) (n : ℕ) :
    horizontalTerm M z n (a.val+1) = (base (a,n):ℂ) * fromMeans d M (a,n) z := by
  rw [horizontalTerm,h.interior a n z hz,fromMeans,boundaryDifference]
  ring

theorem TraceRelation.green (h : TraceRelation d M) (hz : z.re ≠ 0)
    (a : Jet.Plane d) (n : ℕ) :
    fromMeans d M (a,n) (z+tip) + fromMeans d M (a,n) (z-tip) =
      (if n = 0 then 0 else hField (fromMeans d M) (n-1) a z)
      + hField (fromMeans d M) (n+1) a z +
      ∑ b ∈ adjacent a, (base (b,n):ℂ) * fromMeans d M (b,n) z := by
  have h₀ (r : ℕ) (he : r = 0 ∨ r = d) : horizontalTerm M z n r = 0 := by
    rw [horizontalTerm,h.side r _ he z hz,sub_self]
  have ht : verticalTerm M z a n =
      if n = 0 then 0 else hField (fromMeans d M) (n-1) a z := by
    cases n with
    | zero => rw [verticalTerm,h.bottom a z hz,sub_self,ite_eq_left rfl]
    | succ n => simp [h.vertical hz]
  simp_rw [← h.horizontal hz]
  rw [across_adjacent a _ (h₀ 0 (Or.inl rfl)) (h₀ d (Or.inr rfl)),← ht,← h.vertical hz]
  simp only [fromMeans,boundaryDifference,horizontalTerm,verticalTerm,shiftedSum]
  ring

end Kpz.ThermalState.Fusion
