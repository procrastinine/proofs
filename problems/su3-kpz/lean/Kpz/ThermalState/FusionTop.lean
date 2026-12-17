import Kpz.ThermalState.FusionLaplace

/-!
# Constructing the discrete source from top-normalized phases
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def radius (s m k : ℕ) : ℤ := 2*(k:ℤ) + |(s:ℤ)-m| + 1

lemma radius_pos (s m k : ℕ) : 1 ≤ radius s m k := by
  unfold radius; linarith [abs_nonneg ((s:ℤ)-m)]

lemma radius_one (s m k : ℕ) : radius s m k = 1 ↔ k = 0 ∧ s = m := by
  unfold radius
  rw [abs_eq_max_neg]
  omega

lemma radius_eq (s m k : ℕ) : (radius s m k:ℝ)/2 = distance s m k := by
  unfold radius distance
  push_cast
  ring

def contribution (b m : ℕ) : Layers d := fun n a =>
  if b = a.val+1 then ∑ k ∈ Finset.range (min (n+1) m), atom (radius (n+1) m k) else 0

lemma contribution_support (b m n : ℕ) (a : Jet.Plane d) :
    Supported (contribution b m n a) 1 := by
  rw [contribution]
  split
  · exact Supported.sum fun k _ => Supported.atom (radius_pos _ _ _)
  · exact Supported.zero _

lemma contribution_one (b m n : ℕ) (a : Jet.Plane d) :
    contribution b m n a 1 = if a.val+1 = b ∧ n+1 = m then 1 else 0 := by
  rw [contribution]
  by_cases hb : b = a.val+1
  · rw [ite_eq_left hb,Finsupp.finsetSum_apply]
    by_cases hm : n+1=m
    · rw [←hm,min_self]
      simp [atom,Finsupp.single_apply,radius_one,hb]
    · simp [atom,radius_one,hm]
  simp [hb,Ne.symm hb]

abbrev AtomTable := ℕ → ℕ → Atoms

def boundaryDifferenceA (T : AtomTable) (a s : ℕ) :=
    T (a+1) s + T (a+1) (s+2) - T a (s+1) - T (a+2) (s+1)

def withSlots (T : AtomTable) (b m : ℕ) : Layers d :=
  fun n a => boundaryDifferenceA T a.val n + contribution b m n a

structure TopData (T : AtomTable) (M : Means) : Prop where
  supports : ∀ a s, Supported (T a s) 2
  reads : ∀ z : ℂ, z.re ≠ 0 → ∀ a s, read z (T a s) = M a s z

namespace TopData

variable {T : AtomTable} {M : Means} (h : TopData T M)
include h

lemma regular (a n : ℕ) :
    Supported (boundaryDifferenceA T a n) 2 :=
  ((((h.supports _ _).add (h.supports _ _)).sub (h.supports _ _)).sub (h.supports _ _))

lemma discrete (site : RowIndex d) (N : ℕ → ℂ → ℂ) :
    LaplaceData (d := d) (withSlots T (site.1.val+1) (site.2+1))
      (shifted site M N) (site.1.val+1) (site.2+1) where
  supports n a := ((h.regular a.val n).mono (by decide)).add (contribution_support _ _ _ _)
  first n a := by
    rw [withSlots,Finsupp.add_apply,h.regular _ _ 1 (by decide),zero_add,contribution_one]
  realizes z hz n a := by
    rw [withSlots,map_add,shifted_eq]
    congr 1
    · simp only [boundaryDifferenceA,map_add,map_sub,h.reads _ hz,
        fromMeans,boundaryDifference]
    · simp only [contribution,Nat.add_right_cancel_iff]
      split <;> simp [read_atom,radius_eq]

end TopData

end Kpz.ThermalState.Fusion
