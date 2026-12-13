import Gacs.LocalWeights

/-!
# Deleting a mark in a cone order

The contributions may be operators. On the support of a forced set,
one linear map puts back the reference and another inserts the given
contribution. A two-sided local order bound suffices. The proof applies
to a cone of sums of positive product matrices without selecting
one common product decomposition.
-/

open Finset

noncomputable section

namespace Gacs.LocalWeights

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {C : PointedCone ℝ V}

namespace Control

variable {ι : Type*} [DecidableEq ι]

/-- The local order hypothesis. Both maps act only on the forced
part, in the precise sense of the last two identities. -/
structure LocalOrder (K : Control ι) (C : PointedCone ℝ V) (w : Finset ι → V) where
  base : w ∅ ∈ C
  keep : Finset ι → V →ₗ[ℝ] V
  put : Finset ι → V →ₗ[ℝ] V
  bound : ∀ A v, v ∈ C → OrderBound C (put A v) ((∏ i ∈ A, K.b i) • keep A v)
  keep_eq : ∀ A B, Disjoint A B → (∀ i ∈ A, ∀ j ∈ B, ¬ K.touch i j) → keep A (w B) = w B
  put_eq : ∀ A B, Disjoint A B → (∀ i ∈ A, ∀ j ∈ B, ¬ K.touch i j) → put A (w B) = w (A ∪ B)

variable {K : Control ι} {w : Finset ι → V} {L : Finset ι}

theorem inCone (hw : K.LocalOrder C w) (L : Finset ι) : K.InCone C w L := by
  apply inCone_of_separated hw.base
  intro A L hA he hpos
  have hs (B : Finset ι) (hB : B ∈ L.powerset) :
      ∀ i ∈ A, ∀ j ∈ B, ¬ K.touch i j :=
    fun i hi j hj => he i hi j (mem_powerset.mp hB hj)
  have hk : hw.keep A (Z w L) = Z w L := by
    rw [Z_eq, map_sum]
    exact sum_congr rfl fun B hB =>
      hw.keep_eq A B (hA.mono_right (mem_powerset.mp hB)) (hs B hB)
  have hp : hw.put A (Z w L) = total w A L := by
    rw [Z_eq, map_sum, total]
    exact sum_congr rfl fun B hB =>
      hw.put_eq A B (hA.mono_right (mem_powerset.mp hB)) (hs B hB)
  have h := hw.bound A _ hpos
  rw [hk, hp] at h
  exact h.weaken (scale_le hpos (K.cost_ge A L))

theorem cone_sum (hw : K.LocalOrder C w) (L : Finset ι) : (∑ A ∈ L.powerset, w A) ∈ C :=
  Z_eq w L ▸ (inCone hw L).1

theorem cone_deletion (hw : K.LocalOrder C w) {j : ι} (hj : j ∉ L) :
    Below C ((1 - K.r j) • Z w L) (Z w (insert j L)) ∧
      Below C (Z w (insert j L)) ((1 + K.r j) • Z w L) :=
  (inCone hw L).step hj

end Control
end Gacs.LocalWeights
