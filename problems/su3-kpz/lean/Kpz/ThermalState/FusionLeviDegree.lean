import Kpz.ThermalState.FusionLeviCoordinates
import Kpz.Profile.ScatterSquareParity
import Kpz.Profile.ScatterStripDegree

/-!
# Exchange sign in rectangular coordinates

For equal rectangles the number of transfers is exactly the sum
of the root coordinates. This determines exchange on the whole
sector even without proving that its multiplicity is one.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

namespace Levi

variable {a : ℕ} {w : Cfg d (b*m)} {p q : Fin (b*m)}

open Kpz.Profile Kpz.Yangian

variable {s : ℕ} {μ : Fin d → ℂ}

open Kpz.Profile.Scatter.RectangleModule Kpz.LaxFamily

lemma degree_sum {f : Fin d → ℕ} {w : Cfg d (a*s)}
    (h : Weight a s μ w) (h₀ : ∀ i : Fin d, i.val < a → f i = 0)
    (h₁ : ∀ i : Fin d, a ≤ i.val → (μ i).re = f i) :
    ∑ i, f i = ∑ r : Axis d a a, position μ r := by
  let S := univ.image (Axis.dst (d:=d) (a:=a) (b:=a))
  have hz (i : Fin d) (_ : i ∈ univ) (hi : i ∉ S) : f i = 0 := by
    by_cases he : i.val < a
    · exact h₀ _ he
    have hl (r : Axis d a a) : i ≠ r.val := fun eq => he (eq.symm ▸ r.lo)
    have hr (r : Axis d a a) : i ≠ r.dst :=
      fun eq => hi (mem_image.mpr ⟨r,mem_univ _,eq.symm⟩)
    have ht := (h₁ i (not_lt.mp he)).symm.trans (h.unchanged i hl hr)
    simpa [top, Scatter.level, he] using ht
  rw [← Finset.sum_subset (subset_univ S) hz]
  unfold S
  rw [Finset.sum_image Axis.injective.injOn]
  refine sum_congr rfl fun r _ => ?_
  simp [position,h₁ r.dst r.hi]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (R : RectangleModule ι d a s) {z : ι × ι → ℂ}

theorem degree (ha : a ≤ d) (hz : z ≠ 0) (h : Extremal R.pairAction z μ)
    (L : List (Transfer d a)) (hl : R.leadingTest z (R.create L) ≠ 0) :
    L.length = ∑ r : Axis d a a, position μ r := by
  obtain ⟨w,hw⟩ := weight R R ha hz h
  rw [← sum_arrivals]
  refine degree_sum hw (fun i hi => arrivals_inside i hi L) ?_
  intro i hi
  have he := R.leadingTest_weight R.herm h i hl (R.arrivals_diagonal i hi L)
  simpa [Scatter.level,not_lt.mpr hi] using he

theorem swap_highest (ha : a ≤ d) (hz : z ≠ 0) (h : Extremal R.pairAction z μ) :
    swapM *ᵥ z = (-1:ℂ)^(∑ r : Axis d a a, position μ r) • z :=
  R.parity h _ (degree R ha hz h)

end Levi
end Kpz.ThermalState.Fusion
