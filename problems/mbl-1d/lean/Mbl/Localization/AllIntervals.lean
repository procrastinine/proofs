module

public import Mbl.Localization.Subinterval

/-!
# Uniform localization in every finite interval

Only the disorder near a tested pair is needed. The exceptional event
is common to every finite interval containing the pair and all choices
of eigenbasis on that interval. No regularity or size bound is required
of the fields away from the pair.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {i k a b : ℤ} {M ρ β s g η C : ℝ}
    {x : ℤ → ℝ}

/-- Simultaneous control of the eigenfunction correlator for all
intervals containing the pair and all real orthonormal eigenbases. -/
def AllIntervals (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ) (i k : ℤ) (C : ℝ) :=
  ∀ a b : ℤ, ∀ u v : Finset.Icc a b, (u : ℤ) = i → (v : ℤ) = k →
    ∀ U : Modes (sampled A (Finset.Icc a b) x), U.overlap u v ≤ C

theorem AllIntervals.mono {D : ℝ} (h : AllIntervals A x i k C) (hc : C ≤ D) :
    AllIntervals A x i k D :=
  fun _ _ _ _ hu hv U => (h _ _ _ _ hu hv U).trans hc

/-- Truncate a given finite interval to a core of size at most four
times the separation. Only its remote rows change upon restoring the
rest of the interval. -/
theorem Good.interval (ha : Background A g)
    (h : Good ha.hermitian i k M η x) (hik : i < k) (hm : BoundedNear A x i k M)
    (hg : 0 < g) (hg' : g ≤ 1) (hη : 0 < η) (hη' : η ≤ 1)
    {u v : Finset.Icc a b} (hu : (u : ℤ) = i) (hv : (v : ℤ) = k)
    (V : Frame (sampled A (Finset.Icc a b) x)) :
    V.overlap u v ≤ (1 + 2 * g) * remoteRate M η g ^ span i k := by
  let l := max a (i - span i k)
  let r := min b (k + span i k)
  let S := Finset.Icc l r
  let T := Finset.Icc a b
  have hai : a ≤ i := hu ▸ (Finset.mem_Icc.mp u.prop).1
  have hkb : k ≤ b := hv ▸ (Finset.mem_Icc.mp v.prop).2
  have hl : l ∈ leftEnds i k := by
    rw [leftEnds, Finset.mem_Icc]
    unfold l
    omega
  have hr : r ∈ rightEnds i k := by
    rw [rightEnds, Finset.mem_Icc]
    unfold r
    omega
  have hst : S ⊆ T := Finset.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hc : T ∩ neighborhood i k ⊆ S := by
    intro j hj
    simp only [S, T, neighborhood, Finset.mem_Icc, Finset.mem_inter, l, r] at hj ⊢
    omega
  let u' : S := ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).2,
    hik.le.trans (Finset.mem_Icc.mp hr).1⟩⟩
  let v' : S := ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).2.trans hik.le,
    (Finset.mem_Icc.mp hr).1⟩⟩
  have hu' : inclusion hst u' = u := Subtype.ext hu.symm
  have hv' : inclusion hst v' = v := Subtype.ext hv.symm
  rw [← hu', ← hv']
  exact h.enlargement ha hik hm hg hg' hη hη' hl hr rfl rfl hg.le
    (ha.slice_boundary hg.le hst hc x) V

theorem Good.all_intervals (ha : Background A g)
    (h : Good ha.hermitian i k M η x) (hik : i < k) (hm : BoundedNear A x i k M)
    (hg : 0 < g) (hg' : g ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) :
    AllIntervals A x i k ((1 + 2 * g) * remoteRate M η g ^ span i k) := by
  intro a b u v hu hv U
  rw [← realFrame_overlap]
  exact h.interval ha hik hm hg hg' hη hη' hu hv _

variable {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- Anderson localization simultaneously in every finite interval.
The exceptional probability and the spatial rate are independent of
the location of the sites and of the volume of any ambient system. -/
theorem all_intervals (ha : Background A g) (hik : i < k)
    (hμ : ∀ j ∈ neighborhood i k, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1)
    (hg : 0 < g) (hg' : g ≤ 1) (hM : 0 ≤ M) (hη : 0 < η) (hη' : η ≤ 1)
    (hr : productRate M ρ β s η < 1) :
    μ {x | BoundedNear A x i k M ∧
      ¬ AllIntervals A x i k ((1 + 2 * g) * remoteRate M η g ^ span i k)} ≤
      ENNReal.ofReal (Bridge.across (productRate M ρ β s η) (span i k)) := by
  refine (measure_mono ?_).trans
    (bad_core_measure ha.hermitian hik hμ hρ hs hsβ hβ hM hη hr)
  rintro y ⟨hm, hn⟩ he
  exact hn (Good.all_intervals ha he hik hm hg hg' hη hη')

end Extension

end Mbl.Localization
