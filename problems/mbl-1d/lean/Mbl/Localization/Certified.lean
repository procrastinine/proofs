module

public import Mbl.Localization.CenterLaw

/-!
# Spectral gaps of every interval through a center

The pair certificates are stronger than pointwise correlation estimates.
An interval through the center is one of the cores of the pair formed
by the center and the more distant endpoint. Consequently the same
event provides a quantitative one-particle gap on every such interval.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {i a b : ℤ} {M ρ β s ε g η : ℝ}
    {x : ℤ → ℝ} {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- The common spectral-product tests at a reference site. -/
def Certified (ha : A.IsHermitian) (i : ℤ) (M η : ℝ) (x : ℤ → ℝ) :=
  Paired (fun j k => Good ha j k M η) i 0 x

theorem certified_measure (ha : A.IsHermitian)
    (hμ : ∀ j, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hb : g ^ (ε * s * β / 32) < 1) (i : ℤ) :
    let r := g ^ (ε * s * β / 32)
    μ {x | ¬ Certified ha i M (g ^ (ε / 16)) x} ≤ ENNReal.ofReal (2 * r / (1 - r)) := by
  have ht := paired_measure (fun j k => Good ha j k M (g ^ (ε / 16)))
    (by positivity) hb
    (fun _ _ h => certificate_failure ha h (fun j _ => hμ j) hρ hs hsβ hβ hM hg hε hw) i 0
  rwa [Nat.zero_add, pow_one] at ht

theorem Certified.centered (ha : Background A g)
    (h : Certified ha.hermitian i M (g ^ (ε / 16)) x)
    (hm : ∀ j, |A j j + x j| ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g) :
    Centered A x i (g ^ (1 - ε)) 0 := by
  intro k hk
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · have he : distance id i k = span i k := by simp only [distance, id_eq, span]; omega
    rw [he] at hk ⊢
    exact Good.sharp ha (h i k hlt (.inl rfl) hk) hlt (fun j _ => hm j) hg hε hw
  · simp at hk
  · have he : distance id i k = span k i := by simp only [distance, id_eq, span]; omega
    rw [he] at hk ⊢
    exact (Good.sharp ha (h k i hgt (.inr rfl) hk) hgt (fun j _ => hm j) hg hε hw).swap

/-- The canonical gap allowance for an interval. -/
def gapSize (S : Finset ℤ) (M η : ℝ) :=
  (loss (Fintype.card S) M (η ^ Fintype.card S))⁻¹

theorem gapSize_pos (S : Finset ℤ) (hM : 0 ≤ M) (hη : 0 < η) :
    0 < gapSize S M η :=
  inv_pos.mpr (loss_pos _ hM (pow_pos hη _))

/-- Every interval through the center inherits a gap on the same
event, including intervals ending exactly at the center. -/
theorem Certified.separated (ha : Background A g) (h : Certified ha.hermitian i M η x)
    (hm : ∀ j, |A j j + x j| ≤ M) (hg : 0 < g) (hg' : g ≤ 1) (hi : i ∈ Finset.Icc a b) :
    let S := Finset.Icc a b
    Separated (modeBasis (slice_hermitian ha.hermitian S) (x ∘ sites S)) (gapSize S M η) := by
  let S := Finset.Icc a b
  have hM := (abs_nonneg _).trans (hm i)
  have hms : DiagonalBound (slice A S) (x ∘ sites S) M := fun j => hm j
  have he := energy_bound (ha.hopping hg.le S) hg' hms
    (modeBasis (slice_hermitian ha.hermitian S) (x ∘ sites S))
  rw [Finset.mem_Icc] at hi
  dsimp only
  by_cases hab : a = b
  · intro u v huv
    exact (huv (Subtype.ext (by
      have hu := Finset.mem_Icc.mp u.prop
      have hv := Finset.mem_Icc.mp v.prop
      omega))).elim
  apply Regular.separated _ hM he
  rcases le_total (i - a) (b - i) with hl | hl
  · have hik : i < b := by omega
    have ht : Good ha.hermitian i b M η x := h i b hik (.inl rfl) (span_pos hik)
    exact ht.regular (ha := ha) (fun j _ => hm j) hg hg'
      (by rw [leftEnds, Finset.mem_Icc, span]; omega)
      (by rw [rightEnds, Finset.mem_Icc, span]; omega)
  · have hik : a < i := by omega
    have ht : Good ha.hermitian a i M η x := h a i hik (.inr rfl) (span_pos hik)
    exact ht.regular (ha := ha) (fun j _ => hm j) hg hg'
      (by rw [leftEnds, Finset.mem_Icc, span]; omega)
      (by rw [rightEnds, Finset.mem_Icc, span]; omega)

end Extension

end Mbl.Localization
