module

public import Mbl.Localization.CoreLaw
public import Mbl.Localization.Across

/-!
# A single random event for all intervals through a pair

For two sites of the integer lattice at distance d consider all finite
intervals containing them. Truncate each interval to have at most d
sites beyond either tested site. A geometric sum controls the probability
that any of these cores has a small product of level differences. Only
the fields at distance at most d from the tested sites are used.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability Mbl.Jacobi

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {S : Finset ℤ} {i k a b : ℤ}
    {M ρ β s g η : ℝ} {x : ℤ → ℝ}

/-- A symmetric nearest-neighbor hopping matrix on the integer lattice,
with an optional deterministic diagonal. -/
structure Background (A : Matrix ℤ ℤ ℝ) (g : ℝ) : Prop where
  hermitian : A.IsHermitian
  path : PathMatrix id A
  edge : ∀ i j, i ≠ j → |A i j| ≤ g / 2

/-- The coordinates of a finite set of lattice sites. -/
def sites (S : Finset ℤ) : S ↪ ℤ := ⟨Subtype.val, Subtype.val_injective⟩

/-- Restrict a background to a finite set. -/
def slice (A : Matrix ℤ ℤ ℝ) (S : Finset ℤ) : Matrix S S ℝ :=
  A.submatrix (sites S) (sites S)

/-- The sampled one-particle operator on the finite set. -/
def sampled (A : Matrix ℤ ℤ ℝ) (S : Finset ℤ) (x : ℤ → ℝ) :=
  slice A S + diagonal (x ∘ sites S)

theorem slice_hermitian (ha : A.IsHermitian) (S : Finset ℤ) :
    (slice A S).IsHermitian :=
  ha.submatrix _

theorem Background.path_slice (ha : Background A g) (S : Finset ℤ) :
    PathMatrix (sites S) (slice A S) :=
  fun _ _ he => ha.path _ _ he

theorem Background.hopping (ha : Background A g) (hg : 0 ≤ g) (S : Finset ℤ) :
    Hopping (slice A S) g :=
  (ha.path_slice S).hopping (sites S).injective hg
    (fun _ _ hij => ha.edge _ _ ((sites S).injective.ne hij))

/-- The distance between a chosen pair of sites. -/
def span (i k : ℤ) := (k - i).toNat

/-- The smallest interval containing all cores for the pair. -/
def neighborhood (i k : ℤ) := Finset.Icc (i - span i k) (k + span i k)

/-- Left endpoints after truncation to the neighborhood. -/
def leftEnds (i k : ℤ) := Finset.Icc (i - span i k) i

/-- Right endpoints after truncation to the neighborhood. -/
def rightEnds (i k : ℤ) := Finset.Icc k (k + span i k)

theorem core_gap (hik : i < k) : Bridge.Gap id (leftEnds i k) (rightEnds i k) i k :=
  ⟨fun _ ha => (Finset.mem_Icc.mp ha).2, fun _ hb => (Finset.mem_Icc.mp hb).1, hik⟩

theorem core_subset (ha : a ∈ leftEnds i k) (hb : b ∈ rightEnds i k) :
    Finset.Icc a b ⊆ neighborhood i k :=
  Finset.Icc_subset_Icc (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).2

theorem core_size (hik : i < k) (ha : a ∈ leftEnds i k) (hb : b ∈ rightEnds i k) :
    Fintype.card (Finset.Icc a b) ≤ 4 * span i k := by
  simp only [leftEnds, rightEnds, Finset.mem_Icc, span] at ha hb
  rw [Fintype.card_coe, Int.card_Icc, span]
  omega

/-- Every truncated core has a good spectral product on the energy window. -/
def Good (ha : A.IsHermitian) (i k : ℤ) (M η : ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ a ∈ leftEnds i k, ∀ b ∈ rightEnds i k,
    let S := Finset.Icc a b
    ¬ SmallProduct (slice_hermitian ha S) (M + 1) (η ^ Fintype.card S) (x ∘ sites S)

theorem Good.local {ha : A.IsHermitian} {y : ℤ → ℝ} (h : Good ha i k M η x)
    (he : ∀ j ∈ neighborhood i k, x j = y j) : Good ha i k M η y := by
  intro a hl b hr
  have hxy : x ∘ sites (Finset.Icc a b) = y ∘ sites (Finset.Icc a b) :=
    funext fun j => he _ (core_subset hl hr j.property)
  dsimp only
  rw [← hxy]
  exact h a hl b hr

variable {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- The exceptional probability for a pair is exponentially small in
the physical distance. It is independent of the interval containing
the pair and of the field distribution outside the neighborhood. -/
theorem bad_core_measure (ha : A.IsHermitian) (hik : i < k)
    (hμ : ∀ j ∈ neighborhood i k, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hη : 0 < η) (hr : productRate M ρ β s η < 1) :
    μ {x | ¬ Good ha i k M η x} ≤
      ENNReal.ofReal (Bridge.across (productRate M ρ β s η) (span i k)) := by
  let r := productRate M ρ β s η
  have hr0 : 0 ≤ r := productRate_nonneg hM hρ hsβ hη.le
  let E (a b : ℤ) := {x | SmallProduct (slice_hermitian ha (Finset.Icc a b))
    (M + 1) (η ^ Fintype.card (Finset.Icc a b)) (x ∘ sites (Finset.Icc a b))}
  have hm (a : ℤ) (hl : a ∈ leftEnds i k) (b : ℤ) (hu : b ∈ rightEnds i k) :
      μ (E a b) ≤ ENNReal.ofReal (r ^ distance id a b) := by
    let S := Finset.Icc a b
    have h := core_inter (sites S) (slice_hermitian ha S)
      (fun j => hμ _ (core_subset hl hu j.prop)) hρ hs hsβ hβ hM hη
      MeasurableSet.univ (fun _ _ _ => iff_of_true trivial trivial)
    rw [Set.inter_univ, measure_univ, mul_one] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hr0 hr.le ?_))
    have := (Finset.mem_Icc.mp hl).2
    have := (Finset.mem_Icc.mp hu).1
    simp only [S, Fintype.card_coe, Int.card_Icc, distance, id_eq]
    omega
  refine (measure_mono ?_).trans
    ((measure_biUnion_finset_le (leftEnds i k) (fun a => ⋃ b ∈ rightEnds i k, E a b)).trans ?_)
  · intro y hy
    by_contra hn
    apply hy
    exact fun a hl b hu he => hn (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨hl,
      Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hu, he⟩⟩⟩⟩)
  · refine (Finset.sum_le_sum fun a hl => (measure_biUnion_finset_le _ (E a)).trans
      (Finset.sum_le_sum (hm a hl))).trans ?_
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (s := rightEnds i k) (fun _ _ => pow_nonneg hr0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _)]
    exact ENNReal.ofReal_le_ofReal ((core_gap hik).sum Function.injective_id hr0 hr)

end Extension

end Mbl.Localization
