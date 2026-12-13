module

public import Mbl.Intervals.Joint
public import Mbl.Intervals.Trials

/-!
# Repeated searches from the pivot estimates

At each length the search tests a sequence of disjoint regions. Inside
a single region arbitrarily many overlapping tests can occur. First
failures reduce to preliminary exceptions and to lists of energy
differences admitting weighted inverse estimates. The search bound
applies simultaneously at every length with a common random constant.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability Function
open scoped ENNReal

open Mbl.Probability.Front Lists
open scoped Function

namespace Pivots

/-- Local test data before any joint probability estimate is known.
The cover of prior success may be different for every tested sublist. -/
structure Tests (p : Parameters) (ρ : ℝ) (W : Set ℤ) (F : Set (ℤ → ℝ)) (m : ℕ) where
  prior : Set (ℤ → ℝ)
  tests : ℕ → Finset (Test (ℤ → ℝ))
  cover : F ⊆ ⋃ n, ⋃ t ∈ tests n, t.failure prior
  count : ∀ n, ((tests n).card : ℝ) ≤ 2 * Real.exp (p.d * p.B * (n+1 : ℝ))
  admissible : ∀ n t, t ∈ tests n → t.Admissible p m (n+1)
  measurable : ∀ n t, t ∈ tests n → ∀ i, Measurable (t.denominator i)
  pivots : ∀ n t, t ∈ tests n → ∃ K C : ℝ, 0 ≤ K ∧
    Real.exp C * (ρ * (2*K)^p.β) ≤ Real.exp p.L ∧ Covered W prior t.denominator K C

variable {p : Parameters} {ρ : ℝ} {P : Measure (ℤ → ℝ)} {W : Set ℤ}
    {F : Set (ℤ → ℝ)} {m : ℕ}

/-- Combine a one-coordinate conditional field law with the ordered
inverse estimates to give all sublist bounds for an enumeration. -/
def Tests.enumeration [IsFiniteMeasure P] (h : Tests p ρ W F m) (hρ : 0 ≤ ρ)
    (hμ : ∀ i ∈ W, ConditionalBound P i (powerLaw ρ p.β)) :
    Enumeration field P W F p m where
  prior := h.prior
  tests := h.tests
  cover := h.cover
  count := h.count
  admissible := h.admissible
  joint := by
    intro n t ht
    obtain ⟨K,C,hK,hL,hc⟩ := h.pivots n t ht
    exact hc.joint hK hρ hμ (h.measurable n t ht) hL

/-- Failure on one support, restricted to prior success, is exponentially
small in the width with no dependence on total volume. -/
theorem Tests.localprob [IsFiniteMeasure P] (h : Tests p ρ W F m) (hρ : 0 ≤ ρ)
    (hμ : ∀ i ∈ W, ConditionalBound P i (powerLaw ρ p.β)) :
    LocalUpper field P W F (Real.exp (-24*p.T-8*p.B*m)) :=
  (h.enumeration hρ hμ).localprob

variable {A L D : Type*}

/-- One physical interval of length k. Indices in A group tests by
position and width, labels in L distinguish specifications within a
group, and D indexes the systems that must all succeed. -/
structure System (A L : Type*) (p : Parameters) (ρ : ℝ) (P : Measure (ℤ → ℝ))
    (W : Set ℤ) (k : ℕ) (fail : D → Set (ℤ → ℝ)) where
  support : A → Set ℤ
  position : A → ℤ
  width : A → ℕ
  radius : ℕ
  geometry : Geometry support position width radius
  inside : ∀ i, support i ⊆ W
  small_radius : 8 * (2*(radius : ℝ)+1) ≤ Real.exp (10*p.T)
  groups : Finset A
  size : (groups.image position).card ≤ k
  labels : A → Finset L
  events : A → L → Set (ℤ → ℝ)
  count : ∀ i, ((labels i).card : ℝ) ≤ Real.exp (8*p.T)
  measurable : ∀ i j, j ∈ labels i → MeasurableSet[localSpace field (support i)] (events i j)
  estimates : ∀ i j, j ∈ labels i →
    (width i = 1 ∧ LocalUpper field P (support i) (events i j) (Real.exp (-30*p.T))) ∨
      Nonempty (Tests p ρ (support i) (events i j) (width i))
  before : D → D → Prop
  rank : D → ℕ
  earlier : ∀ i j, before j i → rank j < rank i
  cover : ∀ d, first fail before d ⊆ ⋃ i ∈ groups, grouped labels events i

/-- A common success event on the interval, with the probability bound
conditioned on all exterior fields. -/
theorem System.success [IsFiniteMeasure P] {fail : D → Set (ℤ → ℝ)}
    (h : System A L p ρ P W m fail) (hρ : 0 ≤ ρ)
    (hμ : ∀ i ∈ W, ConditionalBound P i (powerLaw ρ p.β)) :
    ∃ G : Set (ℤ → ℝ), MeasurableSet[localSpace field W] G ∧
      G ⊆ ⋂ d, (fail d)ᶜ ∧ LocalLower field P W G (Real.exp (-(Real.exp (-p.T)^2*m))) := by
  have ht : ∀ i j, j ∈ h.labels i →
      (h.width i = 1 ∧ LocalUpper field P (h.support i) (h.events i j)
        (Real.exp (-30*p.T))) ∨
        Nonempty (Enumeration field P (h.support i) (h.events i j) p (h.width i)) := by
    intro i j hj
    exact (h.estimates i j hj).imp_right (Nonempty.map fun e =>
      e.enumeration hρ (fun x hx => hμ x (h.inside i hx)))
  obtain ⟨G,hm,hs,hp,_⟩ := success_of_lists p h.geometry field_le h.inside h.small_radius
    h.groups h.size h.count h.measurable ht fail h.before h.rank h.earlier h.cover
  exact ⟨G,hm,hs,hp⟩

/-- Search simultaneously at every admissible length. The exponential
tail and pathwise cost are uniform in the number of lengths searched.
Only trials of the same length must be disjoint. -/
theorem search [IsProbabilityMeasure P] (hρ : 0 ≤ ρ)
    (hμ : ∀ i, ConditionalBound P i (powerLaw ρ p.β))
    {l₀ : ℕ} (hl₀ : 0 < l₀) {U : ℕ → ℕ → Set ℤ}
    (hd : ∀ k, l₀ ≤ k → Pairwise (Disjoint on U k))
    {fail : ℕ → ℕ → D → Set (ℤ → ℝ)}
    (hs : ∀ k, l₀ ≤ k → ∀ j, Nonempty (System A L p ρ P (U k j) k (fail k j))) :
    ∃ Y : (ℤ → ℝ) → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → P.real {ω | u < Y ω} ≤ K * Real.exp (-u)) ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ, l₀ ≤ k →
        ∃ j : ℕ, (∀ d, ω ∉ fail k j d) ∧ (j+1 : ℝ)*k ≤
          Y ω * (k : ℝ)^2 * Real.exp (Real.exp (-p.T)^2*k) := by
  classical
  have hh (k j : ℕ) : ∃ G : Set (ℤ → ℝ), MeasurableSet[localSpace field (U k j)] G ∧
      G ⊆ ⋂ d, (fail k j d)ᶜ ∧
      (l₀ ≤ k → LocalLower field P (U k j) G (Real.exp (-(Real.exp (-p.T)^2*k)))) := by
    by_cases hk : l₀ ≤ k
    · obtain ⟨G,hm,hsub,hp⟩ := (hs k hk j).some.success hρ (fun i _ => hμ i)
      exact ⟨G,hm,hsub,fun _ => hp⟩
    exact ⟨∅,(localSpace field (U k j)).measurableSet_empty,Set.empty_subset _,fun h => (hk h).elim⟩
  choose E hm hsub hp using hh
  obtain ⟨Y,hY,hn,ht,ha⟩ := search_grid hl₀ field_le hm hd (fun k hk j => hp k j hk)
  refine ⟨Y,hY,hn,ht,?_⟩
  filter_upwards [ha] with ω hω
  intro k hk
  obtain ⟨j,hj,hcost⟩ := hω k hk
  exact ⟨j,Set.mem_iInter.mp (hsub k j hj),hcost⟩

end Pivots

end Mbl.Intervals
