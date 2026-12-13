module

public import Mbl.Counting.MultipleCutsWitness

/-!
# Many simultaneous cuts in a random box

One set of disjoint intervals is selected from the fields, before any
orthonormal family is specified. For this set the counting theorem is
uniform over all families with the prescribed one-cut estimates, joint
exponential moment bound and polynomial lower bound on product weights.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.MultipleCuts

open MeasureTheory ProbabilityTheory Finset Filter Real RarePattern

variable {Ω : Type*} {X : ℤ → Ω → ℝ} {ω : Ω} {W ε δ p G v : ℝ} {n l : ℕ} {b : ℤ}
    {s : Finset ℤ}

/-- The cuts depend only on the fields and the box. The final
inequality is the numerical bound needed for the specified exponent
and the minimum product weight of the chosen space. -/
structure Selected (X : ℤ → Ω → ℝ) (ω : Ω) (v : ℝ) (n : ℕ) (b : ℤ)
    (l : ℕ) (ε δ G p : ℝ) (s : Finset ℤ) : Prop where
  size : 1 < n
  length : 2 ≤ l
  lower : √(log n) ≤ (l:ℝ)
  upper : (l:ℝ) ≤ log n
  number : (n:ℝ)^(1-ε/2) < (s.card:ℝ)
  disjoint : (s : Set ℤ).PairwiseDisjoint (sites l)
  central : ∀ c ∈ s, Central n l b c
  close : ∀ c ∈ s, ∀ i ∈ sites l c, |X i ω-v| ≤ 1/(l:ℝ)^4
  sufficient : (n:ℝ)^(1-ε) + p*log n - log G ≤ s.card*(l:ℝ)^(-δ)

theorem Selected.nonempty (h : Selected X ω v n b l ε δ G p s) : s.Nonempty := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h.size
  exact card_pos.mp (by exact_mod_cast (rpow_pos_of_pos h₀ _).trans h.number)

/-- The number of cuts and the length come from the same trials,
with ε/2 in place of ε. The estimate on the number of exceptions
therefore applies on an event of full probability independent of the
basis, the sector, the window and the size of the family. -/
theorem iid [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hX : ∀ i, Measurable (X i))
    (hW : 0 ≤ W) (hi : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = ρ) (hρ : ρ.real (Set.Icc (-W) W) = 1) :
    ∃ y : ℕ → ℝ, (∀ l, |y l| ≤ W) ∧ ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ δ G p : ℝ, 0 < δ → 0 ≤ p → ∀ᶠ n : ℕ in atTop, ∀ b : ℤ, b ≤ 0 → 0 < b+n →
        let l := radius (ε/2) n
        ∃ s : Finset ℤ, Selected X ω (y l) n b l ε δ G p s := by
  obtain ⟨y,hy,hm⟩ := RarePattern.iid hX hW hi hlaw hρ
  refine ⟨y,hy,?_⟩
  filter_upwards [hm] with ω hω
  intro ε hε he δ G p hδ hp
  have h₀ : 0 < ε/2 := by positivity
  have h₁ : ε/2 < 1 := by linarith
  filter_upwards [hω _ h₀ h₁,room hε he hδ G hp,radius_bounds h₀ h₁,
    eventually_gt_atTop (1:ℕ)] with n hn hr hl hs
  intro b hb hb'
  obtain ⟨s,hc,hd,hp'⟩ := hn.2.2 b hb hb'
  have hl₀ : 0 < (radius (ε/2) n:ℝ) := by exact_mod_cast
    (show 0 < radius (ε/2) n from lt_of_lt_of_le (by decide : 0 < 2) hn.1)
  exact ⟨s,hs,hn.1,hn.2.1,hl.2.2.1,hc,hd,fun c h => (hp' c h).1,
    fun c h => (hp' c h).2, hr _ _ hl₀ hl.2.2.1 hc.le⟩

variable {ι : Type*} [Fintype ι] {w η : ι → ℝ} {τ : ℤ → ℝ} {y z h : ℤ → ι → ℝ}
    {A B C F T a d D : ℝ}

/-- Scalar form after the individual Schmidt estimates are squared. -/
theorem Selected.count (hc : Selected X ω v n b l ε δ G p s)
    (hB : 0 < B) (hD : 0 ≤ D) (hG : 0 < G)
    (hw : ∀ i, 0 ≤ w i) (hmin : ∀ i, G*(n:ℝ)^(-p) ≤ D*w i)
    (hτ : ∀ j ∈ s, τ j ≤ A*(l:ℝ)^(-δ))
    (hy : ∀ j ∈ s, ∀ i, (y j i)^2 ≤ B*(z j i+(l:ℝ)^(-δ)))
    (hmgf : ∑ i, w i * exp (∑ j ∈ s, z j i) ≤ exp ((exp 1-1)*(∑ j ∈ s, τ j))) :
    ((exceptions s y (threshold B A * (l:ℝ)^(-δ))).card : ℝ) ≤
      D*exp (-((n:ℝ)^(1-ε))) :=
  exceptional_family hc.nonempty hB hD hG (by exact_mod_cast Nat.zero_lt_of_lt hc.size)
    hw hmin hτ hy hmgf hc.sufficient

/-- Apply the one-cut Schmidt bound to every member of the family.
Here h is the expectation of the original positive contraction and z
is the expectation of its restriction to the clean interval. The
function τ gives its product-state expectation. D is the dimension
of the ambient space, which may exceed the family size. -/
theorem Selected.families (hc : Selected X ω v n b l ε δ G p s)
    (hD : 0 ≤ D) (hG : 0 < G)
    (hw : ∀ i, 0 ≤ w i) (hmin : ∀ i, G*(n:ℝ)^(-p) ≤ D*w i)
    (hδ : δ ≤ 1) (hC : 0 < C) (hF : 0 ≤ F) (ha : 0 < a)
    (ht : 0 ≤ T) (ht' : T ≤ d*l)
    (he : ∀ i, 0 ≤ η i) (he' : ∀ i, η i ≤ (l:ℝ)^(-1-δ/2))
    (hh : ∀ j ∈ s, ∀ i, 0 ≤ h j i) (hz : ∀ j ∈ s, ∀ i, 0 ≤ z j i)
    (hy : ∀ j ∈ s, ∀ i, 0 ≤ y j i)
    (hs : ∀ j ∈ s, ∀ i, y j i ≤ C*(√(h j i) + T*η i))
    (hloc : ∀ j ∈ s, ∀ i, |h j i-z j i| ≤ F * exp (-(a*l)))
    (hτ : ∀ j ∈ s, τ j ≤ A*(l:ℝ)^(-δ))
    (hmgf : ∑ i, w i * exp (∑ j ∈ s, z j i) ≤ exp ((exp 1-1)*(∑ j ∈ s, τ j))) :
    ((exceptions s y (threshold (cost C (F/a) d) A * (l:ℝ)^(-δ))).card : ℝ) ≤
      D*exp (-((n:ℝ)^(1-ε))) := by
  have hl : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l from le_trans (by decide : 1 ≤ 2) hc.length)
  refine hc.count (cost_pos hC (by positivity) _) hD hG hw hmin hτ ?_ hmgf
  intro j hj i
  exact witness_square (zero_lt_one.trans_le hl) (by positivity) ht ht' (he i) (he' i)
    (hh j hj i) (hz j hj i) (hy j hj i) (local_error ha hl hδ hF (hloc j hj i)) (hs j hj i)

end Mbl.Counting.MultipleCuts
