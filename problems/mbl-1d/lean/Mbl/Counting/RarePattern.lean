module

public import Mbl.Counting.RarePatternGeometry
public import Mbl.Counting.RarePatternTarget

/-!
# Almost constant intervals in a random field

The selected cuts work for every sufficiently large box containing
the origin. For independent fields with a common bounded distribution
the target is deterministic and can be chosen once for each length.
A conditional small-ball lower bound also suffices.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.RarePattern

open MeasureTheory ProbabilityTheory Filter Finset Mbl.Probability.Front
open scoped Function

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {W ε : ℝ} {v : ℕ → ℝ}

/-- The test concerns all 2l sites surrounding a cut. -/
def clean (X : ℤ → Ω → ℝ) (l : ℕ) (v : ℝ) (c : ℤ) :=
  ⋂ i ∈ sites l c, X i ⁻¹' near l v

omit mΩ in
theorem mem_clean {ω : Ω} {l : ℕ} {u : ℝ} {c : ℤ} :
    ω ∈ clean X l u c ↔ ∀ i ∈ sites l c, |X i ω-u| ≤ 1/(l:ℝ)^4 :=
  Set.mem_iInter₂

abbrev fieldSpace (X : ℤ → Ω → ℝ) (i : ℤ) := MeasurableSpace.comap (X i) inferInstance

omit mΩ in
theorem measurable_clean (X : ℤ → Ω → ℝ) (l : ℕ) (u : ℝ) (c : ℤ) :
    MeasurableSet[localSpace (fieldSpace X) (sites l c)] (clean X l u c) := by
  apply Finset.measurableSet_biInter
  intro i hi
  exact site_le_local (show i ∈ (sites l c : Set ℤ) from hi) _
    (show MeasurableSet[fieldSpace X i] _ from ⟨_,measurable_near l u,rfl⟩)

omit [IsProbabilityMeasure μ] in
theorem clean_lower {l : ℕ} {u : ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hm : ∀ i : ℤ, LocalLower (fieldSpace X) μ {i} (X i ⁻¹' near l u) p) (c : ℤ) :
    LocalLower (fieldSpace X) μ (sites l c) (clean X l u c) (p^(2*l)) := by
  simpa only [clean,prod_const,card_sites] using
    LocalLower.finite_inter (σ := fieldSpace X) (μ := μ) (E := fun i => X i ⁻¹' near l u) (p := fun _ => p)
      (sites l c) (fun _ _ => ⟨_,measurable_near l u,rfl⟩)
      (fun _ _ => hp) (fun i _ => hm i)

omit mΩ in
private theorem select {n l : ℕ} {b : ℤ} {ω : Ω} {u q : ℝ} (hl : 0 < l)
    (h : q < ((hits (fun m => clean X l u (midpoint n l b m))
      (range (n/(4*l))) ω).card : ℝ)) :
    ∃ s : Finset ℤ, q < (s.card : ℝ) ∧ (s : Set ℤ).PairwiseDisjoint (sites l) ∧
      ∀ c ∈ s, Central n l b c ∧ ω ∈ clean X l u c := by
  let t := hits (fun m => clean X l u (midpoint n l b m)) (range (n/(4*l))) ω
  refine ⟨t.image (midpoint n l b),?_,?_,?_⟩
  · rw [card_image_of_injective _ (midpoint_injective hl)]
    exact h
  · intro i hi j hj hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨d,_,rfl⟩ := mem_image.mp hj
    exact disjoint_coe.mp (trials_disjoint n l b (fun e : a = d => hne (by rw [e])))
  · intro c hc
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hc
    obtain ⟨hr,he⟩ := mem_hits.mp hm
    exact ⟨midpoint_central (mem_range.mp hr),he⟩

/-- For each large n we ask for disjoint, centrally placed cuts in
every interval of n sites containing zero. -/
def Many (X : ℤ → Ω → ℝ) (ε : ℝ) (v : ℕ → ℝ) (ω : Ω) (n : ℕ) : Prop :=
  let l := radius ε n
  2 ≤ l ∧ √(Real.log n) ≤ (l:ℝ) ∧ ∀ b : ℤ, b ≤ 0 → 0 < b+n →
    ∃ s : Finset ℤ, (n:ℝ)^(1-ε) < (s.card : ℝ) ∧ (s : Set ℤ).PairwiseDisjoint (sites l) ∧
      ∀ c ∈ s, Central n l b c ∧ ∀ i ∈ sites l c, |X i ω - v l| ≤ 1/(l:ℝ)^4

/-- The count uses only disjoint tests. More cuts can qualify if one
also tests the intermediate positions. -/
def count (X : ℤ → Ω → ℝ) (v : ℕ → ℝ) (n : ℕ) (b : ℤ) (l : ℕ) (ω : Ω) :=
  (hits (fun m => clean X l (v l) (midpoint n l b m)) (range (n/(4*l))) ω).card

private def tests (W : ℝ) (n : ℕ) :=
  ((starts n) ×ˢ Icc 1 n).filter fun z => 4*Real.log n ≤ expected W n z.2 / 4

private theorem tests_bound (W : ℝ) (n : ℕ) : (tests W n).card ≤ n^2 := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_starts,Nat.card_Icc,pow_two]
  simp

variable (hX : ∀ i, Measurable (X i)) (hW : 0 ≤ W)
    (hs : ∀ l : ℕ, 0 < l → ∀ i : ℤ,
      LocalLower (fieldSpace X) μ {i} (X i ⁻¹' near l (v l)) (mass W l))

include hX hW hs

/-- Probability bound before the choice of the radius. -/
theorem count_tail (n : ℕ) (b : ℤ) {l : ℕ} (hl : 0 < l) (q : ℝ) :
    μ.real {ω | (count X v n b l ω : ℝ) ≤ q} ≤
      Real.exp (q - expected W n l / 2) := by
  have hσ (i) : fieldSpace X i ≤ mΩ := (hX i).comap_le
  unfold count expected
  conv_rhs => rw [← card_range (n/(4*l))]
  exact conditional_tail hσ (trials_disjoint n l b) (fun _ => measurable_clean _ _ _ _)
    (pow_le_one₀ (mass_pos hW _).le (mass_le_one hW _))
    (fun _ _ => clean_lower (mass_pos hW _).le (hs _ hl) _) q

/-- At the stated logarithmic radius the probability of too few
successes in a given box is stretched exponentially small. -/
theorem failure (hε : 0 < ε) (he : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℤ,
      μ.real {ω | (count X v n b (radius ε n) ω : ℝ) ≤ (n:ℝ)^(1-ε)} ≤
        Real.exp (-((n:ℝ)^(1-ε/2)/4)) := by
  filter_upwards [radius_bounds hε he,expected_lower hW hε he,enough_trials hW hε he,
    eventually_ge_atTop 1] with n hr hm ht hn
  intro b
  have hl : 0 < radius ε n := lt_of_lt_of_le (by decide : 0 < 2) hr.1
  refine (count_tail hX hW hs n b hl _).trans (Real.exp_le_exp.mpr ?_)
  linarith [Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)]

/-- A single event of full probability works at every eligible radius.
The condition on the expected count is deterministic. -/
theorem simultaneous :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ b : ℤ, b ≤ 0 → 0 < b+n → ∀ l : ℕ, 1 ≤ l → l ≤ n →
      4*Real.log n ≤ expected W n l / 4 →
      expected W n l / 4 < (count X v n b l ω : ℝ) := by
  let E (n : ℕ) (z : ℤ × ℕ) (m : ℕ) := clean X z.2 (v z.2) (midpoint n z.2 z.1 m)
  let t (n : ℕ) (z : ℤ × ℕ) := range (n/(4*z.2))
  let q (n : ℕ) (z : ℤ × ℕ) := expected W n z.2 / 4
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ z ∈ tests W n,
      q n z < ((hits (E n z) (t n z) ω).card : ℝ) := by
    refine ae_counts 2 (Eventually.of_forall (tests_bound W)) ?_
    refine Eventually.of_forall fun n z hz => ?_
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have hl := (mem_Icc.mp (mem_product.mp hm).2).1
    refine (count_tail hX hW hs n z.1 hl (q n z)).trans (Real.exp_le_exp.mpr ?_)
    unfold q
    norm_num
    linarith
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with n hn
  intro b hb hb' l hl hl' ht
  exact hn (b,l) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_starts.mpr ⟨hb,hb'⟩,mem_Icc.mpr ⟨hl,hl'⟩⟩,ht⟩)

/-- A conditional lower bound at single sites suffices. A single event
of full probability covers all real ε between zero and one. -/
theorem conditional :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, Many X ε v ω n := by
  filter_upwards [simultaneous hX hW hs] with ω hω
  intro ε hε he
  filter_upwards [hω,radius_bounds hε he,enough_trials hW hε he,eventually_gt_atTop 0]
    with n hn hr ht hn'
  have hp : 0 < (n:ℝ) := by positivity
  have hl : 0 < radius ε n := lt_of_lt_of_le (by decide : 0 < 2) hr.1
  have hl' : radius ε n ≤ n := Nat.cast_le.mp (hr.2.2.1.trans
    (by linarith [Real.log_le_sub_one_of_pos hp]))
  have hq := Real.rpow_pos_of_pos hp (1-ε)
  refine ⟨hr.1,hr.2.1,fun b hb hb' => ?_⟩
  have hu := hn b hb hb' _ hl hl' (by linarith)
  have hv : (n:ℝ)^(1-ε) < (count X v n b (radius ε n) ω : ℝ) := by
    linarith [Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn')]
  obtain ⟨s,hc,hd,ha⟩ := select hl hv
  exact ⟨s,hc,hd,fun c h => ⟨(ha c h).1,mem_clean.mp (ha c h).2⟩⟩

omit hs in
/-- Every common bounded marginal is allowed, in particular an atomic
or singular one. The target sequence is independent of the sample. -/
theorem iid {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hi : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = ρ) (hρ : ρ.real (Set.Icc (-W) W) = 1) :
    ∃ v : ℕ → ℝ, (∀ l, |v l| ≤ W) ∧
      ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, Many X ε v ω n := by
  obtain ⟨v,hv,hm⟩ := targets hW hρ
  refine ⟨v,hv,conditional hX hW ?_⟩
  intro l hl i
  refine LocalLower.site_of_independent (fun j => (hX j).comap_le) hi.iIndep
    ⟨_,measurable_near l (v l),rfl⟩ ?_
  have hu := hm l hl
  rw [← hlaw i,measureReal_def,Measure.map_apply (hX i) (measurable_near _ _)] at hu
  exact hu

end Mbl.Counting.RarePattern
