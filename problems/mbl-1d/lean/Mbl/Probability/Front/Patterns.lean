module

public import Mbl.Probability.Front.Trials
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Prescribed rare sites in a finite region

At each site there are two disjoint events, ordinary and separating.
For any collection of admissible patterns, we lower bound the
probability of realizing one pattern and keeping all other sites
ordinary, conditionally on arbitrary events outside the region.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter

namespace Mbl.Probability.Front

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ι → MeasurableSpace Ω}

namespace LocalLower

theorem site_of_independent {i : ι} {E : Set Ω} {p : ℝ} (hσ : ∀ i, σ i ≤ mΩ)
    (hi : iIndep σ μ) (hm : MeasurableSet[σ i] E) (hp : p ≤ μ.real E) :
    LocalLower σ μ {i} E p :=
  of_independent hσ hi (site_le_local (Set.mem_singleton i) _ hm) hp

theorem finite_inter {E : ι → Set Ω} {p : ι → ℝ}
    (s : Finset ι) (hm : ∀ i ∈ s, MeasurableSet[σ i] (E i))
    (h0 : ∀ i ∈ s, 0 ≤ p i) (hp : ∀ i ∈ s, LocalLower σ μ {i} (E i) (p i)) :
    LocalLower σ μ s (⋂ i ∈ s, E i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro B _; simp
  | @insert i s hi ih =>
    intro B hB
    have hBi : MeasurableSet[localSpace σ ({i} : Set ι)ᶜ] B := by
      have hs : (↑(insert i s) : Set ι)ᶜ ⊆ ({i} : Set ι)ᶜ := Set.compl_subset_compl.mpr
        (Set.singleton_subset_iff.mpr (mem_insert_self _ _))
      exact localSpace_mono hs _ hB
    have hBs : MeasurableSet[localSpace σ (s : Set ι)ᶜ] B := by
      have hs : (↑(insert i s) : Set ι)ᶜ ⊆ (s : Set ι)ᶜ :=
        Set.compl_subset_compl.mpr (fun _ h => mem_insert_of_mem h)
      exact localSpace_mono hs _ hB
    have hE : MeasurableSet[localSpace σ ({i} : Set ι)ᶜ] (⋂ j ∈ s, E j) := by
      apply s.measurableSet_biInter
      intro j hj
      have hn : j ∈ ({i} : Set ι)ᶜ := fun h => hi ((Set.mem_singleton_iff.mp h) ▸ hj)
      exact site_le_local hn _ (hm j (mem_insert_of_mem hj))
    have hs := ih (fun j hj => hm j (mem_insert_of_mem hj))
      (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => hp j (mem_insert_of_mem hj))
    rw [prod_insert hi, set_biInter_insert, Set.inter_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hs B hBs) (h0 i (mem_insert_self _ _))).trans
      (hp i (mem_insert_self _ _) _ (hE.inter hBi))

theorem disjoint_union [IsProbabilityMeasure μ] {κ : Type*} {F : κ → Set Ω} {p : ℝ}
    {s : Set ι} {t : Finset κ} (hσ : ∀ i, σ i ≤ mΩ)
    (hd : Set.PairwiseDisjoint (t : Set κ) F) (hm : ∀ k ∈ t, MeasurableSet (F k))
    (hp : ∀ k ∈ t, LocalLower σ μ s (F k) p) :
    LocalLower σ μ s (⋃ k ∈ t, F k) (t.card * p) := by
  intro B hB
  have hd' : Set.PairwiseDisjoint (t : Set κ) (fun k => F k ∩ B) :=
    fun _ hx _ hy hne => (hd hx hy hne).mono Set.inter_subset_left Set.inter_subset_left
  have hb : MeasurableSet B := localSpace_le hσ _ _ hB
  rw [Set.iUnion₂_inter, measureReal_biUnion_finset hd' (fun k hk => (hm k hk).inter hb)]
  have hh := sum_le_sum (s := t) (f := fun _ => p * μ.real B)
    (g := fun k => μ.real (F k ∩ B)) (fun k hk => hp k hk B hB)
  simpa only [sum_const, nsmul_eq_mul, mul_assoc] using hh

end LocalLower

variable [DecidableEq ι] {O D : ι → Set Ω} {s t : Finset ι}
    {F : Finset (Finset ι)} {a d : ℝ}

def pattern (O D : ι → Set Ω) (s t : Finset ι) :=
  ⋂ i ∈ s, if i ∈ t then D i else O i

def realize (O D : ι → Set Ω) (s : Finset ι) (F : Finset (Finset ι)) :=
  ⋃ t ∈ F, pattern O D s t

omit mΩ in
lemma pattern_measurable (ho : ∀ i, MeasurableSet[σ i] (O i))
    (hd : ∀ i, MeasurableSet[σ i] (D i)) (s t : Finset ι) :
    MeasurableSet[localSpace σ s] (pattern O D s t) := by
  apply s.measurableSet_biInter
  intro i hi
  apply site_le_local (σ := σ) (s := (s : Set ι)) hi
  split
  · exact hd i
  exact ho i

omit mΩ in
lemma realize_measurable (ho : ∀ i, MeasurableSet[σ i] (O i))
    (hd : ∀ i, MeasurableSet[σ i] (D i)) (s : Finset ι) (F : Finset (Finset ι)) :
    MeasurableSet[localSpace σ s] (realize O D s F) :=
  F.measurableSet_biUnion (fun t _ => pattern_measurable ho hd s t)

omit mΩ in
lemma pattern_ordinary {ω : Ω} (h : ω ∈ pattern O D s t) {i : ι} (hi : i ∈ s)
    (hn : i ∉ t) : ω ∈ O i := by
  simpa only [ite_eq_right hn] using Set.mem_iInter₂.mp h i hi

omit mΩ in
lemma pattern_separating {ω : Ω} (h : ω ∈ pattern O D s t) {i : ι} (hi : i ∈ s)
    (ht : i ∈ t) : ω ∈ D i := by
  simpa only [ite_eq_left ht] using Set.mem_iInter₂.mp h i hi

omit mΩ in
theorem pattern_disjoint (hf : ∀ t ∈ F, t ⊆ s) (hx : ∀ i, Disjoint (O i) (D i)) :
    Set.PairwiseDisjoint (F : Set (Finset ι)) (pattern O D s) := by
  apply Set.pairwiseDisjoint_iff.mpr
  intro t ht u hu
  rintro ⟨ω,hw,hw'⟩
  have hsub {t u : Finset ι} (hs : t ⊆ s) (hw : ω ∈ pattern O D s t)
      (hw' : ω ∈ pattern O D s u) : t ⊆ u := by
    intro i hi
    by_contra hn
    exact Set.disjoint_left.mp (hx i) (pattern_ordinary hw' (hs hi) hn)
      (pattern_separating hw (hs hi) hi)
  exact Subset.antisymm (hsub (hf t ht) hw hw') (hsub (hf u hu) hw' hw)


lemma pattern_lower (ht : t ⊆ s) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (ho : ∀ i, MeasurableSet[σ i] (O i)) (hD : ∀ i, MeasurableSet[σ i] (D i))
    (h₁ : ∀ i ∈ s, LocalLower σ μ {i} (O i) a) (h₂ : ∀ i ∈ t, LocalLower σ μ {i} (D i) d) :
    LocalLower σ μ s (pattern O D s t) (a^s.card * d^t.card) := by
  let p := fun i => a * (if i ∈ t then d else 1)
  have he : ∏ i ∈ s, p i = a^s.card * d^t.card := by
    unfold p
    rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr ht, prod_const, prod_const]
  rw [← he]
  apply LocalLower.finite_inter
  · intro i hi
    split
    · exact hD i
    exact ho i
  · intro i hi
    unfold p
    split <;> positivity
  · intro i hi
    unfold p
    split
    · rename_i hit
      exact (h₂ i hit).mono (mul_le_of_le_one_left hd ha₁)
    rw [mul_one]
    exact h₁ i hi

theorem realize_lower [IsProbabilityMeasure μ] {k : ℕ} (hσ : ∀ i, σ i ≤ mΩ)
    (hf : ∀ t ∈ F, t ⊆ s ∧ t.card = k) (hx : ∀ i, Disjoint (O i) (D i))
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (ho : ∀ i, MeasurableSet[σ i] (O i)) (hD : ∀ i, MeasurableSet[σ i] (D i))
    (h₁ : ∀ i ∈ s, LocalLower σ μ {i} (O i) a)
    (h₂ : ∀ t ∈ F, ∀ i ∈ t, LocalLower σ μ {i} (D i) d) :
    LocalLower σ μ s (realize O D s F) (F.card * (a^s.card * d^k)) := by
  refine LocalLower.disjoint_union hσ (pattern_disjoint (fun t ht => (hf t ht).1) hx)
    (fun t _ => localSpace_le hσ _ _ (pattern_measurable ho hD s t)) ?_
  intro t ht
  rw [← (hf t ht).2]
  exact pattern_lower (hf t ht).1 ha ha₁ hd ho hD h₁ (h₂ t ht)

lemma ordinary_exp {x : ℝ} (hx : 0 ≤ x) (h : 2*x ≤ 1) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) (by linarith : 0 ≤ 1-x)
  nlinarith

lemma ordinary_region {r C b : ℝ} {n : ℕ} (hr : 0 < r) (hC : 0 ≤ C) (he : 2*C ≤ r)
    (hn : (n : ℝ) ≤ b*r) :
    Real.exp (-(2*b*C)) ≤ (1-C/r)^n := by
  have hx : 0 ≤ C/r := div_nonneg hC hr.le
  have ht : 2*(C/r) ≤ 1 := by rw [← mul_div_assoc, div_le_iff₀ hr, one_mul]; exact he
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (ordinary_exp hx ht) n)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right hn hx
  rw [mul_assoc, mul_div_cancel₀ C hr.ne'] at h
  linarith

/-- With order r sites and order r^k allowed k-tuples, the success
probability is uniformly positive. The constant depends only on
the one-site bounds, the volume ratio and the density of choices. -/
theorem realize_uniform [IsProbabilityMeasure μ] {k : ℕ} {r C c b α : ℝ}
    (hσ : ∀ i, σ i ≤ mΩ) (hf : ∀ t ∈ F, t ⊆ s ∧ t.card = k)
    (hr : 0 < r) (hC : 0 ≤ C) (hc : 0 ≤ c) (he : 2*C ≤ r)
    (hn : (s.card : ℝ) ≤ b*r) (hcount : α * r^k ≤ F.card)
    (hx : ∀ i, Disjoint (O i) (D i))
    (ho : ∀ i, MeasurableSet[σ i] (O i)) (hD : ∀ i, MeasurableSet[σ i] (D i))
    (h₁ : ∀ i ∈ s, LocalLower σ μ {i} (O i) (1-C/r))
    (h₂ : ∀ t ∈ F, ∀ i ∈ t, LocalLower σ μ {i} (D i) (c/r)) :
    LocalLower σ μ s (realize O D s F) (α * (Real.exp (-(2*b*C)) * c^k)) := by
  have ha : 0 ≤ 1-C/r :=
    sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith))
  have ha₁ : 1-C/r ≤ 1 := sub_le_self _ (by positivity)
  apply (realize_lower hσ hf hx ha ha₁ (by positivity) ho hD h₁ h₂).mono
  have heq : α * (Real.exp (-(2*b*C)) * c^k) =
      (α * r^k) * (Real.exp (-(2*b*C)) * (c/r)^k) := by
    rw [div_pow]
    field_simp
  rw [heq]
  exact mul_le_mul hcount
    (mul_le_mul_of_nonneg_right (ordinary_region hr hC he hn) (by positivity))
    (by positivity) (by positivity)

end Mbl.Probability.Front
