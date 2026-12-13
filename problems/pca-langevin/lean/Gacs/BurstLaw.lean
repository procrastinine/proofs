import Gacs.PowerThreshold

/-!
# Classical bursts with arbitrary correlations

A finite list of possible disturbances is given. When a disturbance occurs,
every update in its support is allowed to fail. Only an upper bound on the
probability of simultaneous occurrence of any specified disturbances is used.
Ordinary independent Bernoulli disturbances give examples attaining these
bounds. Probabilities here are finite sums.
-/

open Real Gacs.Toom Gacs.Hybrid Gacs.Hybrid.Power

noncomputable section

namespace Gacs.Bursts

/-- Indices label possible bursts, each affecting a finite set of updates. -/
structure Source where
  G : Finset ℕ
  sites : ℕ → Finset Pt
  cost : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ cost i

namespace Source

variable (s : Source)

def hit (u : Pt) := s.G.filter fun i => u ∈ s.sites i

def faults (M : Finset ℕ) : Set Pt :=
  {u | ∃ i ∈ s.hit u, i ∈ M}

/-- Total rates on supports of size at least `k` through one update. -/
def Tail (p ρ : ℝ) : Prop :=
  ∀ u k, 1 ≤ k → (∑ i ∈ s.hit u with k ≤ (s.sites i).card, s.cost i) ≤ ρ / (k:ℝ)^p

def weight (w : Finset ℕ → ℝ) (A : Set (Finset ℕ)) : ℝ := by
  classical
  exact ∑ M ∈ s.G.powerset, if M ∈ A then w M else 0

structure Law where
  w : Finset ℕ → ℝ
  pos : ∀ M ⊆ s.G, 0 ≤ w M
  total : ∑ M ∈ s.G.powerset, w M = 1
  product : ∀ D : Finset ℕ, s.weight w {M | D ⊆ M} ≤ ∏ i ∈ D, s.cost i

variable {s} (P : s.Law)

namespace Law

def prob (A : Set (Finset ℕ)) := s.weight P.w A

theorem nonneg (A : Set (Finset ℕ)) : 0 ≤ P.prob A := by
  classical
  exact Finset.sum_nonneg fun M h => ite_nonneg (P.pos M (Finset.mem_powerset.mp h)) le_rfl

theorem mono {A C : Set (Finset ℕ)} (h : A ⊆ C) : P.prob A ≤ P.prob C := by
  classical
  unfold prob weight
  refine Finset.sum_le_sum ?_
  intro M hm
  have hp := P.pos M (Finset.mem_powerset.mp hm)
  by_cases ha : M ∈ A
  · simp [ha, h ha]
  · rw [ite_eq_right ha]
    exact ite_nonneg hp le_rfl

theorem union {ι : Type*} (A : Set (Finset ℕ)) (s' : Finset ι) (f : ι → Set (Finset ℕ))
    (h : ∀ M ⊆ s.G, M ∈ A → ∃ i ∈ s', M ∈ f i) :
    P.prob A ≤ ∑ i ∈ s', P.prob (f i) := by
  classical
  unfold prob weight
  rw [Finset.sum_comm (s := s')]
  refine Finset.sum_le_sum ?_
  intro M hm
  have hs := Finset.mem_powerset.mp hm
  have hp := P.pos M hs
  have hn (i : ι) (_ : i ∈ s') : 0 ≤ if M ∈ f i then P.w M else 0 := ite_nonneg hp le_rfl
  split
  · rename_i ha
    obtain ⟨i, hi, hf⟩ := h M hs ha
    simpa only [ite_eq_left hf] using Finset.single_le_sum hn hi
  · exact Finset.sum_nonneg hn

theorem two (A B C : Set (Finset ℕ)) (h : ∀ M ∈ A, M ∈ B ∨ M ∈ C) :
    P.prob A ≤ P.prob B + P.prob C := by
  let f : Bool → Set (Finset ℕ) := fun b => if b then B else C
  have hh : ∀ M ⊆ s.G, M ∈ A → ∃ i ∈ (Finset.univ : Finset Bool), M ∈ f i := by
    intro M _ ha
    rcases h M ha with hb | hc
    · exact ⟨true, Finset.mem_univ _, hb⟩
    · exact ⟨false, Finset.mem_univ _, hc⟩
  simpa [f, add_comm] using P.union A _ f hh

theorem count (f : ℕ → Set (Finset ℕ)) (g : ℕ → ℝ) (hg : Summable g)
    (h : ∀ i, P.prob (f i) ≤ g i) : P.prob (⋃ j, f j) ≤ ∑' j, g j := by
  classical
  have hS : ∀ a, ∃ j, a ∈ ⋃ i, f i → a ∈ f j := by
    intro a
    by_cases h' : a ∈ ⋃ i, f i
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h'
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (h' h).elim⟩
  choose m hm using hS
  let J := s.G.powerset.image m
  refine (P.union _ J f ?_).trans ((Finset.sum_le_sum fun i _ => h i).trans
    (hg.sum_le_tsum J (fun i _ => (P.nonneg _).trans (h i))))
  exact fun M hs h => ⟨m M, Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hs), hm M h⟩

/-- Conditioning by requiring the events `D` and forbidding `L`, without normalizing. -/
def event (A : Set (Finset ℕ)) (L D : Finset ℕ) : Set (Finset ℕ) :=
  {M | M ∈ A ∧ Disjoint L M ∧ D ⊆ M}

def records : RecordBound Pt (Finset ℕ) where
  gates := s.G
  near := s.hit
  sub := fun _ => Finset.filter_subset _ _
  fails := s.faults
  b := s.cost
  nonneg := s.nonneg
  amp A L D := P.prob (event A L D)
  pos := fun _ _ _ => P.nonneg _
  norm A L D _ := (P.mono (A := event A L D) (C := {M | D ⊆ M})
    (fun _ h => h.2.2)).trans (P.product D)
  split A L D i _ _ _ := by
    apply P.two
    rintro M ⟨ha, hl, hd⟩
    by_cases hi : i ∈ M
    · exact Or.inr ⟨ha, hl, Finset.insert_subset hi hd⟩
    · exact Or.inl ⟨ha, Finset.disjoint_insert_left.mpr ⟨hi,hl⟩, hd⟩
  union A L D S f h := by
    apply P.union
    rintro M _ ⟨ha,hl,hd⟩
    obtain ⟨i,hi,hf⟩ := h M ha
    exact ⟨i,hi,hf,hl,hd⟩
  zero A L D _ h := by
    classical
    apply Finset.sum_eq_zero
    intro M _
    apply ite_eq_right
    rintro ⟨ha,hl,_⟩
    obtain ⟨u,⟨i,hi,hm⟩,hu⟩ := h M ha
    exact Finset.disjoint_left.mp hl (hu hi) hm

theorem amp_eq (A : Set (Finset ℕ)) : P.records.amp A ∅ ∅ = P.prob A := by
  change P.prob (event A ∅ ∅) = _
  congr 1
  ext M
  simp [event]

theorem aggregates : Aggregates P.records := by
  unfold Aggregates
  simp_rw [P.amp_eq]
  exact ⟨P.two, P.count⟩

theorem localTail {p ρ : ℝ} (h : s.Tail p ρ) : LocalTail P.records p ρ := by
  refine ⟨fun i => (s.sites i).card, ?_, h⟩
  intro W i
  apply Finset.card_le_card
  intro u hu
  exact (Finset.mem_filter.mp (show i ∈ s.hit u from (Finset.mem_filter.mp hu).2)).2

end Law
end Source
end Gacs.Bursts

namespace Gacs.Bursts.Source

variable (s : Source)

/-- Independent activation of the bursts. -/
def independentWeight (M : Finset ℕ) :=
  (∏ i ∈ M, s.cost i) * ∏ i ∈ s.G \ M, (1 - s.cost i)

theorem independent_product (D : Finset ℕ) (hd : D ⊆ s.G) :
    s.weight s.independentWeight {M | D ⊆ M} = ∏ i ∈ D, s.cost i := by
  classical
  let f := fun i => if i ∈ D then 0 else 1 - s.cost i
  have hh : (∏ i ∈ s.G, (s.cost i + f i)) = ∏ i ∈ D, s.cost i := by
    rw [← Finset.inter_eq_right.mpr hd, ← Finset.prod_ite_mem]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ D <;> simp [f, hi]
  rw [← hh, Finset.prod_add]
  refine Finset.sum_congr rfl ?_
  intro M hm
  simp only [Set.mem_ofPred_eq]
  by_cases h : D ⊆ M
  · rw [ite_eq_left h]
    unfold independentWeight
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ D := fun hh => (Finset.mem_sdiff.mp hi).2 (h hh)
    simp [f, hn]
  · obtain ⟨i, hi, him⟩ := Finset.not_subset.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hd hi, him⟩)
      (by simp [f, hi] : f i = 0), mul_zero]

def independent (hc : ∀ i ∈ s.G, s.cost i ≤ 1) : s.Law where
  w := s.independentWeight
  pos M h := mul_nonneg (Finset.prod_nonneg fun i _ => s.nonneg i)
    (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hc i (Finset.mem_sdiff.mp hi).1))
  total := by
    rw [show (1:ℝ) = ∏ i ∈ s.G, (s.cost i + (1-s.cost i)) by simp,
      Finset.prod_add]
    rfl
  product D := by
    by_cases hd : D ⊆ s.G
    · exact (s.independent_product D hd).le
    · apply le_trans _ (Finset.prod_nonneg fun i _ => s.nonneg i)
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro M hm
      exact ite_eq_right (fun h => hd (Finset.Subset.trans h (Finset.mem_powerset.mp hm)))

theorem empty_prob_le (hc : ∀ i ∈ s.G, s.cost i ≤ 1) :
    (s.independent hc).prob {∅} ≤ Real.exp (-(∑ i ∈ s.G, s.cost i)) := by
  classical
  have h : (s.independent hc).prob {∅} = ∏ i ∈ s.G, (1 - s.cost i) := by
    unfold Law.prob weight
    rw [Finset.sum_eq_single_of_mem ∅ (by simp)]
    · simp [independent, independentWeight]
    · intro M _ hm
      simp [hm]
  rw [h, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hc i hi))
  intro i _
  linarith [Real.add_one_le_exp (-s.cost i)]

end Gacs.Bursts.Source

namespace Gacs.Bursts

/-- Uniformity in all finite lists, horizons and supports. Every marked update may
be set to false. The monotonicity of the rule gives the same guarantee for arbitrary
choices of what to write on the marked updates. -/
def Stable (p : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (s : Source) (P : s.Law), s.Tail p ρ →
      ∀ t x, P.prob {M | lowHistory necStep (s.faults M) t x = false} ≤ δ

theorem stable {p : ℝ} (hp : 2 < p) : Stable p := by
  intro δ hδ
  obtain ⟨B,hB,hb⟩ := choose_base hp
  obtain ⟨K,N,ε,hK,hN,hε,hk,h⟩ := parameters hB hδ
  have hr := rate_pos B
  refine ⟨ε/rate B, by positivity, ?_⟩
  intro s P ht t x
  have hd := decay_of_local _ hp (by positivity) (P.localTail ht) hB hb
  rw [div_mul_cancel₀ _ hr.ne'] at hd
  cases t with
  | zero =>
    have h₀ : P.prob {M | lowHistory necStep (s.faults M) 0 x = false} = 0 := by
      simp [Source.Law.prob, Source.weight, lowHistory_zero]
    exact h₀.le.trans hδ.le
  | succ t =>
    rw [← P.amp_eq]
    refine (record_estimate _ P.aggregates hB hK hN hε.le hd hk t x _ ?_).trans h
    exact fun M h => ⟨lowHistory _ (s.faults M), fun _ => rfl, violSet_lowHistory_subset .., h⟩

end Gacs.Bursts
