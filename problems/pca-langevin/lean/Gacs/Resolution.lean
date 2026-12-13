import Gacs.Born

/-!
# Changing resolution when large interactions are allowed

A test can fail if an incident operation differs from its reference. A single
operation can be incident to many tests. The expansion below removes the tests
it touched and recomputes the number of incidences on the remaining region.
Its cost is charged only once. At the next scale one needs to cover only those
regions in which a witness could still occur.
-/

open Real
open scoped NNReal

noncomputable section

namespace Gacs.Hybrid

/-- The norm selected by an output event, with some operations made ideal and
some replaced by differences. The selected output vanishes if every accepted
label would violate a test whose incident operations have all been made ideal. -/
structure RecordBound (U Ω : Type*) where
  gates : Finset ℕ
  near : U → Finset ℕ
  sub : ∀ u, near u ⊆ gates
  fails : Ω → Set U
  b : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ b i
  amp : Set Ω → Finset ℕ → Finset ℕ → ℝ
  pos : ∀ B L D, 0 ≤ amp B L D
  norm : ∀ B L D, Disjoint L D → amp B L D ≤ ∏ i ∈ D, b i
  split : ∀ B L D i, Disjoint L D → i ∉ L → i ∉ D →
    amp B L D ≤ amp B (insert i L) D + amp B L (insert i D)
  union : ∀ B L D (S : Finset (Finset U)) (f : Finset U → Set Ω),
    (∀ a ∈ B, ∃ V ∈ S, a ∈ f V) → amp B L D ≤ ∑ V ∈ S, amp (f V) L D
  zero : ∀ B L D, Disjoint L D →
    (∀ a ∈ B, ∃ u ∈ fails a, near u ⊆ L) → amp B L D = 0

namespace RecordBound

variable {U Ω : Type*} (r : RecordBound U Ω)

/-- Number of remaining tests affected by operation `i`. -/
def degree (W : Finset U) (i : ℕ) : ℕ := (W.filter fun u => i ∈ r.near u).card

theorem degree_mono {W V : Finset U} (h : W ⊆ V) (i : ℕ) :
    r.degree W i ≤ r.degree V i := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hw, hi⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨h hw, hi⟩

theorem degree_pos {W : Finset U} {i : ℕ} : 0 < r.degree W i ↔
    ∃ u ∈ W, i ∈ r.near u := by
  simp [degree, Finset.card_pos, Finset.Nonempty]

/-- The surviving tests are disjoint from the already inserted differences. -/
def Fresh (W : Finset U) (D : Finset ℕ) : Prop :=
  ∀ u ∈ W, Disjoint (r.near u) D

/-- Each accepted output has at least `l` failed tests inside the intersection
of the remaining set with a single witness region. -/
def Event (F : Set (Finset U)) (W : Finset U) (l : ℝ) (B : Set Ω) : Prop := by
  classical
  exact ∀ a ∈ B, ∃ T ∈ F, l ≤ ((W.filter fun u => u ∈ T ∧ u ∈ r.fails a).card : ℝ)

theorem event_remove {F : Set (Finset U)} {W : Finset U} {l : ℝ} {B : Set Ω}
    (h : r.Event F W l B) (i : ℕ) :
    r.Event F (W.filter fun u => i ∉ r.near u) (l - r.degree W i) B := by
  classical
  intro a ha
  obtain ⟨T, ht, hT⟩ := h a ha
  refine ⟨T, ht, ?_⟩
  let bad := fun u => u ∈ T ∧ u ∈ r.fails a
  let s := W.filter bad
  let x := (W.filter fun u => i ∉ r.near u).filter bad
  let y := W.filter fun u => i ∈ r.near u
  have hs : s ⊆ x ∪ y := by
    intro u hu
    obtain ⟨hw, hb⟩ := Finset.mem_filter.mp hu
    by_cases hi : i ∈ r.near u
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hi⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, hi⟩, hb⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le x y)
  exact sub_le_iff_le_add.mpr (hT.trans (by exact_mod_cast hc))

/-- With no differences touching the remaining tests, if all their incident
operations are ideal then a positive count of failures is impossible. -/
theorem no_tests {F : Set (Finset U)} {W : Finset U} {l : ℝ} {B : Set Ω}
    {L D : Finset ℕ} (hd : Disjoint L D) (hl : 0 < l)
    (h : r.Event F W l B) (hc : ∀ i ∈ r.gates, i ∉ L → r.degree W i ≤ 0) :
    r.amp B L D = 0 := by
  classical
  refine r.zero B L D hd ?_
  intro a ha
  obtain ⟨T, _, ht⟩ := h a ha
  have hp := hl.trans_le ht
  have hp' : 0 < (W.filter fun u => u ∈ T ∧ u ∈ r.fails a).card := by exact_mod_cast hp
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hp'
  obtain ⟨hw, _, hf⟩ := Finset.mem_filter.mp hu
  refine ⟨u, hf, ?_⟩
  intro i hi
  by_contra hn
  exact (hc i (r.sub u hi) hn).not_gt ((r.degree_pos).mpr ⟨u, hw, hi⟩)

/-- The envelope at one scale. `q` caps the number of relevant tests per operation,
`s` is an exponential weight and `h` is the accumulated allowance in test units. -/
def Envelope (F : Set (Finset U)) (q : ℕ) (s h : ℝ) : Prop :=
  ∀ W L D, Disjoint L D → r.Fresh W D →
    (∀ i ∈ r.gates, i ∉ L → r.degree W i ≤ q) →
    ∀ l B, r.Event F W l B →
    r.amp B L D ≤ exp (s * (h - l)) * ∏ i ∈ D, r.b i

theorem envelope_zero (F : Set (Finset U)) {s : ℝ} (hs : 0 ≤ s) :
    r.Envelope F 0 s 0 := by
  intro W L D hd _ hc l B he
  have hn := Finset.prod_nonneg (s := D) fun i _ => r.nonneg i
  rcases le_or_gt l 0 with h | h
  · exact (r.norm B L D hd).trans (le_mul_of_one_le_left hn
      (one_le_exp_iff.mpr (mul_nonneg hs (sub_nonneg.mpr h))))
  · rw [r.no_tests hd h he hc]
    exact mul_nonneg (exp_pos _).le hn

/-- The cap by the norm of the entire term permits a decrease of slope with
the allowance unchanged. -/
theorem weaken {F : Set (Finset U)} {q : ℕ} {s s' h : ℝ}
    (hE : r.Envelope F q s h) (hs' : 0 ≤ s') (hs : s' ≤ s) :
    r.Envelope F q s' h := by
  intro W L D hd hf hc l B he
  have hn := Finset.prod_nonneg (s := D) fun i _ => r.nonneg i
  rcases le_total l h with hh | hh
  · exact (r.norm B L D hd).trans (le_mul_of_one_le_left hn
      (one_le_exp_iff.mpr (mul_nonneg hs' (sub_nonneg.mpr hh))))
  exact (hE W L D hd hf hc l B he).trans
    (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr hh))) hn)

/-- Expand a finite set of operations which includes all that exceed the
preceding cap. This estimate is valid even with previously frozen differences.
The sum in the exponent uses the incidence counts before this expansion. -/
theorem expand {F : Set (Finset U)} {q : ℕ} {s h : ℝ}
    (hE : r.Envelope F q s h) (hs : 0 ≤ s) (J : Finset ℕ)
    (W : Finset U) (L D : Finset ℕ) (l : ℝ) (B : Set Ω)
    (hd : Disjoint L D) (hf : r.Fresh W D) (he : r.Event F W l B)
    (hl : Disjoint J L) (hj : Disjoint J D)
    (hc : ∀ i ∈ r.gates, i ∉ L → i ∉ J → r.degree W i ≤ q) :
    r.amp B L D ≤
      exp (s * (h - l) + ∑ i ∈ J, r.b i * exp (s * r.degree W i)) * ∏ i ∈ D, r.b i := by
  classical
  induction J using Finset.induction_on generalizing W L D l with
  | empty =>
    simpa using hE W L D hd hf (fun i hi hil => hc i hi hil (by simp)) l B he
  | @insert i J hi ih =>
    obtain ⟨hiL, hJL⟩ := Finset.disjoint_insert_left.mp hl
    obtain ⟨hiD, hJD⟩ := Finset.disjoint_insert_left.mp hj
    let W' := W.filter fun u => i ∉ r.near u
    have hw : W' ⊆ W := Finset.filter_subset _ _
    have hf' : r.Fresh W' (insert i D) := by
      intro u hu
      obtain ⟨hu, hne⟩ := Finset.mem_filter.mp hu
      exact Finset.disjoint_insert_right.mpr ⟨hne, hf u hu⟩
    have hc₁ : ∀ j ∈ r.gates, j ∉ insert i L → j ∉ J → r.degree W j ≤ q := by
      intro j h₁ h₂ h₃
      simp only [Finset.mem_insert, not_or] at h₂
      exact hc j h₁ h₂.2 (by simp [h₂.1, h₃])
    have hc₂ : ∀ j ∈ r.gates, j ∉ L → j ∉ J → r.degree W' j ≤ q := by
      intro j h₁ h₂ h₃
      by_cases hji : j = i
      · subst j
        have hx : ¬0 < r.degree W' i := by
          rw [r.degree_pos]
          exact fun ⟨u, hu, hu'⟩ => (Finset.mem_filter.mp hu).2 hu'
        omega
      exact (r.degree_mono hw _).trans (hc j h₁ h₂ (by simp [hji, h₃]))
    have h₁ := ih W (insert i L) D l (Finset.disjoint_insert_left.mpr ⟨hiD, hd⟩)
      hf he (Finset.disjoint_insert_right.mpr ⟨hi, hJL⟩) hJD hc₁
    have h₂ := ih W' L (insert i D) (l - r.degree W i)
      (Finset.disjoint_insert_right.mpr ⟨hiL, hd⟩) hf' (r.event_remove he i) hJL
      (Finset.disjoint_insert_right.mpr ⟨hi, hJD⟩) hc₂
    rw [Finset.prod_insert hiD] at h₂
    let a := ∑ j ∈ J, r.b j * exp (s * r.degree W j)
    have hsum : (∑ j ∈ J, r.b j * exp (s * r.degree W' j)) ≤ a := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
          (r.degree_mono hw _)) hs)) (r.nonneg j)
    have hb := r.nonneg i
    have hp := Finset.prod_nonneg (s := D) fun j _ => r.nonneg j
    refine (r.split B L D i hd hiL hiD).trans ((add_le_add h₁ (h₂.trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add_right hsum _))
      (mul_nonneg hb hp)))).trans ?_)
    rw [Finset.sum_insert hi]
    change exp (s * (h-l) + a) * _ + exp (s * (h-(l-r.degree W i)) + a) * _ ≤
      exp (s * (h-l) + (r.b i * exp (s * r.degree W i) + a)) * _
    rw [show s * (h-(l-r.degree W i)) + a = s * (h-l) + a + s * r.degree W i by ring,
        show s * (h-l) + (r.b i * exp (s * r.degree W i) + a) =
          s * (h-l) + a + r.b i * exp (s * r.degree W i) by ring,
        Real.exp_add (s * (h-l) + a) (s * r.degree W i),
        Real.exp_add (s * (h-l) + a) (r.b i * _)]
    apply le_trans (b := exp (s * (h-l) + a) *
      (r.b i * exp (s * r.degree W i) + 1) * ∏ j ∈ D, r.b j)
    · exact le_of_eq (by ring)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le) hp

end RecordBound
end Gacs.Hybrid

namespace Gacs.Hybrid.RecordBound

variable {U Ω : Type*} (r : RecordBound U Ω)

/-- Unexpanded operations with more than `q` incidences in the region still at issue. -/
def bin (W : Finset U) (L : Finset ℕ) (q : ℕ) : Finset ℕ :=
  r.gates.filter fun i => i ∉ L ∧ q < r.degree W i

/-- To bound the cost of the next expansion, charge every term to *all* the
incidences it still has in the region. This saves a divisor of at least `q+1`. -/
theorem bin_cost (W : Finset U) (L : Finset ℕ) {q Q : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ∀ i ∈ r.gates, i ∉ L → r.degree W i ≤ Q) :
    (∑ i ∈ r.bin W L q, r.b i * exp (s * r.degree W i)) ≤
      (∑ i ∈ r.bin W L q, (r.degree W i : ℝ) * r.b i) * exp (s * Q) / (q+1) := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h, hl, hd⟩ := Finset.mem_filter.mp hi
  have hq : (q : ℝ)+1 ≤ r.degree W i := by exact_mod_cast hd
  have hb := r.nonneg i
  rw [mul_comm _ ((q : ℝ)+1), ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hq hb)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc i h hl)) hs))
    (exp_pos _).le (by positivity)

/-- The covering number and the total weighted incidence cost at one resolution.
Only operations still active at this step are charged. -/
structure Scale (F : Set (Finset U)) (q Q : ℕ) (s loss : ℝ) where
  regions : Finset (Finset U)
  cover : ∀ T ∈ F, ∃ V ∈ regions, T ⊆ V
  price : ℝ
  incident : ∀ V ∈ regions, ∀ W ⊆ V, ∀ L : Finset ℕ,
    (∀ i ∈ r.gates, i ∉ L → r.degree W i ≤ Q) →
    (∑ i ∈ r.bin W L q, (r.degree W i : ℝ) * r.b i) ≤ price
  budget : (regions.card : ℝ) * exp (price * exp (s * Q) / (q+1)) ≤ exp (s * loss)

/-- Pass to a coarser resolution. The previous bound is used on the unremoved
tests, independently of which gates were expanded in earlier steps. -/
theorem coarsen {F : Set (Finset U)} {q Q : ℕ} {s h loss : ℝ}
    (hE : r.Envelope F q s h) (hs : 0 ≤ s)
    (d : r.Scale F q Q s loss) : r.Envelope F Q s (h+loss) := by
  classical
  intro W L D hld hf hc l B he
  let A := fun V : Finset U => W ∩ V
  let f := fun V => {a : Ω | ∃ T ∈ F,
      l ≤ (((A V).filter fun u => u ∈ T ∧ u ∈ r.fails a).card : ℝ)}
  have cover : ∀ a ∈ B, ∃ V ∈ d.regions, a ∈ f V := by
    intro a ha
    obtain ⟨T, ht, hb⟩ := he a ha
    obtain ⟨V, hv, htv⟩ := d.cover T ht
    refine ⟨V, hv, T, ht, hb.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
    intro u hu
    obtain ⟨hw, hut, he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hw, htv hut⟩, hut, he⟩
  let p := d.price * exp (s * Q) / (q+1)
  have hn := Finset.prod_nonneg (s := D) fun i _ => r.nonneg i
  have hb (V) (hv : V ∈ d.regions) :
      r.amp (f V) L D ≤ exp (s*(h-l)+p) * ∏ i ∈ D, r.b i := by
    have ha : A V ⊆ W := Finset.inter_subset_left
    have hf' : r.Fresh (A V) D := fun u hu => hf u (ha hu)
    have ht : ∀ i ∈ r.gates, i ∉ L → r.degree (A V) i ≤ Q :=
      fun i hi hi' => (r.degree_mono ha _).trans (hc i hi hi')
    let J := r.bin (A V) L q
    have hl : Disjoint J L := Finset.disjoint_left.mpr fun _ hi =>
      (Finset.mem_filter.mp hi).2.1
    have hd : Disjoint J D := by
      refine Finset.disjoint_left.mpr fun i hi => ?_
      obtain ⟨u, hu, hui⟩ := r.degree_pos.mp
        ((Nat.zero_le q).trans_lt (Finset.mem_filter.mp hi).2.2)
      exact Finset.disjoint_left.mp (hf' u hu) hui
    have hh : ∀ i ∈ r.gates, i ∉ L → i ∉ J → r.degree (A V) i ≤ q := by
      intro i hi hi' hj
      exact le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨hi, hi', h⟩)
    have hx := r.expand hE hs J (A V) L D l (f V) hld hf' (fun _ ha => ha) hl hd hh
    have he' := d.incident V hv (A V) Finset.inter_subset_right L ht
    have hv' := (r.bin_cost (A V) L (q := q) hs ht).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he' (exp_pos _).le)
        (by positivity))
    exact hx.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (add_le_add_right hv' _)) hn)
  refine ((r.union B L D d.regions f cover).trans (Finset.sum_le_sum hb)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add,
    show s*(h+loss-l) = s*loss + s*(h-l) by ring, Real.exp_add]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d.budget
    (exp_pos (s*(h-l))).le) hn
  unfold p
  exact le_trans (le_of_eq (by ring)) ht

/-- Resolution recursion, with a decreasing exponential weight and an allowance
that accumulates additively across the scales. -/
theorem multiscale {F : Set (Finset U)} (q : ℕ → ℕ) (s loss : ℕ → ℝ)
    (hq : q 0 = 0) (hs : ∀ j, 0 ≤ s j) (hdec : ∀ j, s (j+1) ≤ s j)
    (d : ∀ j, r.Scale F (q j) (q (j+1)) (s (j+1)) (loss j)) (j : ℕ) :
    r.Envelope F (q j) (s j) (∑ t ∈ Finset.range j, loss t) := by
  induction j with
  | zero =>
    rw [hq, Finset.range_zero, Finset.sum_empty]
    exact r.envelope_zero _ (hs 0)
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact r.coarsen (r.weaken ih (hs _) (hdec _)) (hs _) (d j)

/-- At the last scale the only remaining charge is for operations above the cap.
A single telescoping sum suffices for these. -/
theorem tail {F : Set (Finset U)} {q : ℕ} {s h : ℝ} (hE : r.Envelope F q s h)
    (W : Finset U) {l : ℝ} {B : Set Ω} (he : r.Event F W l B) :
    r.amp B ∅ ∅ ≤ exp (s * (h-l)) + ∑ i ∈ r.bin W ∅ q, r.b i := by
  classical
  suffices hb : ∀ J : Finset ℕ, ∀ L : Finset ℕ, r.bin W ∅ q ⊆ L ∪ J →
      r.amp B L ∅ ≤ exp (s * (h-l)) + ∑ i ∈ J, r.b i by
    exact hb _ ∅ Finset.subset_union_right
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro L hl
    have h' : ∀ i ∈ r.gates, i ∉ L → r.degree W i ≤ q := by
      intro i hi h
      by_contra! hgt
      have ht := hl (Finset.mem_filter.mpr ⟨hi, by simp, hgt⟩)
      exact h (by simpa using ht)
    simpa using hE W L ∅ (by simp) (by simp [Fresh]) h' l B he
  | @insert i J hi ih =>
    intro L hl
    have hj : r.bin W ∅ q ⊆ insert i L ∪ J := by
      intro a ha
      have := hl ha
      simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    rw [Finset.sum_insert hi, add_comm (r.b i), ← add_assoc]
    by_cases h : i ∈ L
    · rw [Finset.insert_eq_of_mem h] at hj
      exact le_add_of_le_of_nonneg (ih L hj) (r.nonneg i)
    · refine (r.split B L ∅ i (by simp) h (by simp)).trans (add_le_add (ih _ hj) ?_)
      simpa using r.norm B L {i} (by simp [h])

end Gacs.Hybrid.RecordBound
