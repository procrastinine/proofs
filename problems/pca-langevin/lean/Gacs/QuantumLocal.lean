import Gacs.Quantum

/-!
# A circuit threshold independent of the volume and depth

An operation touching `k` sites can affect at most `(D'+1) k` tests, where
`D'` bounds the number of readers of a symbol. Each test concerns at most
`D+1` site-stage pairs, where `D` bounds the number of arguments of the rule.
The distribution of gate costs within and between stages may be arbitrary.
-/

open scoped NNReal ENNReal

noncomputable section

namespace Gacs.Hybrid

variable {X S Ω : Type*} {F : ℕ → Step X S} (w : Wiring X S Ω F)

namespace Wiring

theorem same_stage {t r i : ℕ} (h : w.InStage t i) (g : w.InStage r i) : t = r := by
  rcases lt_trichotomy t r with e | e | e
  · exact False.elim ((h.2.trans_le (w.ordered e)).not_ge g.1)
  · exact e
  · exact False.elim ((g.2.trans_le (w.ordered e)).not_ge h.1)

/-- Operations touching one site during one stage. -/
def atSite (t : ℕ) (x : X) : Finset ℕ := by
  classical
  exact (Finset.range w.n).filter fun i => w.InStage t i ∧ w.touch i x

theorem degree (H : Finset (ℕ × X)) (i : ℕ) {D' : ℕ}
    (out : ∀ t y, ∃ s : Finset X, s.card ≤ D' ∧
      ∀ x, y ∈ w.inputs t x → x ∈ s)
    (s : Finset X) (hs : ∀ y, w.touch i y → y ∈ s) :
    (H.filter fun p => i ∈ w.relevant p).card ≤ s.card * (D'+1) := by
  classical
  by_cases h : ∃ t, w.InStage t i
  case neg =>
    have he : (H.filter fun p => i ∈ w.relevant p) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      rintro ⟨t,x⟩ hp
      rcases (w.mem_relevant.mp (Finset.mem_filter.mp hp).2).2 with ⟨ha,_⟩ | ⟨ha,_⟩
      · exact h ⟨_, ha⟩
      · exact h ⟨_, ha⟩
    simp [he]
  obtain ⟨t, ht⟩ := h
  choose readers hsize hread using out t
  let U := fun y => insert (t-1, y) ((readers y).image fun x => (t, x))
  refine (Finset.card_le_card ?_).trans (Finset.card_biUnion_le_card_mul s U (D'+1) ?_)
  · rintro ⟨r,x⟩ h
    rcases (w.mem_relevant.mp (Finset.mem_filter.mp h).2).2 with ⟨hr,y,hy,hiy⟩ | ⟨hr,hix⟩
    · obtain rfl := w.same_stage ht hr
      exact Finset.mem_biUnion.mpr ⟨y, hs y hiy, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨x, hread y x hy, rfl⟩)⟩
    · obtain rfl := w.same_stage ht hr
      exact Finset.mem_biUnion.mpr ⟨x, hs x hix, Finset.mem_insert_self ..⟩
  · intro y _
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (hsize y)) 1)

/-- Nonnegative costs may be charged separately to each of the sites of the test. -/
theorem charge (a : ℕ → ℝ≥0) (t : ℕ) (x : X) :
    ∑ i ∈ w.relevant (t,x), a i ≤
      (∑ y ∈ w.inputs t x, ∑ i ∈ w.atSite t y, a i) +
        ∑ i ∈ w.atSite (t+1) x, a i := by
  classical
  let B := fun y i => if i ∈ w.atSite t y then a i else 0
  let C := fun i => if i ∈ w.atSite (t+1) x then a i else 0
  have hb (y) : ∑ i ∈ w.atSite t y, a i = ∑ i ∈ Finset.range w.n, B y i := by
    unfold B atSite
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  have hc : ∑ i ∈ w.atSite (t+1) x, a i = ∑ i ∈ Finset.range w.n, C i := by
    unfold C atSite
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  simp_rw [hb, hc]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine le_trans (b := ∑ i ∈ w.relevant (t,x), ((∑ y ∈ w.inputs t x, B y i) + C i))
    (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset
      (fun i hi => Finset.mem_range.mpr (w.relevant_lt _ _ hi)))
  intro i hi
  have hin := w.relevant_lt _ _ hi
  rcases (w.mem_relevant.mp hi).2 with ⟨hr,y,hy,ht⟩ | ⟨hr,ht⟩
  · apply le_add_right
    have h' : a i = B y i := by simp [B, atSite, hin, hr, ht]
    rw [h']
    exact Finset.single_le_sum (f := fun y => B y i) (fun _ _ => zero_le) hy
  · exact le_add_left (by simp [C, atSite, hin, hr, ht])

end Wiring

namespace Experiment

variable {w} [Fintype Ω] [DecidableEq Ω] {ξ : X → S} (e : Experiment w ξ)

/-- The local strength condition, expressed without any reference to test sets. -/
theorem local_budget {z J : ℝ≥0} (hz : 1 ≤ z) {D D' : ℕ}
    (hin : ∀ t x, (w.inputs t x).card ≤ D)
    (hout : ∀ t y, ∃ s : Finset X, s.card ≤ D' ∧ ∀ x, y ∈ w.inputs t x → x ∈ s)
    (s : ℕ → Finset X) (hs : ∀ i y, w.touch i y → y ∈ s i)
    (hJ : ∀ t x, (∑ i ∈ w.atSite t x, e.c.cost i * z ^ ((s i).card * (D'+1))) ≤ J)
    (h : (D+1 : ℝ≥0) * J ≤ 1) : e.Budget z := by
  intro H u _
  rcases u with ⟨t,x⟩
  let a := fun i => e.c.cost i * z ^ ((s i).card * (D'+1))
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_right
    (pow_le_pow_right' hz (w.degree H i hout (s i) (hs i))) (e.c.cost i)) ?_
  refine (w.charge a t x).trans ?_
  have hb := Finset.sum_le_card_nsmul (w.inputs t x)
    (fun y => ∑ i ∈ w.atSite t y, a i) J (fun y _ => hJ t y)
  rw [nsmul_eq_mul] at hb
  refine (add_le_add hb (hJ (t+1) x)).trans ?_
  rw [add_mul, one_mul] at h
  exact (add_le_add_left (mul_le_mul_left (Nat.cast_le.mpr (hin t x)) J) _).trans h

end Experiment
end Gacs.Hybrid
