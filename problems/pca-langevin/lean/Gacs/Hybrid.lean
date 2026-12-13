import Gacs.CA

/-!
# A bound for simultaneous failures in a perturbed linear evolution

Suppose that making a particular set of operations ideal rules out a failure,
even if operations elsewhere are arbitrary differences of maps. For a collection
of failures, expand the evolution at just the operations associated with one
failure, stopping at the first difference. This pays for every failure that
could involve that operation. The bound is local, permits different weights for
different failures, and applies to amplitudes before taking the Born square.
-/

open scoped NNReal

namespace Gacs.Hybrid

variable {I U : Type*} [DecidableEq I]

/-- A term in an expansion has ideal operations at `A` and differences at `D`.
`M` bounds its size before any differences. We only use disjoint `A` and `D`. -/
structure Expansion (I : Type*) [DecidableEq I] where
  amp : Finset I → Finset I → ℝ≥0
  cost : I → ℝ≥0
  M : ℝ≥0
  bound : ∀ A D, Disjoint A D → amp A D ≤ M * ∏ i ∈ D, cost i
  split : ∀ A D i, Disjoint A D → i ∉ A → i ∉ D →
    amp A D ≤ amp (insert i A) D + amp A (insert i D)

namespace Expansion

variable (e : Expansion I)

/-- Telescoping over one set of operations. Only one difference is charged in each term.
The order used to expand need not coincide with the time order of the circuit. -/
theorem peel (C : Finset I) (K : ℝ≥0) (f : I → ℝ≥0) (A D : Finset I)
    (hAD : Disjoint A D) (hCD : Disjoint C D)
    (hzero : ∀ B, Disjoint B D → C ⊆ B → e.amp B D = 0)
    (hcost : ∀ B i, Disjoint B D → i ∈ C → i ∉ B → e.amp B (insert i D) * K ≤ f i) :
    e.amp A D * K ≤ ∑ i ∈ C, f i := by
  classical
  suffices h : ∀ s : Finset I, s ⊆ C → ∀ B : Finset I, Disjoint B D →
      C ⊆ B ∪ s → e.amp B D * K ≤ ∑ i ∈ s, f i from
    h C (by rfl) A hAD Finset.subset_union_right
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ B hB h
    rw [hzero B hB (by simpa using h), zero_mul]
    exact zero_le
  | @insert i s hi ih =>
    intro hs B hB h
    have hiC := hs (Finset.mem_insert_self i s)
    have hiD := Finset.disjoint_left.mp hCD hiC
    have hs' : s ⊆ C := fun j hj => hs (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, add_comm]
    by_cases hiB : i ∈ B
    · apply le_add_right (ih hs' B hB ?_)
      intro j hj
      have := h hj
      simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
      rcases this with h' | rfl | h'
      · exact Or.inl h'
      · exact Or.inl hiB
      · exact Or.inr h'
    · have hb := mul_le_mul_left (e.split B D i hB hiB hiD) K
      rw [add_mul] at hb
      refine hb.trans (add_le_add (ih hs' (insert i B) (by simp [hB, hiD]) ?_)
        (hcost B i hB hiC hiB))
      intro j hj
      have := h hj
      simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto

/-- `C u` is the set of operations incident to a test `u`. A weight `z u ≥ 1` is
admissible if the sum at each test, with each operation weighted by the product
of all incident test weights, is at most one. -/
def Admissible (H : Finset U) (C : U → Finset I) (z : U → ℝ≥0) : Prop :=
  ∀ u ∈ H, (∑ i ∈ C u, e.cost i * ∏ v ∈ H with i ∈ C v, z v) ≤ 1

/-- A local certificate for an upper bound on the amplitude of the event that all tests
in `H` fail. The bound involves no factor exponential in the total number of operations. -/
theorem weighted (H : Finset U) (C : U → Finset I) (z : U → ℝ≥0)
    (hz : ∀ u ∈ H, 1 ≤ z u)
    (had : e.Admissible H C z)
    (hzero : ∀ u ∈ H, ∀ A D, Disjoint A D → C u ⊆ A → e.amp A D = 0) :
    e.amp ∅ ∅ * (∏ u ∈ H, z u) ≤ e.M := by
  classical
  suffices h : ∀ R : Finset U, R ⊆ H → ∀ D : Finset I, (∀ u ∈ R, Disjoint (C u) D) →
      ∀ A : Finset I, Disjoint A D →
      e.amp A D * (∏ v ∈ R, z v) ≤ e.M * ∏ i ∈ D, e.cost i by
    simpa using h H (by rfl) ∅ (by simp) ∅ (by simp)
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hR D hD A hA
    rcases R.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simpa using e.bound A D hA
    let K := ∏ v ∈ R, z v
    let L := e.M * ∏ i ∈ D, e.cost i
    let f := fun i => L * (e.cost i * ∏ v ∈ H with i ∈ C v, z v)
    have hstep (B : Finset I) (i : I) (hB : Disjoint B D) (hi : i ∈ C u) (hiB : i ∉ B) :
        e.amp B (insert i D) * K ≤ f i := by
      let R' := R.filter fun v => i ∉ C v
      have hr : R' ⊂ R := ⟨Finset.filter_subset _ _, fun h => (Finset.mem_filter.mp (h hu)).2 hi⟩
      have hiD := Finset.disjoint_left.mp (hD u hu) hi
      have h' : ∀ v ∈ R', Disjoint (C v) (insert i D) := by
        intro v hv
        obtain ⟨hvr, hvi⟩ := Finset.mem_filter.mp hv
        exact Finset.disjoint_insert_right.mpr ⟨hvi, hD v hvr⟩
      have hb := ih R' hr (hr.1.trans hR) (insert i D) h' B
        (Finset.disjoint_insert_right.mpr ⟨hiB, hB⟩)
      rw [Finset.prod_insert hiD, ← mul_assoc, mul_right_comm] at hb
      have hf : (∏ v ∈ R with i ∈ C v, z v) ≤ ∏ v ∈ H with i ∈ C v, z v := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · exact fun v hv => Finset.mem_filter.mpr
            ⟨hR (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
        · exact fun v hv _ => hz v (Finset.mem_filter.mp hv).1
      have hK : K = (∏ v ∈ R', z v) * (∏ v ∈ R with i ∈ C v, z v) := by
        rw [mul_comm]
        exact (Finset.prod_filter_mul_prod_filter_not R (fun v => i ∈ C v) z).symm
      rw [hK, ← mul_assoc]
      exact (mul_le_mul' hb hf).trans_eq (mul_assoc L _ _)
    refine (e.peel (C u) K f A D hA (hD u hu)
      (fun B h h' => hzero u (hR hu) B D h h') hstep).trans ?_
    unfold f
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right' (had u (hR hu))

end Expansion
end Gacs.Hybrid

namespace Gacs.Hybrid

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The full and reference maps can be contractions. Linearity over the scalars is
unnecessary. In a dilated circuit, fresh ancillas may be initialized by projecting
onto their prescribed input subspace. -/
structure Circuit (E : Type*) [SeminormedAddCommGroup E] where
  actual : ℕ → E →+ E
  ideal : ℕ → E →+ E
  cost : ℕ → ℝ≥0
  actual_le : ∀ i x, ‖actual i x‖₊ ≤ ‖x‖₊
  ideal_le : ∀ i x, ‖ideal i x‖₊ ≤ ‖x‖₊
  diff_le : ∀ i x, ‖actual i x - ideal i x‖₊ ≤ ‖x‖₊ * cost i

namespace Circuit

variable (c : Circuit E)

/-- Specialize selected operations to references and others to differences. -/
def gate (A D : Finset ℕ) (i : ℕ) : E →+ E :=
  if i ∈ D then c.actual i - c.ideal i
  else if i ∈ A then c.ideal i else c.actual i

def run (A D : Finset ℕ) (v : E) : ℕ → E
  | 0 => v
  | j+1 => c.gate A D j (run A D v j)

theorem run_bound (A D : Finset ℕ) (v : E) (n : ℕ) :
    ‖c.run A D v n‖₊ ≤ ‖v‖₊ * ∏ i ∈ D, if i < n then c.cost i else 1 := by
  suffices h : ‖c.run A D v n‖₊ ≤ ‖v‖₊ * ∏ i ∈ Finset.range n,
      if i ∈ D then c.cost i else 1 by
    rw [Finset.prod_ite_mem, Finset.inter_comm] at h
    simp only [← Finset.mem_range (n := n), Finset.prod_ite_mem]
    exact h
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run, Finset.prod_range_succ, ← mul_assoc]
    by_cases hn : n ∈ D
    · simp only [gate, hn, ite_true, AddMonoidHom.sub_apply]
      exact (c.diff_le n _).trans (mul_le_mul_left ih _)
    · simp only [gate, hn, ite_false, mul_one]
      split
      · exact (c.ideal_le n _).trans ih
      · exact (c.actual_le n _).trans ih

/-- An operation outside the prefix does not affect it. -/
theorem run_before (A D : Finset ℕ) (v : E) {i n : ℕ} (hn : n ≤ i) :
    c.run (insert i A) D v n = c.run A D v n ∧
    c.run A (insert i D) v n = c.run A D v n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := ih (by omega)
    have hni : n ≠ i := by omega
    simp only [run, h.1, h.2, gate, Finset.mem_insert, hni, false_or, and_self]

theorem run_split (A D : Finset ℕ) (v : E) {i n : ℕ} (hi : i < n)
    (ha : i ∉ A) (hd : i ∉ D) :
    c.run A D v n = c.run (insert i A) D v n + c.run A (insert i D) v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [run, run, run]
    by_cases hn : n = i
    · subst n
      obtain ⟨h, k⟩ := c.run_before A D v (le_refl i)
      rw [h, k]
      simp [gate, ha, hd]
    · rw [ih (by omega)]
      simp only [map_add, gate, Finset.mem_insert, hn, false_or]

/-- The norm of a selected output of a perturbed circuit obeys the telescoping rules.
Operations beyond the horizon are assigned unit cost so they have no effect. -/
def expansion (n : ℕ) (v : E) (P : E →+ E) (hp : ∀ x, ‖P x‖₊ ≤ ‖x‖₊) : Expansion ℕ where
  amp A D := ‖P (c.run A D v n)‖₊
  cost i := if i < n then c.cost i else 1
  M := ‖v‖₊
  bound A D _ := (hp _).trans (c.run_bound A D v n)
  split A D i _ ha hd := by
    by_cases hi : i < n
    · rw [c.run_split A D v hi ha hd, map_add]
      exact nnNorm_add_le _ _
    · rw [(c.run_before A D v (le_of_not_gt hi)).1]
      exact le_add_right (le_refl _)

variable {U : Type*}

/-- Weighted amplitude bound for any output projection killed by making all gates of
a single specified test ideal. Tests may share gates. -/
theorem amplitude (n : ℕ) (v : E) (P : E →+ E) (hp : ∀ x, ‖P x‖₊ ≤ ‖x‖₊)
    (H : Finset U) (C : U → Finset ℕ) (z : U → ℝ≥0)
    (hz : ∀ u ∈ H, 1 ≤ z u) (hc : ∀ u ∈ H, ∀ i ∈ C u, i < n)
    (had : ∀ u ∈ H, (∑ i ∈ C u, c.cost i * ∏ w ∈ H with i ∈ C w, z w) ≤ 1)
    (hzero : ∀ u ∈ H, ∀ A D, Disjoint A D → C u ⊆ A → P (c.run A D v n) = 0) :
    ‖P (c.run ∅ ∅ v n)‖₊ * (∏ u ∈ H, z u) ≤ ‖v‖₊ := by
  refine (c.expansion n v P hp).weighted H C z hz ?_ ?_
  · intro u hu
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (had u hu)
    simp [expansion, hc u hu i hi]
  · intro u hu A D h h'
    simp [expansion, hzero u hu A D h h']

end Circuit
end Gacs.Hybrid
