module

public import Mbl.Nonresonance.PairAction
public import Mbl.LateTime.Resonance

/-!
# Relative phases and nonzero gaps

An integer relation on the levels may be forced by the sector traces.
It cannot survive after centering its coefficients within each sector.
For two-term sums the only possible remainder, apart from sectors of
size two, uses singleton sectors. This yields the input for the
time-averaged commutator.
-/

@[expose] public section
noncomputable section

namespace Mbl.Nonresonance

open Finset

variable {ι κ : Type*} {G : Type*} [Group G] [MulAction G ι]

/-- Integer relations can only use whole-sector traces. -/
def TraceRelations [Fintype ι] (s : ι → κ) (E : ι → ℝ) : Prop :=
  ∀ c : ι → ℤ, (∑ i, (c i : ℝ) * E i) = 0 → ∀ i j, s i = s j → c i = c j

/-- A sector containing only its chosen level. -/
def Alone (s : ι → κ) (i : ι) : Prop := ∀ j, s i = s j → i = j

/-- Every nonsingleton sector has at least three levels, and at most
two levels belong to singleton sectors. -/
structure SectorSizes (s : ι → κ) : Prop where
  third : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j
  endpoints : ∀ i j k, Alone s i → Alone s j → Alone s k → i = j ∨ i = k ∨ j = k

variable [Fintype ι] {s : ι → κ} {E : ι → ℝ}

theorem Flexible.traceRelations [Fintype G] (h : Flexible G s) (hs : SimpleWithin s E)
    (hcont : ∀ c : ι → ℤ, (∑ i, (c i : ℝ) * E i) = 0 →
      ∀ g : G, (∑ i, (c i : ℝ) * E (g • i)) = 0) : TraceRelations s E := by
  intro c hc i j hij
  exact_mod_cast h.constant hs (c := fun i => (c i : ℝ)) (hcont c hc) i j hij

theorem TraceRelations.relative [DecidableEq κ] (h : TraceRelations s E)
    (c : ι → ℤ) (hs : ∀ k : κ, ∑ i ∈ univ.filter (fun i => s i = k), c i = 0)
    (he : (∑ i, (c i : ℝ) * E i) = 0) : c = 0 := by
  funext i
  let F := univ.filter (fun j => s j = s i)
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨i, by simp [F]⟩
  have hsum : (F.card : ℤ) * c i = 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_congr rfl fun j hj => h c he i j (mem_filter.mp hj).2.symm).trans (hs _)
  exact (mul_eq_zero.mp hsum).resolve_left (by omega)

omit [Fintype ι] in
theorem alone_of_two (h : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    (i j : ι)
    (hp : ∀ x, s i = s x → x = i ∨ x = j) : Alone s i := by
  intro x hx
  rcases hp x hx with rfl | rfl
  · rfl
  by_contra hne
  obtain ⟨y, hy, hyi, hyj⟩ := h i x hx hne
  exact hyj ((hp y hy).resolve_left hyi)

private theorem alone_of_unmatched (h : TraceRelations s E) (hz : SectorSizes s)
    (i j k l : ι) (he : E i + E k = E j + E l) (hij : i ≠ j) (hil : i ≠ l) :
    Alone s i := by
  classical
  let c := fun x : ι => (if x = i then (1 : ℤ) else 0) + (if x = k then 1 else 0)
    - (if x = j then 1 else 0) - (if x = l then 1 else 0)
  have hrel : ∑ x, (c x : ℝ) * E x = 0 := by
    simp [c, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul]
    linarith
  refine alone_of_two hz.third i k ?_
  intro x hx
  by_contra! hn
  have hh := h c hrel i x hx
  simp only [c, ite_eq_right hij, ite_eq_right hil, ite_eq_right hn.1, ite_eq_right hn.2] at hh
  split_ifs at hh <;> omega

/-- Distinct energy levels and the sector-trace restriction imply the
pair-sum condition used for the time averages. -/
theorem TraceRelations.nonresonant (h : TraceRelations s E) (hz : SectorSizes s)
    (hi : Function.Injective E) : Mbl.LateTime.Nonresonant E := by
  intro i j k l he
  by_cases hij : i = j
  · subst j
    exact Or.inl ⟨rfl, hi (add_left_cancel he)⟩
  by_cases hil : i = l
  · subst l
    rw [add_comm (E j)] at he
    exact Or.inr ⟨rfl, hi (add_left_cancel he)⟩
  have hkj : k ≠ j := by
    intro e
    subst j
    exact hil (hi (by linarith))
  have hkl : k ≠ l := by
    intro e
    subst l
    exact hij (hi (add_right_cancel he))
  have ai := alone_of_unmatched h hz i j k l he hij hil
  have aj := alone_of_unmatched h hz j i l k he.symm (Ne.symm hij) (Ne.symm hkj)
  have ak := alone_of_unmatched h hz k j i l (by rw [add_comm (E k), he]) hkj hkl
  have al := alone_of_unmatched h hz l i j k (by rw [add_comm (E l), he]) (Ne.symm hil) (Ne.symm hkl)
  have hik := ((hz.endpoints i j k ai aj ak).resolve_left hij).resolve_right (Ne.symm hkj)
  have hjl := ((hz.endpoints i j l ai aj al).resolve_left hij).resolve_left hil
  subst k l
  exact (hij (hi (by linarith))).elim

end Mbl.Nonresonance
