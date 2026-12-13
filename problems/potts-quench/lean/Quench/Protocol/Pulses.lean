module

public import Quench.Protocol.Duality

/-!
# Fixed-strength pulses on disjoint intervals

A pulse can be silent, and the shape of a pulse includes arbitrary
choices of its endpoint values. Finitely many rational cuts divide
the circle into cells. Refining the cuts eventually assigns distinct
cells to any fixed set of separated marks.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped Classical

variable {α : Type*} {m n : ℕ}

structure Arcs (m : ℕ) where
  band : Fin m → Set ℝ
  interval : ∀ j, OrdConnected (band j)
  inside : ∀ j, band j ⊆ Ioo 0 1
  margin : ∀ j, ∃ b < (1:ℝ), ∀ x ∈ band j, x ≤ b
  before : ∀ ⦃j k⦄, j < k → ∀ ⦃x y⦄, x ∈ band j → y ∈ band k → x < y

theorem Arcs.unique (A : Arcs m) {j k : Fin m} {x : ℝ}
    (hj : x ∈ A.band j) (hk : x ∈ A.band k) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact (lt_irrefl _ (A.before h hj hk)).elim
  · exact h
  exact (lt_irrefl _ (A.before h hk hj)).elim

def pulses (A : Arcs m) (a : Fin m → α) : Profile α :=
  fun x b => if ∃ j, x ∈ A.band j ∧ a j = b then 1 else 0

theorem pulses_field (A : Arcs m) (a : Fin m → α) : BoundedField (pulses A a) 1 where
  nonneg := zero_le_one
  meas b := by
    apply Measurable.ite _ measurable_const measurable_const
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro j
    rw [ofPred_and]
    exact (A.interval j).measurableSet.inter (MeasurableSet.const _)
  bound x b := by unfold pulses; split <;> simp

def cell (d : Finset ℚ) (x : ℝ) : Finset d :=
  Finset.univ.filter (fun c : d => (c.val : ℝ) < x)

theorem mem_cell {d : Finset ℚ} {x : ℝ} {c : d} :
    c ∈ cell d x ↔ (c.val : ℝ) < x := by simp [cell]

theorem cell_mono (d : Finset ℚ) : Monotone (cell d) := by
  intro x y h c hc
  exact mem_cell.mpr ((mem_cell.mp hc).trans_le h)

theorem cell_interval (d : Finset ℚ) (b : Finset d) :
    OrdConnected {x | cell d x = b} := by
  rw [ordConnected_iff]
  intro x hx y hy _ z hz
  exact le_antisymm ((cell_mono d hz.2).trans_eq hy) ((cell_mono d hz.1).trans' (le_of_eq
    (Eq.symm (show cell d x = b from hx))))

theorem cell_separates {x y : ℝ} (h : x < y) :
    ∀ᶠ d : Finset ℚ in atTop, cell d x ≠ cell d y := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  filter_upwards [eventually_ge_atTop ({q} : Finset ℚ)] with d hd
  let c : d := ⟨q,Finset.singleton_subset_iff.mp hd⟩
  have hc : c ∈ cell d y := mem_cell.mpr hq'
  intro he
  rw [← he] at hc
  exact (lt_asymm hq (mem_cell.mp hc))

theorem Ordered.injective_cell {x : Angles n} (h : Ordered x) :
    ∀ᶠ d : Finset ℚ in atTop, Function.Injective (fun j => cell d (x j)) := by
  suffices ht : ∀ᶠ d : Finset ℚ in atTop, ∀ j k, cell d (x j) = cell d (x k) → j = k from
    ht.mono fun _ h' _ _ => h' _ _
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  rcases lt_trichotomy j k with h'|h'|h'
  · exact (cell_separates (h.1 h')).mono fun _ hn he => (hn he).elim
  · exact .of_forall fun _ _ => h'
  exact (cell_separates (h.1 h')).mono fun _ hn he => (hn he.symm).elim

/-- Choose one cell per arc, then turn off the arcs in the mask. -/
def Arcs.cut (A : Arcs m) {d : Finset ℚ} (r : Fin m → Finset d) (T : Finset (Fin m)) :
    Arcs m where
  band j := {x | x ∈ A.band j ∧ cell d x = r j ∧ j ∉ T}
  interval j := by
    by_cases hj : j ∈ T
    · simp [hj,ordConnected_iff]
    simp only [hj,not_false_eq_true,and_true,ofPred_and]
    exact (A.interval j).inter (cell_interval _ _)
  inside j _ hx := A.inside j hx.1
  margin j := by
    obtain ⟨b,hb,hl⟩ := A.margin j
    exact ⟨b,hb,fun x hx => hl x hx.1⟩
  before _ _ h _ _ hx hy := A.before h hx.1 hy.1

abbrev Choices (m : ℕ) (d : Finset ℚ) := (Fin m → Finset d) × Finset (Fin m)

def sample (A : Arcs m) (a : Fin m → α) (d : Finset ℚ) (b : Choices m d) : Marks α :=
  insertions (pulses (A.cut b.1 b.2) a)

def grid (A : Arcs m) (a : Fin m → α) (d : Finset ℚ) : Marks α :=
  combine (fun b : Choices m d => (-1) ^ b.2.card) (sample A a d)

theorem sample_controlled (A : Arcs m) (a : Fin m → α) (d : Finset ℚ) (b : Choices m d) :
    Controlled (sample A a d b) 1 :=
  (pulses_field _ _).controlled

end Quench.Protocol
end
