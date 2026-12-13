import Gacs.Wiring

/-!
# The product bound for a coherent circuit

A local condition on the sizes of changes to the gates implies the classical
product bound on a common history law. This applies to any rule on a countable
lattice and to finite computations inside that lattice. No distribution on
fault locations or independence of successive gates is required.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace Gacs.Hybrid

variable {X S Ω : Type*} {F : ℕ → Step X S} [Fintype Ω] [DecidableEq Ω]

/-- A normalized dilated circuit implementing a wiring diagram. There is no constraint on
the action of a perturbed gate within its support beyond the norm bounds in `c` and
isolation of completed records. The initial vector may contain an arbitrary environment. -/
structure Experiment (w : Wiring X S Ω F) (ξ : X → S) where
  c : Circuit (Ket Ω)
  v : Ket Ω
  initial : ‖v‖₊ = 1
  normalized : ‖c.run ∅ ∅ v w.n‖₊ = 1
  starts : ∀ a, v a ≠ 0 → w.Starts ξ a
  support : ∀ i < w.n, ∀ a b, Entry (c.actual i) a b → w.Legal i a b False
  reference : ∀ i < w.n, ∀ a b, Entry (c.ideal i) a b → w.Legal i a b True

namespace Experiment

variable {w : Wiring X S Ω F} {ξ : X → S} (e : Experiment w ξ)

/-- The complete output vector, including every stored record. -/
def output : Ket Ω := e.c.run ∅ ∅ e.v w.n

/-- If all gates near this update have reference entries, then the recorded values
on this path satisfy the prescribed local rule. -/
theorem supported_correct (p : ℕ × X) (a : ℕ → Ω) (ha : e.v (a 0) ≠ 0)
    (hp : ∀ i < w.n, Entry (e.c.actual i) (a i) (a (i+1)) ∨
      Entry (e.c.ideal i) (a i) (a (i+1)))
    (hg : ∀ i ∈ w.relevant p, Entry (e.c.ideal i) (a i) (a (i+1))) :
    p ∉ violSetT F (w.history ξ (a w.n)) := by
  rcases p with ⟨t,x⟩
  refine w.correct (e.starts _ ha) ?_
  intro i hi
  by_cases h : i ∈ w.relevant (t,x)
  · rw [eq_true h]
    exact e.reference i hi _ _ (hg i h)
  · rw [eq_false h]
    rcases hp i hi with he | he
    · exact e.support i hi _ _ he
    · have h' := e.reference i hi _ _ he
      exact ⟨fun t x ht _ => h'.hold t x ht (Or.inl trivial),
        fun t x h ht hi _ => h'.store t x h ht hi (Or.inl trivial),
        fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim, h'.sealed⟩

variable [MeasurableSpace S]

/-- All violation tests and actual readouts are functions of the same final outcome. -/
def law : Measure (History X S) := born (w.history ξ) e.output

variable [Countable X] [MeasurableSingletonClass S]

instance probability : IsProbabilityMeasure e.law :=
  born_isProbability (w.history ξ) e.normalized

theorem start : ∀ᵐ η ∂e.law, η 0 = ξ := by
  classical
  rw [ae_iff, law, born_apply]
  have h : select (w.history ξ ⁻¹' {η | ¬η 0 = ξ}) e.output = 0 := by
    ext a
    simp [select_apply]
  rw [h]
  simp

/-- The distribution of any collection of output tests can be read from the final vector. -/
theorem readout (B : Set (History X S)) :
    e.law B = (‖select (w.history ξ ⁻¹' B) e.output‖₊ ^ 2 : ℝ≥0) :=
  born_apply _ _ _

/-- A joint bound with weights chosen separately for each tested update. -/
theorem weighted (H : Finset (ℕ × X)) (z : ℕ × X → ℝ≥0)
    (hz : ∀ u ∈ H, 1 ≤ z u)
    (had : ∀ u ∈ H, (∑ i ∈ w.relevant u, e.c.cost i *
      ∏ p ∈ H with i ∈ w.relevant p, z p) ≤ 1) :
    e.law {η | ∀ p ∈ H, p ∈ violSetT F η} ≤ ↑((∏ u ∈ H, z u)⁻¹ ^ 2) := by
  rw [e.readout, ENNReal.coe_le_coe]
  apply e.c.born_weighted w.n e.v e.initial.le _ H w.relevant z hz
    (fun u _ => w.relevant_lt u) had
  intro p h a ha hp hg hB
  exact e.supported_correct p a ha hp hg (hB p h)

/-- A weight depending only on the number of tests that a given gate can affect. -/
def Budget (z : ℝ≥0) : Prop :=
  ∀ H : Finset (ℕ × X), ∀ u ∈ H, (∑ i ∈ w.relevant u, e.c.cost i *
    z ^ (H.filter fun p => i ∈ w.relevant p).card) ≤ 1

/-- The classical product bound, with the Born square of the reciprocal amplitude weight. -/
theorem productBounded {z : ℝ≥0} (hz : 1 ≤ z) (h : e.Budget z) :
    ProductBounded F (((z⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 2) e.law := by
  intro H
  have ha := e.weighted H (fun _ => z) (fun _ _ => hz) (by
    simpa using h H)
  rw [Finset.prod_const, ← inv_pow, pow_right_comm, ENNReal.coe_pow,
    ENNReal.coe_pow] at ha
  exact ha

end Experiment
end Gacs.Hybrid
