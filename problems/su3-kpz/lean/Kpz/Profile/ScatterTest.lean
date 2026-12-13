import Kpz.Profile.ScatterApproximation

/-!
# Linear combinations of plane entries

The supremum and the integrated translation estimate are both stable
under linear combinations with their absolute weights. This allows the
same quantitative comparison for any matrix probe.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]

/-- A bounded observable of a list, with a common integrated translation
bound per unit of its absolute weight. -/
structure Test (ν : α → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (V W : ℝ) (f : (α → Plane d) → ℝ) : Prop where
  cont : Continuous f
  weight : 0 ≤ W
  bound : ∀ p, |f p| ≤ W
  shift : ∀ k u, translation ν f k u ≤ W * V * dist u 1

namespace Test

variable {f g : (α → Plane d) → ℝ} {V W W' : ℝ}

lemma zero : Test ν V 0 (fun _ => 0) :=
  ⟨continuous_const, le_rfl, by simp, by simp [translation]⟩

lemma add (hf : Test ν V W f) (hg : Test ν V W' g) :
    Test ν V (W + W') (fun p => f p + g p) := by
  refine ⟨hf.cont.add hg.cont, add_nonneg hf.weight hg.weight, fun p =>
    (abs_add_le _ _).trans (add_le_add (hf.bound p) (hg.bound p)), ?_⟩
  intro k u
  have hc (a : (α → Plane d) → ℝ) (ha : Continuous a) :
      Integrable (fun p => |a (act k u p) - a p|) (Measure.pi ν) :=
    Coherent.integrable_cont ((ha.comp (continuous_act k u)).sub ha).abs
  rw [add_mul, add_mul]
  refine le_trans ?_ (add_le_add (hf.shift k u) (hg.shift k u))
  unfold translation
  rw [← integral_add (hc f hf.cont) (hc g hg.cont)]
  refine integral_mono (hc _ (hf.cont.add hg.cont)) ((hc f hf.cont).add (hc g hg.cont)) ?_
  intro p
  change |f (act k u p) + g (act k u p) - (f p + g p)| ≤ _
  rw [add_sub_add_comm]
  exact abs_add_le _ _

lemma mul (c : ℝ) (hf : Test ν V W f) :
    Test ν V (|c| * W) (fun p => c * f p) := by
  refine ⟨continuous_const.mul hf.cont, mul_nonneg (abs_nonneg _) hf.weight, ?_, ?_⟩
  · intro p
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bound p) (abs_nonneg _)
  intro k u
  simp only [translation, ← mul_sub, abs_mul, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hf.shift k u) (abs_nonneg c)).trans_eq (by ring)

lemma sum {β : Type} {F : β → (α → Plane d) → ℝ} {w : β → ℝ}
    (S : Finset β) (h : ∀ i ∈ S, Test ν V (w i) (F i)) :
    Test ν V (∑ i ∈ S, w i) (fun p => ∑ i ∈ S, F i p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (ν := ν) (V := V))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma second_moment (hf : Test ν V W f) : (∫ p, f p ^ 2 ∂Measure.pi ν) ≤ W ^ 2 := by
  calc
    _ ≤ ∫ _ : α → Plane d, W ^ 2 ∂Measure.pi ν := by
      refine integral_mono (Coherent.integrable_cont (hf.cont.pow 2)) (integrable_const _) ?_
      intro p
      exact (sq_abs (f p)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hf.bound p) _)
    _ = _ := by simp

lemma approximable {δ B : ℝ} (hf : Test ν V W f) (hν : Invariant ν)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hv : 0 ≤ V)
    (he : 2 * W * (Fintype.card α : ℝ) * (W * V) ≤ B) (hl : 8 * coneFactor d * W ≤ B) :
    Approximable (Measure.pi ν) frameDistance B δ f :=
  approximate hν hf.cont hδ hδ' hf.weight (mul_nonneg hf.weight hv) hf.bound hf.shift he hl

end Test

/-- Translation factor shared by every entry of a refactorization
with output list R. -/
def entryRate (d : Type) [Fintype d] (R : List α) : ℝ :=
  (Fintype.card d : ℝ) * (64 * (R.length : ℝ) * (Fintype.card d : ℝ)) * Real.pi

lemma entryRate_nonneg (d : Type) [Fintype d] (R : List α) : 0 ≤ entryRate d R := by
  unfold entryRate
  positivity

variable {s : α → RowLabel} {I R : List α} {T : (α → Plane d) → α → Plane d}

lemma entry_tests (hν : Invariant ν) (hs : Separated s I) (ht : Reorders s I R T)
    (hc : Continuous T) {k : α} (hk : k ∈ R) (i j : d) :
    Test ν (entryRate d R) 1 (fun p => (coord k (T p) i j).re) ∧
      Test ν (entryRate d R) 1 (fun p => (coord k (T p) i j).im) := by
  let V := 64 * (R.length : ℝ) * (Fintype.card d : ℝ)
  have he : Continuous fun p => coord k (T p) i j := ((coord_continuous k).comp hc).matrix_elem i j
  have h₁ : Continuous fun p => (coord k (T p) i j).re := Complex.continuous_re.comp he
  have h₂ : Continuous fun p => (coord k (T p) i j).im := Complex.continuous_im.comp he
  have hv : 0 ≤ V := by unfold V; positivity
  constructor
  · refine ⟨h₁, zero_le_one, fun p =>
      (Complex.abs_re_le_norm _).trans (plane_entry_le (T p k) i j), ?_⟩
    intro l u
    have h : CircleBound (fun p => (coord k (T p) i j).re) l V := by
      intro p E
      simpa only [zero_add, coord] using (permutation_variation hs ht p l E hk i j 0).1
    rw [one_mul, rotation_dist]
    exact h.unitary hν h₁ hv u
  · refine ⟨h₂, zero_le_one, fun p =>
      (Complex.abs_im_le_norm _).trans (plane_entry_le (T p k) i j), ?_⟩
    intro l u
    have h : CircleBound (fun p => (coord k (T p) i j).im) l V := by
      intro p E
      simpa only [zero_add, coord] using (permutation_variation hs ht p l E hk i j 0).2
    rw [one_mul, rotation_dist]
    exact h.unitary hν h₂ hv u

end Kpz.Profile.Scatter
