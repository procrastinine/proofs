module

public import Mbl.Probability.JetHellmann

/-!
# Arbitrary-order energy tests under coordinate resampling

We first bound a mixed derivative and its variation in one more field.
A first crossing among a sequence of thresholds then detects any specified
higher-order response of a level close to a prescribed value. Every test
is simultaneous over all normalized solutions of the differentiated
equations.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory Function
open scoped ENNReal

namespace Mbl.Probability

open Jet

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

private lemma isClosed_setOf_forall {X J : Type*} [TopologicalSpace X] {P : X → J → Prop}
    (h : ∀ j, IsClosed {x | P x j}) : IsClosed {x | ∀ j, P x j} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

/-- The equations and inequalities for all orders form a closed set in
finite-dimensional data. Projecting out the witnesses gives a countable
union of compact sets. -/
lemma measurableSet_jetVisible {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    {A : X → Finset α → Matrix ι ι ℂ} {V : X → Matrix ι ι ℂ}
    (hA : Continuous A) (hV : Continuous V) (S : Finset α) (c δ η : ℝ) :
    MeasurableSet {s | JetVisible (A s) (V s) S c δ η} := by
  let W := X × (Finset α → ℝ) × (Finset α → ι → ℂ)
  let H : W → Finset α → Matrix ι ι ℂ := fun z => A z.1
  let B : W → Matrix ι ι ℂ := fun z => V z.1
  let e : W → Finset α → ℝ := fun z => z.2.1
  let v : W → Finset α → ι → ℂ := fun z => z.2.2
  have hH : Continuous H := hA.comp continuous_fst
  have hB : Continuous B := hV.comp continuous_fst
  have he : Continuous e := continuous_snd.fst
  have hv : Continuous v := continuous_snd.snd
  let C : Set W := {z |
    (∀ T, overlap (v z) (v z) T = if T = ∅ then 1 else 0) ∧
    (∀ T, action (H z) (v z) T = scale (e z) (v z) T) ∧
    |e z S - c| ≤ δ ∧ η ≤ ‖transition (v z) (v z) (B z) S‖}
  have hC : IsClosed C := by
    dsimp only [C, overlap, action, scale, transition, elem, pair]
    refine IsClosed.and (isClosed_setOf_forall fun T => isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_setOf_forall fun T => isClosed_eq ?_ ?_)
      (IsClosed.and (isClosed_le ?_ continuous_const) (isClosed_le continuous_const ?_)))
    all_goals fun_prop
  have eq : {s | JetVisible (A s) (V s) S c δ η} = Prod.fst '' C := by
    ext s
    constructor
    · rintro ⟨p,hp,hq⟩
      exact ⟨(s,p.energy,p.vec),⟨p.unit,congrFun p.eigen,hp,hq⟩,rfl⟩
    · rintro ⟨⟨s,e,v⟩, ⟨hu,hp,hg,ht⟩, rfl⟩
      exact ⟨⟨e,v,hu,funext hp⟩,hg,ht⟩
  obtain ⟨U,hU,hU'⟩ := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset hC (Set.subset_univ C))
  rw [eq, ← hU']
  exact MeasurableSet.iUnion fun m => (hU m).measurableSet

variable {I : Type*} [Fintype I] [DecidableEq I] {μ : Measure (I → ℝ)}
    [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}
    {H : (I → ℝ) → Matrix ι ι ℂ} {C : α → Matrix ι ι ℂ}

theorem ConditionalBound.jet_measure {i : I} (hi : ConditionalBound μ i q)
    {V : Matrix ι ι ℂ}
    (hH : Continuous H) (h : ∀ x, (H x).IsHermitian) (hC : ∀ j, (C j).IsHermitian)
    (hl : ∀ x t, H (update x i t) = H x + ((t - x i : ℝ) : ℂ) • V)
    (S : Finset α) (c : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | JetVisible (affine (H x) C) V S c δ η} ≤
      2 * cost (Fintype.card ι) S.card * q (8 * δ / η) := by
  have hA : Continuous (fun x => affine (H x) C) := by
    refine continuous_pi fun T => ?_
    by_cases ht : T = ∅
    · simpa [ht] using hH
    · simp only [affine, ht, ite_false]
      exact continuous_const
  refine hi.section_bound (measurableSet_jetVisible hA continuous_const _ _ _ _) ?_
  intro x ν hν
  have he (s t : ℝ) :
      H (update x i s) - H (update x i t) = ((s - t : ℝ) : ℂ) • V := by
    rw [hl, hl, add_sub_add_left_eq_sub, ← sub_smul, ← Complex.ofReal_sub, sub_sub_sub_cancel_right]
  exact affine_jet_measure (A := fun t => affine (H (update x i t)) C)
    (fun _ => affine_hermitian (h _) hC) (affine_line C he) S hν c hδ hη



/-- An energy close to c with a large mixed derivative. The empty subset
does not constitute a derivative. -/
def JetDetected (H : Matrix ι ι ℂ) (C : α → Matrix ι ι ℂ)
    (S : Finset α) (c δ η : ℝ) : Prop :=
  S.Nonempty ∧ ∃ p : JetState (affine H C), |p.energy ∅ - c| ≤ δ ∧ η ≤ |p.energy S|

omit [Fintype α] in
lemma JetDetected.step {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (hC : ∀ i, (C i).IsHermitian)
    {a : α} {S : Finset α} (haS : a ∉ S) (r : ℕ → ℝ) (c : ℝ)
    (h : JetDetected A C (insert a S) c (r 0) (r (S.card + 1))) :
    JetDetected A C S c (r 0) (r S.card) ∨
      JetVisible (affine A C) (C a) S (if S = ∅ then c else 0) (r S.card) (r (S.card + 1)) := by
  obtain ⟨_,p,hg,hr⟩ := h
  have he : r (S.card + 1) ≤ ‖transition p.vec p.vec (C a) S‖ := by
    rwa [← p.affine_hellmann ha hC haS, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_empty_or_nonempty S with hS | hS
  · subst S
    exact Or.inr ⟨p, by simpa using hg,he⟩
  rcases le_total (r S.card) |p.energy S| with hl | hl
  · exact Or.inl ⟨hS,p,hg,hl⟩
  · exact Or.inr ⟨p,by simpa [hS.ne_empty] using hl,he⟩

/-- Arbitrary positive thresholds let us choose the tested interval
length separately at each order. -/
theorem jet_threshold_measure (hH : Continuous H) (h : ∀ x, (H x).IsHermitian)
    (hC : ∀ j, (C j).IsHermitian) (d : α → I) (S : Finset α)
    (hμ : ∀ a ∈ S, ConditionalBound μ (d a) q)
    (hl : ∀ a ∈ S, ∀ x t, H (update x (d a) t) = H x + ((t - x (d a) : ℝ) : ℂ) • C a)
    (c : ℝ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    μ {x | JetDetected (H x) C S c (r 0) (r S.card)} ≤
      ∑ n ∈ range S.card, 2 * cost (Fintype.card ι) n * q (8 * r n / r (n + 1)) := by
  induction S using Finset.induction_on with
  | empty => simp [JetDetected]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha, sum_range_succ]
    have hs := ih (fun b hb => hμ b (mem_insert_of_mem hb))
      (fun b hb => hl b (mem_insert_of_mem hb))
    have ht := (hμ a (mem_insert_self _ _)).jet_measure hH h hC (hl a (mem_insert_self _ _))
      S (if S = ∅ then c else 0) (hr S.card) (hr (S.card + 1))
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hs ht))
    exact fun x hx => JetDetected.step (h x) hC ha r c hx

namespace Jet

/-- Sum of the rank bounds up to order k, excluding the last order. -/
def totalCost (D k : ℕ) : ℕ := ∑ n ∈ range k, cost D n

end Jet

/-- Geometric thresholds give the same interval length at every step.
Only the coordinates appearing in the chosen derivative are resampled. -/
theorem jet_geometric_measure (hH : Continuous H) (h : ∀ x, (H x).IsHermitian)
    (hC : ∀ j, (C j).IsHermitian) (d : α → I) (S : Finset α)
    (hμ : ∀ a ∈ S, ConditionalBound μ (d a) q)
    (hl : ∀ a ∈ S, ∀ x t, H (update x (d a) t) = H x + ((t - x (d a) : ℝ) : ℂ) • C a)
    (c : ℝ) {η a : ℝ} (hη : 0 < η) (ha : 0 < a) :
    μ {x | JetDetected (H x) C S c (η * a ^ S.card) η} ≤
      2 * totalCost (Fintype.card ι) S.card * q (8 * a) := by
  let r := fun n : ℕ => η * a ^ (S.card - n)
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hs := jet_threshold_measure hH h hC d S hμ hl c r hr
  have h0 : r 0 = η * a ^ S.card := by simp [r]
  have h1 : r S.card = η := by simp [r]
  rw [h0, h1] at hs
  refine hs.trans_eq ?_
  rw [totalCost, Nat.cast_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hl' := mem_range.mp hn
  have he : r n = r (n + 1) * a := by
    unfold r
    rw [show S.card - n = (S.card - (n + 1)) + 1 by omega, pow_succ, mul_assoc]
  rw [he, show 8 * (r (n + 1) * a) / r (n + 1) = 8 * a by
    have hh := hr (n + 1)
    field_simp]

/-- A power-law inverse image estimate for arbitrary order. The bound
applies simultaneously to the entire spectrum, even at degeneracies. -/
theorem jet_detected_measure (hH : Continuous H) (h : ∀ x, (H x).IsHermitian)
    (hC : ∀ j, (C j).IsHermitian) (d : α → I) (S : Finset α)
    (hμ : ∀ a ∈ S, ConditionalBound μ (d a) q)
    (hl : ∀ a ∈ S, ∀ x t, H (update x (d a) t) = H x + ((t - x (d a) : ℝ) : ℂ) • C a)
    (c : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | JetDetected (H x) C S c δ η} ≤
      2 * totalCost (Fintype.card ι) S.card * q (8 * (δ / η) ^ (S.card : ℝ)⁻¹) := by
  by_cases he : S = ∅
  · simp [he, JetDetected]
  have hk := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
  let a := (δ / η) ^ (S.card : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hi : η * a ^ S.card = δ := by
    rw [show a ^ S.card = δ / η from Real.rpow_inv_natCast_pow (by positivity) hk]
    field_simp
  have hs := jet_geometric_measure hH h hC d S hμ hl c hη ha
  rwa [hi] at hs

end Mbl.Probability
