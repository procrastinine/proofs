module

public import Mbl.Probability.Front.Trials
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Avoiding dependent failures by induction on the number of conditions

A local probability bound is expressed by multiplying through by the
probability of the conditioning event. This convention also works on
null exterior events. We keep the losses in the exponent so that
conditioning on a family of neighboring events costs a sum.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

variable {Ω I X : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {σ : X → MeasurableSpace Ω}
    {S : I → Set X} {E : I → Set Ω} {J : Set X} {B : Set Ω}

/-- Absence of every listed failure. -/
def avoid (E : I → Set Ω) (t : Finset I) : Set Ω := ⋂ i ∈ t, (E i)ᶜ

omit [MeasurableSpace Ω] in
lemma avoid_anti {s t : Finset I} (h : s ⊆ t) : avoid E t ⊆ avoid E s := by
  intro ω hω
  exact Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hω i (h hi)

/-- Upper bound on a local failure after observing arbitrary exterior data. -/
def LocalUpper (σ : X → MeasurableSpace Ω) (P : Measure Ω) (s : Set X)
    (E : Set Ω) (p : ℝ) : Prop :=
  ∀ V : Set Ω, MeasurableSet[localSpace σ sᶜ] V → P.real (E ∩ V) ≤ p * P.real V

/-- The conditional failure bound to be proved at each induction step. -/
def Rate (P : Measure Ω) (E : I → Set Ω) (a : I → ℝ) (B : Set Ω) (t : Finset I) :=
  ∀ i ∉ t, P.real (E i ∩ (avoid E t ∩ B)) ≤ a i * P.real (avoid E t ∩ B)

variable {a r : I → ℝ}

/-- If all earlier conditioning bounds hold, every extension of
an avoidance event retains at least the indicated fraction of its mass. -/
lemma extend_avoidance (hm : ∀ i, MeasurableSet (E i))
    (hr : ∀ i, Real.exp (-(r i)) ≤ 1 - a i)
    {s t : Finset I} (hst : s ⊆ t) (hi : ∀ u ⊂ t, Rate P E a B u) :
    Real.exp ((∑ j ∈ s, r j) - ∑ j ∈ t, r j) * P.real (avoid E s ∩ B) ≤
      P.real (avoid E t ∩ B) := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : s = t
    · subst s
      simp
    obtain ⟨i,hit,his⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hst,h⟩)
    have hu := erase_ssubset hit
    have hsu : s ⊆ t.erase i := subset_erase.mpr ⟨hst,his⟩
    have hk := ih _ hu hsu (fun u h => hi u (h.trans hu))
    have hb := hi _ hu i (notMem_erase _ _)
    let V := avoid E (t.erase i) ∩ B
    have hd : P.real (E i ∩ V) + P.real (avoid E t ∩ B) = P.real V := by
      have hh := measureReal_inter_add_sdiff (μ := P) (s := V) (hm i)
      have he : avoid E t ∩ B = V \ E i := by
        unfold V avoid
        rw [Set.sdiff_eq, Set.inter_comm _ (E i)ᶜ, ← Set.inter_assoc,
          ← set_biInter_insert i (t.erase i) (fun j => (E j)ᶜ), insert_erase hit]
      rw [he,Set.inter_comm]
      exact hh
    have he : (∑ j ∈ s, r j) - ∑ j ∈ t, r j =
        -(r i) + ((∑ j ∈ s, r j) - ∑ j ∈ t.erase i, r j) := by
      linarith [sum_erase_add t r hit]
    rw [he,Real.exp_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right (hr i) measureReal_nonneg).trans ?_
    change P.real (E i ∩ V) ≤ a i * P.real V at hb
    change (1 - a i) * P.real V ≤ _
    linarith

/-- A family of failures with deterministic supports, local conditional
bounds and enough room for the losses from neighboring tests. -/
structure Criteria (σ : X → MeasurableSpace Ω) (P : Measure Ω) (S : I → Set X)
    (E : I → Set Ω) (p a r : I → ℝ) : Prop where
  measurable : ∀ i, MeasurableSet[localSpace σ (S i)] (E i)
  exterior : ∀ i, LocalUpper σ P (S i) (E i) (p i)
  nonneg : ∀ i, 0 ≤ a i
  retained : ∀ i, Real.exp (-(r i)) ≤ 1 - a i
  reserve : ∀ i (N : Finset I), i ∉ N → (∀ j ∈ N, ¬ Disjoint (S i) (S j)) →
    p i ≤ a i * Real.exp (-(∑ j ∈ N, r j))

/-- The induction step also works for an extra event, even one that
is not among the events defining the avoidance set. -/
theorem condition {W : Set X} {F : Set Ω} {p u : ℝ}
    (hσ : ∀ x, σ x ≤ mΩ) (hm : ∀ i, MeasurableSet[localSpace σ (S i)] (E i))
    (hr : ∀ i, Real.exp (-(r i)) ≤ 1 - a i)
    (hb : MeasurableSet[localSpace σ Wᶜ] B)
    (hf : LocalUpper σ P W F p) (hu : 0 ≤ u)
    (t : Finset I) (hi : ∀ s ⊂ t, Rate P E a B s)
    (hp : ∀ N ⊆ t, (∀ j ∈ N, ¬ Disjoint W (S j)) →
      p ≤ u * Real.exp (-(∑ j ∈ N, r j))) :
    P.real (F ∩ (avoid E t ∩ B)) ≤ u * P.real (avoid E t ∩ B) := by
  classical
  let s := t.filter fun j => Disjoint W (S j)
  have hs : s ⊆ t := filter_subset _ _
  have hm' : MeasurableSet[localSpace σ Wᶜ] (avoid E s) := by
    apply s.measurableSet_biInter
    intro j hj
    have hsub : S j ⊆ Wᶜ :=
      fun _ h k => Set.disjoint_left.mp (mem_filter.mp hj).2 k h
    exact localSpace_mono hsub _ (hm j).compl
  have hd := hp (t \ s) sdiff_subset (by
    intro j hj h
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩))
  have he : -(∑ j ∈ t \ s, r j) = (∑ j ∈ s, r j) - ∑ j ∈ t, r j := by
    linarith [sum_sdiff (f := r) hs]
  rw [he] at hd
  have hw := extend_avoidance (fun i => localSpace_le hσ _ _ (hm i)) hr hs hi
  have hsub : F ∩ (avoid E t ∩ B) ⊆ F ∩ (avoid E s ∩ B) :=
    fun _ h => ⟨h.1,avoid_anti hs h.2.1,h.2.2⟩
  refine (measureReal_mono hsub).trans ((hf _ (hm'.inter hb)).trans ?_)
  refine (mul_le_mul_of_nonneg_right hd measureReal_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hw hu

namespace Criteria

variable {p : I → ℝ} (h : Criteria σ P S E p a r)

include h in
theorem rate (hσ : ∀ x, σ x ≤ mΩ) (hs : ∀ i, S i ⊆ J)
    (hb : MeasurableSet[localSpace σ Jᶜ] B) (t : Finset I) :
    Rate P E a B t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro i hi
    exact condition hσ h.measurable h.retained
      (localSpace_mono (Set.compl_subset_compl.mpr (hs i)) _ hb)
      (h.exterior i) (h.nonneg i) t ih
      (fun N hN => h.reserve i N (fun h => hi (hN h)))

include h in
/-- A simultaneous lower bound valid after conditioning on the whole
exterior of J. In particular the conditioning may involve other tests
supported on disjoint intervals. -/
theorem success (hσ : ∀ x, σ x ≤ mΩ) (hs : ∀ i, S i ⊆ J) (t : Finset I) :
    LocalLower σ P J (avoid E t) (Real.exp (-(∑ i ∈ t, r i))) := by
  intro B hb
  have hm (i : I) : MeasurableSet (E i) := localSpace_le hσ _ _ (h.measurable i)
  simpa [avoid] using
    extend_avoidance hm h.retained (empty_subset t) (fun u _ => h.rate hσ hs hb u)

include h in
/-- An extra test pays only for failures whose supports it intersects. -/
theorem additional (hσ : ∀ x, σ x ≤ mΩ) (hs : ∀ i, S i ⊆ J)
    {W : Set X} {F : Set Ω} {q L : ℝ} (hw : W ⊆ J)
    (hf : LocalUpper σ P W F q) (hq : 0 ≤ q) (t : Finset I)
    (hc : ∀ N ⊆ t, (∀ j ∈ N, ¬ Disjoint W (S j)) → ∑ j ∈ N, r j ≤ L)
    (hb : MeasurableSet[localSpace σ Jᶜ] B) :
    P.real (F ∩ (avoid E t ∩ B)) ≤ Real.exp L * q * P.real (avoid E t ∩ B) := by
  refine condition hσ h.measurable h.retained
    (localSpace_mono (Set.compl_subset_compl.mpr hw) _ hb)
    hf (by positivity) t (fun u _ => h.rate hσ hs hb u) ?_
  intro N hN hn
  rw [mul_comm (Real.exp L),mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right hq (Real.one_le_exp_iff.mpr (by linarith [hc N hN hn]))

end Criteria

end Mbl.Intervals
