module

public import Mbl.Intervals.Long

/-!
# Local specifications, preliminary failures and first failures

A fixed pair of position and length can have several specifications,
for example different endpoints or pinning conditions. Their union
is a single event for the avoidance argument. The successful event
is common to all systems whose first failures are among these tests.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

variable {Ω I X : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {σ : X → MeasurableSpace Ω}
    {S : I → Set X} {E : I → Set Ω} {J : Set X} {B : Set Ω}

namespace LocalUpper

variable {U : Set X} {p q : ℝ} {F : Set Ω}

omit [IsFiniteMeasure P] in
theorem mono (h : LocalUpper σ P U F p) (hp : p ≤ q) : LocalUpper σ P U F q :=
  fun _ hv => (h _ hv).trans (mul_le_mul_of_nonneg_right hp measureReal_nonneg)

theorem restrict (h : LocalUpper σ P U F p) {G : Set Ω} (hg : G ⊆ F) :
    LocalUpper σ P U G p := by
  intro V hv
  exact (measureReal_mono (show G ∩ V ⊆ F ∩ V from fun _ hh => ⟨hg hh.1,hh.2⟩)).trans (h V hv)

omit [IsFiniteMeasure P] in
theorem union (t : Finset I) (p : I → ℝ)
    (h : ∀ i ∈ t, LocalUpper σ P U (E i) (p i)) :
    LocalUpper σ P U (⋃ i ∈ t, E i) (∑ i ∈ t, p i) := by
  intro V hv
  rw [Set.iUnion₂_inter, sum_mul]
  exact (measureReal_biUnion_finset_le t (fun i => E i ∩ V)).trans
    (sum_le_sum fun i hi => h i hi V hv)

end LocalUpper

/-- The event of failing this test once every required earlier test
is successful. The predecessor relation may be much sparser than the
full ordering by scale. -/
def first {L : Type*} (F : L → Set Ω) (before : L → L → Prop) (i : L) : Set Ω :=
  {ω | ω ∈ F i ∧ ∀ j, before j i → ω ∉ F j}

omit [MeasurableSpace Ω] in
theorem no_first {L : Type*} {F : L → Set Ω} {before : L → L → Prop}
    (rank : L → ℕ) (hl : ∀ i j, before j i → rank j < rank i)
    {G : Set Ω} (hg : ∀ i, Disjoint G (first F before i)) :
    G ⊆ ⋂ i, (F i)ᶜ := by
  intro ω hω
  have h (n : ℕ) : ∀ i, rank i = n → ω ∉ F i := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hf
      exact Set.disjoint_left.mp (hg i) hω
        ⟨hf,fun j hj => ih _ (hi ▸ hl i j hj) j rfl⟩
  exact Set.mem_iInter.mpr fun i => h _ i rfl

/-- Each local specification is either a preliminary test on one cell
or a denominator test at prior success. -/
structure Specifications {I L Ω : Type*} [MeasurableSpace Ω]
    (σ : ℤ → MeasurableSpace Ω) (P : Measure Ω)
    (S : I → Set ℤ) (w : I → ℕ) (T B : ℝ)
    (labels : I → Finset L) (F : I → L → Set Ω) : Prop where
  number : ∀ i, ((labels i).card : ℝ) ≤ Real.exp (8*T)
  local_event : ∀ i j, j ∈ labels i → MeasurableSet[localSpace σ (S i)] (F i j)
  bounds : ∀ i j, j ∈ labels i →
    (w i = 1 ∧ LocalUpper σ P (S i) (F i j) (Real.exp (-30*T))) ∨
    LocalUpper σ P (S i) (F i j) (Real.exp (-24*T-8*B*w i))

/-- Group all specifications that have the same position and length. -/
def grouped {I L Ω : Type*} (labels : I → Finset L) (F : I → L → Set Ω) (i : I) :=
  ⋃ j ∈ labels i, F i j

namespace Specifications

variable {L : Type*} {labels : I → Finset L} {F : I → L → Set Ω}
    {σ : ℤ → MeasurableSpace Ω} {S : I → Set ℤ} {w : I → ℕ} {T B : ℝ}
    (h : Specifications σ P S w T B labels F)

include h in
omit [IsFiniteMeasure P] in
theorem measurable (i : I) :
    MeasurableSet[localSpace σ (S i)] (grouped labels F i) :=
  (labels i).measurableSet_biUnion (h.local_event i)

include h in
omit [IsFiniteMeasure P] in
theorem upper (hB : 1 ≤ B) (hT : B ≤ T) (i : I) :
    LocalUpper σ P (S i) (grouped labels F i) (cap T B (w i)) := by
  let a := Real.exp (-24*T-4*B*w i)
  have hh (j : L) (hj : j ∈ labels i) : LocalUpper σ P (S i) (F i j) a := by
    rcases h.bounds i j hj with ⟨hw,hp⟩ | hp
    · refine hp.mono (Real.exp_le_exp.mpr ?_)
      rw [hw,Nat.cast_one]
      linarith
    · exact hp.mono (Real.exp_le_exp.mpr
        (by linarith [mul_nonneg (zero_le_one.trans hB) (Nat.cast_nonneg (α := ℝ) (w i))]))
  refine (LocalUpper.union (labels i) (fun _ => a) hh).mono ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h.number i) (Real.exp_pos _).le).trans_eq ?_
  unfold cap
  rw [← Real.exp_add]
  congr 1
  ring

include h in
/-- Conditional simultaneous success, including declared additional
exceptions. The set of target tests can be infinite if its first
failures are covered by the finite family of local specifications. -/
theorem simultaneous {y : I → ℤ} {R : ℕ} (hg : Geometry S y w R)
    (hσ : ∀ x, σ x ≤ mΩ) {J : Set ℤ} (hs : ∀ i, S i ⊆ J)
    (hB : 1 ≤ B) (hT : B ≤ T) (hR : 8 * (2*(R : ℝ)+1) ≤ Real.exp (10*T))
    (t : Finset I) {n : ℕ} (hn : (t.image y).card ≤ n)
    {D : Type*} (fail : D → Set Ω) (before : D → D → Prop) (rank : D → ℕ)
    (hr : ∀ i j, before j i → rank j < rank i)
    (hc : ∀ d, first fail before d ⊆ ⋃ i ∈ t, grouped labels F i) :
    ∃ G : Set Ω, MeasurableSet[localSpace σ J] G ∧ G ⊆ ⋂ d, (fail d)ᶜ ∧
      LocalLower σ P J G (Real.exp (-(Real.exp (-T)^2*n))) ∧
      ∀ {W : Set ℤ} {X : Set Ω} {z : ℤ} {u : ℝ}, W ⊆ J → Within W z R 1 →
        LocalUpper σ P W X u → 0 ≤ u → ∀ V : Set Ω, MeasurableSet[localSpace σ Jᶜ] V →
          P.real (X ∩ (G ∩ V)) ≤ 2*u * P.real (G ∩ V) := by
  let E := grouped labels F
  have hh : 1 ≤ T := hB.trans hT
  refine ⟨avoid E t,?_,?_,hg.success hh hB hR h.measurable (h.upper hB hT)
    hσ hs t hn,?_⟩
  · exact t.measurableSet_biInter fun i _ => localSpace_mono (hs i) _ (h.measurable i).compl
  · apply no_first rank hr
    intro d
    refine Set.disjoint_left.mpr fun ω hω hd => ?_
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hc d hd)
    exact Set.mem_iInter₂.mp hω i hi he
  intro W X z u hw hw' hx hu V hv
  exact hg.additional hh hB hR h.measurable (h.upper hB hT) hσ hs hw hw' hx hu t hv

end Specifications

end Mbl.Intervals
