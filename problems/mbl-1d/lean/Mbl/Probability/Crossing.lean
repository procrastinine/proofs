module

public import Mbl.Probability.HellmannFeynman

/-!
# Pairs of levels in different conserved sectors

Each sector can have its own dimension and its own field matrices. If
two normalized eigenstates in different sectors are distinguished by
some field expectation, the entire cross-sector spectrum obeys a gap
estimate. This allows the distinguishing field to change from one pair
of states to the next.
-/

@[expose] public section
noncomputable section

open Finset Matrix Function MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {J K : Type*} [Fintype J] [Fintype K]

/-- A pair from the two matrix families with a gap at most δ and a
difference of expectations at least η. -/
def CrossVisible (H B : Matrix J J ℂ) (G D : Matrix K K ℂ) (δ η : ℝ) : Prop :=
  ∃ (p : State H) (q : State G), |p.energy - q.energy| ≤ δ ∧
    η ≤ ‖elem p.vec B p.vec - elem q.vec D q.vec‖

lemma measurableSet_crossVisible {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    {H : X → Matrix J J ℂ} {G : X → Matrix K K ℂ} (hH : Continuous H) (hG : Continuous G)
    (B : Matrix J J ℂ) (D : Matrix K K ℂ) (δ η : ℝ) :
    MeasurableSet {x | CrossVisible (H x) B (G x) D δ η} := by
  let W := X × (ℝ × (J → ℂ)) × (ℝ × (K → ℂ))
  let a : W → ℝ := fun y => y.2.1.1
  let p : W → J → ℂ := fun y => y.2.1.2
  let b : W → ℝ := fun y => y.2.2.1
  let z : W → K → ℂ := fun y => y.2.2.2
  have ha : Continuous a := continuous_snd.fst.fst
  have hp : Continuous p := continuous_snd.fst.snd
  have hb : Continuous b := continuous_snd.snd.fst
  have hz : Continuous z := continuous_snd.snd.snd
  let L : W → Matrix J J ℂ := fun y => H y.1
  let R : W → Matrix K K ℂ := fun y => G y.1
  have hL : Continuous L := hH.comp continuous_fst
  have hR : Continuous R := hG.comp continuous_fst
  let C : Set W := {y |
    star (p y) ⬝ᵥ p y = 1 ∧ L y *ᵥ p y = (a y : ℂ) • p y ∧
    star (z y) ⬝ᵥ z y = 1 ∧ R y *ᵥ z y = (b y : ℂ) • z y ∧
    |a y - b y| ≤ δ ∧ η ≤ ‖elem (p y) B (p y) - elem (z y) D (z y)‖}
  have hC : IsClosed C := by
    dsimp only [C, elem]
    refine IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ ?_) (IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ ?_) (IsClosed.and (isClosed_le ?_ continuous_const)
      (isClosed_le continuous_const ?_)))))
    all_goals fun_prop
  have he : {x | CrossVisible (H x) B (G x) D δ η} = Prod.fst '' C := by
    ext x
    constructor
    · rintro ⟨p₁,z₁,hg,hv⟩
      exact ⟨(x,(p₁.energy,p₁.vec),(z₁.energy,z₁.vec)),
        ⟨p₁.unit,p₁.eigen,z₁.unit,z₁.eigen,hg,hv⟩,rfl⟩
    · rintro ⟨⟨y,⟨a',p'⟩,⟨b',z'⟩⟩,⟨hu,he,hu',he',hg,hv⟩,rfl⟩
      exact ⟨⟨a',p',hu,he⟩,⟨b',z',hu',he'⟩,hg,hv⟩
  obtain ⟨U,hU,hU'⟩ := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset hC (Set.subset_univ C))
  rw [he, ← hU']
  exact MeasurableSet.iUnion fun m => (hU m).measurableSet

variable {I : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- A conserved sector with continuous labelled levels and an affine
dependence on each field. -/
structure SpectralBlock (I J : Type*) [DecidableEq I] [Fintype J] [DecidableEq J] where
  H : (I → ℝ) → Matrix J J ℂ
  B : I → Matrix J J ℂ
  levels : (I → ℝ) → J → ℝ
  spectrum : ∀ x, HasLevels (H x) (levels x)
  continuous : Continuous H
  continuous_levels : ∀ a, Continuous (fun x => levels x a)
  line : ∀ x i t, H (update x i t) = H x + ((t - x i : ℝ) : ℂ) • B i

namespace SpectralBlock

variable (S : SpectralBlock I J) (T : SpectralBlock I K)

theorem hermitian (x : I → ℝ) : (S.H x).IsHermitian := (S.spectrum x).hermitian

theorem slope_hermitian (i : I) : (S.B i).IsHermitian := by
  have h := (S.hermitian (update 0 i 1)).sub (S.hermitian 0)
  simpa [S.line] using h

theorem derivative {x : I → ℝ} (hs : Injective (S.levels x)) (i : I)
    {a : J} (p : State (S.H x)) (hp : p.energy = S.levels x a) :
    HasDerivAt (fun t => S.levels (update x i t) a) (elem p.vec (S.B i) p.vec).re (x i) := by
  have hu : Continuous (update x i) := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst j
      simp only [update_self]
      exact continuous_id
    · simp only [update_of_ne hj]
      exact continuous_const
  let G := fun t => S.H (update x i t)
  let e := fun t => S.levels (update x i t)
  have hh : ∀ t, HasLevels (G t) (e t) := fun t => S.spectrum (update x i t)
  have hc : ∀ b, ContinuousAt (fun t => e t b) (x i) :=
    fun b => ((S.continuous_levels b).comp hu).continuousAt
  have hb : ∀ t, G t = G (x i) + ((t - x i : ℝ) : ℂ) • S.B i := by
    intro t
    unfold G
    rw [update_eq_self]
    exact S.line x i t
  have hf := HasLevels.hellmann_feynman hh hc hb a
    (by unfold e; rw [update_eq_self]; exact fun b h => hs.ne h)
  unfold G e at hf
  rw [update_eq_self] at hf
  exact hf p hp

/-- Distinct sectors can be distinguished by the field expectations.
The field is allowed to depend on the sample and both eigenstates. -/
def Separated (κ : ℝ) : Prop :=
  ∀ x (p : State (S.H x)) (q : State (T.H x)), ∃ i : I,
    κ ≤ |(elem p.vec (S.B i) p.vec).re - (elem q.vec (T.B i) q.vec).re|

variable [Fintype I] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞} {δ κ : ℝ}

lemma coordinate_measure {i : I} (hi : ConditionalBound μ i q)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    μ {x | CrossVisible (S.H x) (S.B i) (T.H x) (T.B i) δ κ} ≤
      2 * (Fintype.card J * Fintype.card K : ℝ≥0∞) * q (8 * δ / κ) := by
  apply hi.section_bound (measurableSet_crossVisible S.continuous T.continuous _ _ δ κ)
  intro x ν hν
  let P := Pencil.affine _ _ (S.hermitian (update x i 0)) (S.slope_hermitian i)
  let Q := Pencil.affine _ _ (T.hermitian (update x i 0)) (T.slope_hermitian i)
  have hh := P.exceptional_measure Q hν hδ hκ
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at hh
  refine (measure_mono ?_).trans hh
  intro t ht
  have hs := S.line (update x i 0) i t
  have hg := T.line (update x i 0) i t
  simp only [update_idem, update_self, sub_zero] at hs hg
  change CrossVisible (S.H (update x i t)) _ (T.H (update x i t)) _ _ _ at ht
  rw [hs, hg] at ht
  obtain ⟨u,v,hd,hv⟩ := ht
  exact P.mem_exceptional_of_expectation Q u v hd (by simpa only [P,Q,Pencil.affine_slope])

/-- The dimension cost for controlling every pair of levels is the
product of the two block dimensions. -/
theorem crossing_measure (hμ : ∀ i, ConditionalBound μ i q) (hδ : 0 < δ)
    (hκ : 0 < κ) (hsep : S.Separated T κ) :
    μ {x | ∃ a b, |S.levels x a - T.levels x b| ≤ δ} ≤
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card J * Fintype.card K : ℝ≥0∞) * q (8 * δ / κ)) := by
  let W := fun i => {x | CrossVisible (S.H x) (S.B i) (T.H x) (T.B i) δ κ}
  refine (measure_mono (t := ⋃ i, W i) ?_).trans ((measure_iUnion_fintype_le μ W).trans ?_)
  · rintro x ⟨a,b,hab⟩
    obtain ⟨p,hp⟩ := (S.spectrum x).state a
    obtain ⟨z,hz⟩ := (T.spectrum x).state b
    obtain ⟨i,hi⟩ := hsep x p z
    refine Set.mem_iUnion.mpr ⟨i,p,z,by rwa [hp,hz],hi.trans ?_⟩
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  · simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => S.coordinate_measure T (hμ i) hδ hκ

end SpectralBlock

end Mbl.Probability
