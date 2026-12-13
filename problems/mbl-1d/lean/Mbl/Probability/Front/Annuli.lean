module

public import Mbl.Probability.Front.Geometry
public import Mbl.Probability.Front.Radii

/-!
# Selecting separating sites on opposite sides of the origin

The annuli are disjoint. A conditional lower bound on the probability
of a separating pair in each annulus makes successes frequent, while
the first Borel–Cantelli lemma clears the inner box. Only marginal
bounds are needed in the inner box.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset

namespace Mbl.Probability.Front

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℤ → MeasurableSpace Ω} {s : ℕ → ℕ} {O D : ℕ → ℤ → Set Ω}
    {C c : ℝ}

/-- An ordinary site and a separating site are mutually exclusive.
At trial m we test the classification at the new scale even on
sites seen earlier. -/
structure TrialLaw (σ : ℤ → MeasurableSpace Ω) (μ : Measure Ω) (s : ℕ → ℕ)
    (O D : ℕ → ℤ → Set Ω) (C c : ℝ) : Prop where
  subspace : ∀ i, σ i ≤ mΩ
  ordinary_meas : ∀ m i, MeasurableSet[σ i] (O m i)
  separating_meas : ∀ m i, MeasurableSet[σ i] (D m i)
  disjoint : ∀ m i, Disjoint (O m i) (D m i)
  nonneg : 0 ≤ C
  positive : 0 < c
  ordinary : ∀ᶠ m in atTop, ∀ i ∈ annulus s m, LocalLower σ μ {i} (O m i) (1-C/s m)
  separating : ∀ᶠ m in atTop, ∀ i ∈ leftSites (s m) ∪ rightSites (s m),
    LocalLower σ μ {i} (D m i) (c/s m)
  inner : ∀ᶠ m in atTop, ∀ i ∈ box (s (m-1)), μ.real (O m i)ᶜ ≤ C / s m

def trial (s : ℕ → ℕ) (O D : ℕ → ℤ → Set Ω) (m : ℕ) :=
  realize (O m) (D m) (annulus s m) (pairs (leftSites (s m)) (rightSites (s m)))

def Records (s : ℕ → ℕ) (O D : ℕ → ℤ → Set Ω) (ω : Ω) (m : ℕ) (l r : ℤ) : Prop :=
  l ∈ leftSites (s m) ∧ r ∈ rightSites (s m) ∧ ω ∈ D m l ∧ ω ∈ D m r ∧
    ∀ i ∈ box (s m), i ≠ l → i ≠ r → ω ∈ O m i

namespace TrialLaw

theorem of_conditional (hσ : ∀ i, σ i ≤ mΩ)
    (ho : ∀ m i, MeasurableSet[σ i] (O m i)) (hd : ∀ m i, MeasurableSet[σ i] (D m i))
    (hx : ∀ m i, Disjoint (O m i) (D m i)) (hC : 0 ≤ C) (hc : 0 < c)
    (h₁ : ∀ᶠ m in atTop, ∀ i, LocalLower σ μ {i} (O m i) (1-C/s m))
    (h₂ : ∀ᶠ m in atTop, ∀ i, LocalLower σ μ {i} (D m i) (c/s m)) :
    TrialLaw σ μ s O D C c where
  subspace := hσ
  ordinary_meas := ho
  separating_meas := hd
  disjoint := hx
  nonneg := hC
  positive := hc
  ordinary := h₁.mono (fun _ hh i _ => hh i)
  separating := h₂.mono (fun _ hh i _ => hh i)
  inner := by
    filter_upwards [h₁] with m hm
    intro i hi
    rw [probReal_compl_eq_one_sub (hσ i _ (ho m i))]
    linarith [(hm i).prob]

theorem of_independent (hσ : ∀ i, σ i ≤ mΩ) (hi : iIndep σ μ)
    (ho : ∀ m i, MeasurableSet[σ i] (O m i)) (hd : ∀ m i, MeasurableSet[σ i] (D m i))
    (hx : ∀ m i, Disjoint (O m i) (D m i)) (hC : 0 ≤ C) (hc : 0 < c)
    (h₁ : ∀ᶠ m in atTop, ∀ i, μ.real (O m i)ᶜ ≤ C/s m)
    (h₂ : ∀ᶠ m in atTop, ∀ i, c/s m ≤ μ.real (D m i)) :
    TrialLaw σ μ s O D C c := by
  refine of_conditional hσ ho hd hx hC hc ?_ ?_
  · filter_upwards [h₁] with m hm
    intro i
    apply LocalLower.site_of_independent hσ hi (ho m i)
    have hh := hm i
    rw [probReal_compl_eq_one_sub (hσ i _ (ho m i))] at hh
    linarith
  filter_upwards [h₂] with m hm
  exact fun i => LocalLower.site_of_independent hσ hi (hd m i) (hm i)

variable (h : TrialLaw σ μ s O D C c) (hs : Radii s)

include h

omit [IsProbabilityMeasure μ] in
lemma trial_measurable (m : ℕ) : MeasurableSet[localSpace σ (annulus s m)] (trial s O D m) :=
  realize_measurable (h.ordinary_meas m) (h.separating_meas m) _ _

include hs

lemma trial_lower : ∀ᶠ m in atTop,
    LocalLower σ μ (annulus s m) (trial s O D m) (1/100 * (Real.exp (-(2*5*C)) * c^2)) := by
  filter_upwards [h.ordinary, h.separating, hs.annulus_step,
    hs.real_grows.eventually (eventually_ge_atTop (2*C))] with m ho hd hn he
  have hp : 0 < s m := by omega
  apply realize_uniform h.subspace
    (pairs_admissible (opposite_sites hp) (left_in_ring hn) (right_in_ring hn))
    (Nat.cast_pos.mpr hp) h.nonneg h.positive.le he (ring_card hp _) (pairs_many hp)
    (h.disjoint m) (h.ordinary_meas m) (h.separating_meas m) ho
  intro t ht i hi
  have hu := (pairs_admissible (opposite_sites hp) subset_union_left subset_union_right t ht).1
  exact hd i (hu hi)

theorem successes :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∃ n ∈ Ico m (m + trialWidth m), ω ∈ trial s O D n := by
  have hc := h.positive
  exact ae_frequent_conditional h.subspace (annulus_pairwise hs.mono) h.trial_measurable
    (by positivity) (h.trial_lower hs)

theorem clean_inner : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i ∈ box (s (m-1)), ω ∈ O m i := by
  let F := fun m => ⋃ i ∈ box (s (m-1)), (O m i)ᶜ
  have hf : ∀ᶠ m in atTop, μ.real (F m) ≤ (5*C) * ((s (m-1) : ℝ) / s m) := by
    filter_upwards [h.inner, (tendsto_sub_atTop_nat 1).eventually
      (hs.grows.eventually (eventually_gt_atTop 0))] with m hm hr
    have hsize : ((box (s (m-1))).card : ℝ) ≤ 5 * (s (m-1) : ℝ) := by
      exact_mod_cast (show (box (s (m-1))).card ≤ 5 * s (m-1) by rw [box_card]; omega)
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (sum_le_sum hm).trans
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hsize (div_nonneg h.nonneg (Nat.cast_nonneg _))).trans_eq ?_
    ring
  filter_upwards [ae_eventually_avoid (hs.sum.mul_left (5*C)) hf] with ω hω
  filter_upwards [hω] with m hm
  intro i hi
  by_contra hn
  exact hm (Set.mem_iUnion₂.mpr ⟨i,hi,hn⟩)

theorem eventual_records :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∈ trial s O D m → ∃ l r, Records s O D ω m l r := by
  filter_upwards [h.clean_inner hs] with ω hω
  filter_upwards [hs.annulus_step, hω] with m hm hi
  intro htrial
  obtain ⟨l,hl,r,hr,hd,hd',hw⟩ := successful_pair (left_in_ring hm) (right_in_ring hm) htrial
  refine ⟨l,r,hl,hr,hd,hd',fun i hbox hne hne' => ?_⟩
  by_cases hin : i ∈ box (s (m-1))
  · exact hi i hin
  exact hw i (Finset.mem_sdiff.mpr ⟨hbox,hin⟩) hne hne'

end TrialLaw

end Mbl.Probability.Front
