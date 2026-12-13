module

public import Mbl.Limits.LocalSpectrumSearch
public import Mbl.Limits.LocalSpectrumMoment

/-!
# Finding two good intervals simultaneously at every scale

Each direction and scale may have its own sequence of success events.
Searches start at a distance R from the probe and use disjoint candidate
intervals of length 2n. A single measurable coefficient for R has an
exponential tail, even when different search regions overlap.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Slow

open CutScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g η : ℝ} {s : Bool → ℝ → ℕ → ℕ → Set Ω}

private lemma stretch_tail {Y : Ω → ℕ} {K a : ℝ} (ha : 0 < a) (hK : 0 < K)
    (ht : ∀ u : ℝ, 1 ≤ u → P.real {ω | u < (Y ω : ℝ)} ≤ K * Real.exp (-u))
    (u : ℝ) :
    P.real {ω | u < a * Y ω} ≤ (K + Real.exp 1) * Real.exp (-a⁻¹ * u) := by
  have he : {ω | u < a * Y ω} = {ω | u/a < (Y ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, div_lt_iff₀ ha, mul_comm a]
  rw [he,neg_mul,inv_mul_eq_div,add_mul]
  by_cases hu : 1 ≤ u/a
  · exact (ht _ hu).trans (le_add_of_nonneg_right (by positivity))
  refine measureReal_le_one.trans ?_
  have h₁ : 1 ≤ Real.exp 1 * Real.exp (-(u/a)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith
  exact h₁.trans (le_add_of_nonneg_left (by positivity))

omit [MeasurableSpace Ω] in
private lemma usable {b : Bool} {m n : ℕ} {ω : Ω}
    (hh : ω ∉ blocked (s b (2*width*m)) g η m) (hn : 3 ≤ n) :
    ∃ j : ℕ, ω ∈ s b (2*width*m) n j ∧
      (j+1 : ℝ) * (2*n) ≤ radius g η (2*width*m) n := by
  have ha : ω ∉ miss (s b (2*width*m)) n (tests g η m n) := by
    intro hu
    exact hh (Set.mem_iUnion.mpr ⟨n,by simpa only [hn, ↓reduceIte] using hu⟩)
  unfold miss at ha
  simp only [Set.mem_ofPred_eq,not_forall,not_not] at ha
  obtain ⟨j,hj,hw⟩ := ha
  have he : (j : ℝ) + 1 ≤ (tests g η m n : ℝ) := by exact_mod_cast hj
  exact ⟨j,hw,(mul_le_mul_of_nonneg_right he (by positivity)).trans (tests_fit g η m hn)⟩

/-- A common choice of radius coefficient M works at all n and in both
directions. The endpoint of the successful trial is at most R beyond
the start of the search, hence at most 2R from the observed site. -/
theorem two_sided_grid (hg : 0 < g) (hη : 0 < η)
    (hs : ∀ b M n j, MeasurableSet (s b M n j))
    (hfail : ∀ b M, 1 ≤ M → ∀ n, 3 ≤ n → ∀ j,
      P.real (miss (s b M) n (j+1)) ≤
        (1 - Real.exp (-(η*g)*n)) * P.real (miss (s b M) n j)) :
    ∃ M : Ω → ℝ, Measurable M ∧
      (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ u : ℝ, 1 ≤ u →
        P.real {ω | u < M ω} ≤ K * Real.exp (-c*u)) ∧
      ∀ᵐ ω ∂P, 1 ≤ M ω ∧ ∀ b n, 3 ≤ n →
        ∃ j : ℕ, ω ∈ s b (M ω) n j ∧
          (j+1 : ℝ) * (2*n) ≤ radius g η (M ω) n := by
  let L := ∑' n : ℕ, ((n : ℝ)^2)⁻¹
  have hL : 0 ≤ L := tsum_nonneg (fun _ => by positivity)
  let A (b : Bool) (m : ℕ) := blocked (s b (2*width*m)) g η m
  let B (m : ℕ) := A false m ∪ A true m
  have hB (m : ℕ) : MeasurableSet (B m) :=
    (blocked_measurable (hs false _) _ _ _).union
      (blocked_measurable (hs true _) _ _ _)
  have h₁ (m : ℕ) (hm : 1 ≤ m) : 1 ≤ 2*width*m := by
    have hn : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    exact one_le_mul_of_one_le_of_one_le (by linarith [width_ge]) hn
  have hh (m : ℕ) (hm : 1 ≤ m) :
      P.real (B m) ≤ Real.exp (1-(m : ℝ)) * (1 + 2*L) := by
    have hb (b : Bool) : P.real (A b m) ≤ Real.exp (1-(m : ℝ)) * L :=
      blocked_bound hg hη (hfail b _ (h₁ m hm)) hm
    exact (measureReal_union_le _ _).trans
      ((add_le_add (hb false) (hb true)).trans (by linarith [Real.exp_pos (1-(m : ℝ))]))
  obtain ⟨Y,hY,⟨K,hK,ht⟩,ha⟩ := budget hB (by positivity : 0 < 1 + 2*L) hh
  have hw := width_pos
  refine ⟨fun ω => 2*width*Y ω, ((measurable_from_nat (f := fun n => (n : ℝ))).comp hY).const_mul _,
    ⟨K + Real.exp 1,(2*width)⁻¹,by positivity,by positivity,fun u _ =>
      stretch_tail (by positivity) hK ht u⟩,?_⟩
  filter_upwards [ha] with ω hω
  refine ⟨h₁ _ hω.1,fun b n hn => ?_⟩
  have hb : ω ∉ A b (Y ω) := by
    intro hh
    apply hω.2
    cases b
    · exact Or.inl hh
    · exact Or.inr hh
  exact usable hb hn

end Slow

end Mbl.Limits
