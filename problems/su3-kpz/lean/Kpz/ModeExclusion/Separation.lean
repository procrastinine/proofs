import Kpz.ModeExclusion.Atoms

/-!
# A velocity test for independent modes

The time at which a lower bound is observed may vary with the window.
The upper bounds only need to be one-sided, and the localization of
an individual mode does not have to be uniform in its scales or drift.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


abbrev Signal := ∀ n : ℕ, Fin n → ℝ → ℝ

/-- Every window receives a signal comparable with its width at
arbitrarily large times. -/
def Persistent (A : Signal) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (j : Fin n), ∃ᶠ t : ℝ in atTop, b / n ≤ A n j t

/-- A mode is detected asymptotically only at its own drift. -/
def Localized (B : Signal) (w : ℝ) : Prop :=
  ∀ (n : ℕ) (j : Fin n), w ∉ window j → Tendsto (B n j) atTop (𝓝 0)

variable {ι : Type*} {A : Signal} {B : ι → Signal} {w a α : ι → ℝ}

open scoped Classical

theorem mode_majorant {u : ι → ℝ → ℝ} {U : ℝ → ℝ} (hit : ι → Prop)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hb : ∀ i t, 0 < t → u i t ≤ a i)
    (hl : ∀ i, ¬ hit i → Tendsto (u i) atTop (𝓝 0))
    (he : ∀ t, 0 < t → HasSum (fun i => u i t) (U t)) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 (∑' i, if hit i then a i else 0)) ∧
      ∀ᶠ t in atTop, U t ≤ g t := by
  let g := fun t i => if hit i then a i else max 0 (u i t)
  have h₀ (t : ℝ) (i : ι) : 0 ≤ g t i := by
    unfold g
    split <;> simp [ha]
  have h₁ (t : ℝ) (ht : 0 < t) (i : ι) : g t i ≤ a i := by
    unfold g
    split
    · exact le_rfl
    · exact max_le (ha i) (hb i t ht)
  have hlim : Tendsto (fun t => ∑' i, g t i) atTop (𝓝 (∑' i, if hit i then a i else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun i => ?_) ?_
    · by_cases hi : hit i
      · simp [g,hi]
      · simpa [g,hi] using
          (tendsto_const_nhds (x:=(0:ℝ))).max (hl i hi)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht i
      exact (Real.norm_of_nonneg (h₀ t i)).le.trans (h₁ t ht i)
  refine ⟨_,hlim,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have H := he t ht
  rw [← H.tsum_eq]
  refine H.summable.tsum_le_tsum (fun i => ?_)
    (Summable.of_nonneg_of_le (h₀ t) (h₁ t ht) hs)
  unfold g
  split
  · exact hb i t ht
  · exact le_max_right _ _

lemma mode_bound (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hb : ∀ i n j t, 0 < t → B i n j t ≤ a i)
    (hl : ∀ i, Localized (B i) (w i))
    (he : ∀ n j t, 0 < t → HasSum (fun i => B i n j t) (A n j t))
    {n : ℕ} {j : Fin n} {c : ℝ} (h : ∃ᶠ t : ℝ in atTop, c ≤ A n j t) :
    c ≤ ∑' i, localizedMass w a j i := by
  obtain ⟨g,hg,hu⟩ := mode_majorant (u:=fun i => B i n j) (fun i => w i ∈ window j)
    ha hs (fun i => hb i n j) (fun i => hl i n j) (he n j)
  exact ge_of_tendsto_of_frequently hg ((h.and_eventually hu).mono fun _ h => h.1.trans h.2)

theorem summable_fourth (h : Summable fun i => α i ^ 2) :
    Summable fun i => α i ^ 4 := by
  have hp := fun i => sq_nonneg (α i)
  have e : Function.Injective (fun i : ι => (i,i)) := fun _ _ h => congrArg Prod.fst h
  exact ((h.mul_of_nonneg h hp hp).comp_injective e).congr fun i => by simp; ring

/-- The conclusion is valid for any index type, in particular for
finitely or countably many modes. -/
theorem Persistent.excludes (h : Persistent A) (hs : Summable fun i => α i ^ 2)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i n j t, 0 < t → B i n j t ≤ C)
    (hl : ∀ i, Localized (B i) (w i))
    (he : ∀ n j t, 0 < t → HasSum (fun i => α i ^ 4 * B i n j t) (A n j t)) :
    False := by
  obtain ⟨b,hb',ha⟩ := h
  have hs' := (summable_fourth hs).mul_right C
  exact no_atomic_domination (w:=w) (fun i => mul_nonneg (by positivity) hc) hs' hb'
    fun n j => mode_bound (B:=fun i n j t => α i ^ 4 * B i n j t)
      (fun i => mul_nonneg (by positivity) hc) hs'
      (fun i n j t ht => mul_le_mul_of_nonneg_left (hb i n j t ht) (by positivity))
      (fun i n j hi => by simpa using (hl i n j hi).const_mul (α i ^ 4))
      he (ha n j)

end Kpz.ModeExclusion
