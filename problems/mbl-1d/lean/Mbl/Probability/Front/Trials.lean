module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Frequent successes on disjoint sets of variables

When the success probability on each set stays bounded below
conditionally on the variables outside that set, almost
surely all sufficiently late windows of length the square root of
their starting index contain successes. Additional tests with
summable failure probabilities can be imposed without independence.
-/

@[expose] public section
noncomputable section

open scoped Function
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

namespace Mbl.Probability.Front

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ι → MeasurableSpace Ω} {S : ℕ → Set ι} {A : ℕ → Set Ω} {p q : ℝ}

abbrev localSpace (σ : ι → MeasurableSpace Ω) (s : Set ι) :=
  ⨆ i ∈ s, σ i

omit mΩ in
lemma localSpace_mono {s t : Set ι} (h : s ⊆ t) : localSpace σ s ≤ localSpace σ t :=
  iSup₂_le fun i hi => le_iSup_of_le i (le_iSup_of_le (h hi) le_rfl)

lemma localSpace_le (hσ : ∀ i, σ i ≤ mΩ) (s : Set ι) : localSpace σ s ≤ mΩ :=
  iSup₂_le fun i _ => hσ i

omit mΩ in
lemma site_le_local {s : Set ι} {i : ι} (hi : i ∈ s) : σ i ≤ localSpace σ s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

/-- A lower bound after conditioning on events supported off the given set. -/
def LocalLower (σ : ι → MeasurableSpace Ω) (μ : Measure Ω) (s : Set ι) (E : Set Ω)
    (p : ℝ) : Prop :=
  ∀ B : Set Ω, MeasurableSet[localSpace σ sᶜ] B → p * μ.real B ≤ μ.real (E ∩ B)

namespace LocalLower

variable {s : Set ι} {E : Set Ω}

omit [IsProbabilityMeasure μ] in
theorem of_independent (hσ : ∀ i, σ i ≤ mΩ) (hi : iIndep σ μ)
    (hm : MeasurableSet[localSpace σ s] E) (hp : p ≤ μ.real E) : LocalLower σ μ s E p := by
  intro B hB
  have he := ((indep_iSup_of_disjoint hσ hi (disjoint_compl_right (a := s))).indepSet_of_measurableSet
    hm hB).measure_inter_eq_mul
  refine (mul_le_mul_of_nonneg_right hp measureReal_nonneg).trans_eq ?_
  simp only [measureReal_def, he, ENNReal.toReal_mul]

theorem prob (h : LocalLower σ μ s E p) : p ≤ μ.real E := by
  simpa using h Set.univ MeasurableSet.univ

omit [IsProbabilityMeasure μ] in
theorem mono (h : LocalLower σ μ s E p) (he : q ≤ p) : LocalLower σ μ s E q :=
  fun B hB => (mul_le_mul_of_nonneg_right he measureReal_nonneg).trans (h B hB)

theorem failure (h : LocalLower σ μ s E p) (he : MeasurableSet E)
    {B : Set Ω} (hB : MeasurableSet[localSpace σ sᶜ] B) :
    μ.real (Eᶜ ∩ B) ≤ (1-p) * μ.real B := by
  have hm := measureReal_inter_add_sdiff (μ := μ) (s := B) he
  rw [Set.inter_comm B E, Set.sdiff_eq, Set.inter_comm B Eᶜ] at hm
  linarith [h B hB]

theorem failures (hσ : ∀ i, σ i ≤ mΩ) (hd : Pairwise (Disjoint on S))
    (ha : ∀ m, MeasurableSet[localSpace σ (S m)] (A m))
    (t : Finset ℕ) (hp : ∀ m ∈ t, LocalLower σ μ (S m) (A m) p) :
    μ.real (⋂ m ∈ t, (A m)ᶜ) ≤ (1-p)^t.card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert n t hn ih =>
    have ht : MeasurableSet[localSpace σ (S n)ᶜ] (⋂ m ∈ t, (A m)ᶜ) := by
      apply t.measurableSet_biInter
      intro m hm
      have hsub : S m ⊆ (S n)ᶜ :=
        fun _ hx hy => Set.disjoint_left.mp (hd (show n ≠ m from fun h => hn (h.symm ▸ hm))) hy hx
      exact localSpace_mono hsub _ (ha m).compl
    have hh := hp n (mem_insert_self _ _)
    have h₁ := sub_nonneg.mpr (hh.prob.trans measureReal_le_one)
    rw [set_biInter_insert, card_insert_of_notMem hn, pow_succ']
    refine (hh.failure (localSpace_le hσ _ _ (ha n)) ht).trans ?_
    exact mul_le_mul_of_nonneg_left (ih (fun m hm => hp m (mem_insert_of_mem hm))) h₁

end LocalLower

lemma ae_eventually_avoid {F : ℕ → Set Ω} {g : ℕ → ℝ} (hg : Summable g)
    (hf : ∀ᶠ m in atTop, μ.real (F m) ≤ g m) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∉ F m := by
  have hs : Summable (fun m => μ.real (F m)) := by
    apply hg.of_norm_bounded_eventually_nat
    filter_upwards [hf] with m hm
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  apply ae_eventually_notMem
  simpa only [fun s => ofReal_measureReal (measure_ne_top μ s)] using hs.tsum_ofReal_ne_top

lemma ae_conditional_windows (hσ : ∀ i, σ i ≤ mΩ)
    (hd : Pairwise (Disjoint on S))
    (ha : ∀ m, MeasurableSet[localSpace σ (S m)] (A m))
    (hp : ∀ᶠ m in atTop, LocalLower σ μ (S m) (A m) p)
    {u : ℕ → ℕ} (hu : Summable (fun m => (1-p) ^ u m)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∃ n ∈ Ico m (m + u m), ω ∈ A n := by
  let F := fun m => ⋂ n ∈ Ico m (m + u m), (A n)ᶜ
  have hf : ∀ᶠ m in atTop, μ.real (F m) ≤ (1-p) ^ u m := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hp
    filter_upwards [eventually_ge_atTop N] with m hm
    unfold F
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using
      LocalLower.failures hσ hd ha (Ico m (m + u m)) (p := p)
        (fun n hn => hN n (hm.trans (mem_Ico.mp hn).1))
  filter_upwards [ae_eventually_avoid hu hf] with ω hω
  filter_upwards [hω] with m hm
  by_contra! h
  exact hm (Set.mem_iInter₂.mpr (fun n hn => h n hn))

def trialWidth (m : ℕ) := ⌈Real.sqrt (m : ℝ)⌉₊

lemma summable_window_failures (hq : 0 ≤ q) (hq' : q < 1) :
    Summable (fun m => q ^ trialWidth m) := by
  have ht : Tendsto trialWidth atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu := ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hq hq').comp ht).eventually_le_const
    (zero_lt_one : (0 : ℝ) < 1)
  apply (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).of_norm_bounded_eventually_nat
  filter_upwards [hu, eventually_gt_atTop (0 : ℕ)] with m hm hpos
  rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity), mul_comm]
  have h1 : (m : ℝ) ≤ (trialWidth m : ℝ)^2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg m)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _
  have h2 : (m : ℝ)^2 ≤ (trialWidth m : ℝ)^4 := calc
    _ ≤ ((trialWidth m : ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) h1 _
    _ = _ := by rw [← pow_mul]
  exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg hq _)).trans hm

theorem ae_frequent_conditional (hσ : ∀ i, σ i ≤ mΩ)
    (hd : Pairwise (Disjoint on S))
    (ha : ∀ m, MeasurableSet[localSpace σ (S m)] (A m))
    (hp : 0 < p) (h : ∀ᶠ m in atTop, LocalLower σ μ (S m) (A m) p) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∃ n ∈ Ico m (m + trialWidth m), ω ∈ A n := by
  obtain ⟨m,hm⟩ := h.exists
  have h1 := hm.prob.trans measureReal_le_one
  exact ae_conditional_windows hσ hd ha h
    (summable_window_failures (sub_nonneg.mpr h1) (sub_lt_self _ hp))


theorem ae_frequent_success (hσ : ∀ i, σ i ≤ mΩ) (hi : iIndep σ μ)
    (hd : Pairwise (Disjoint on S))
    (ha : ∀ m, MeasurableSet[localSpace σ (S m)] (A m))
    (hp : 0 < p) (h : ∀ᶠ m in atTop, p ≤ μ.real (A m)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∃ n ∈ Ico m (m + trialWidth m), ω ∈ A n := by
  apply ae_frequent_conditional hσ hd ha hp
  filter_upwards [h] with n hn
  exact LocalLower.of_independent hσ hi (ha n) hn

lemma trialWidth_step (m : ℕ) : trialWidth (m+1) ≤ trialWidth m + 1 := by
  have h₁ : (m : ℝ) ≤ (trialWidth m : ℝ)^2 :=
    (Real.sqrt_le_iff.mp (show Real.sqrt (m : ℝ) ≤ (trialWidth m : ℝ) from Nat.le_ceil _)).2
  rw [trialWidth, Nat.ceil_le, Real.sqrt_le_iff]
  push_cast
  exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) (trialWidth m)]⟩

lemma select_successes {P : ℕ → Prop}
    (h : ∀ᶠ m in atTop, ∃ n ∈ Ico m (m + trialWidth m), P n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, k (j+1) ≤ k j + trialWidth (k j) + 1) ∧
      (∀ j, P (k j)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hs (m : ℕ) : ∃ n, N ≤ m → m ≤ n ∧ n < m + trialWidth m ∧ P n := by
    by_cases hm : N ≤ m
    · obtain ⟨n,hn,hp⟩ := hN m hm
      exact ⟨n, fun _ => ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2, hp⟩⟩
    exact ⟨0,fun h' => (hm h').elim⟩
  choose f hf using hs
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f N) (fun _ n => f (n+1))
  have hk (j : ℕ) : N ≤ k j ∧ P (k j) := by
    induction j with
    | zero => exact ⟨(hf N le_rfl).1, (hf N le_rfl).2.2⟩
    | succ j ih =>
      have h₁ := ih.1.trans (Nat.le_succ _)
      exact ⟨h₁.trans (hf _ h₁).1, (hf _ h₁).2.2⟩
  refine ⟨k, strictMono_nat_of_lt_succ (fun j =>
    (hf (k j+1) ((hk j).1.trans (Nat.le_succ _))).1), ?_, fun j => (hk j).2⟩
  intro j
  change f (k j+1) ≤ _
  have hm := (hf (k j+1) ((hk j).1.trans (Nat.le_succ _))).2.1
  have hw := trialWidth_step (k j)
  omega

omit [IsProbabilityMeasure μ] in
/-- The extra conditions can depend on the entire sample and need
only hold eventually on successes. -/
theorem ae_select_successes {P : Ω → ℕ → Prop}
    (h : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∃ n ∈ Ico m (m + trialWidth m), ω ∈ A n)
    (hP : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∈ A m → P ω m) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, k (j+1) ≤ k j + trialWidth (k j) + 1) ∧
      (∀ j, P ω (k j)) := by
  filter_upwards [h, hP] with ω hω hp
  apply select_successes
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [hω, eventually_ge_atTop N] with m hm hm'
  obtain ⟨n,hn,ha⟩ := hm
  exact ⟨n,hn,hN _ (hm'.trans (mem_Ico.mp hn).1) ha⟩

end Mbl.Probability.Front
