module

public import Mbl.Probability.Front.Patterns
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting successful trials on disjoint sets of fields

To obtain an exponential lower-tail estimate it suffices to bound the
probability of failure on each specified subcollection. This follows
in particular from a lower bound on each trial conditional on the
fields outside its support. We then sum the estimates over boxes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.RarePattern

open MeasureTheory ProbabilityTheory Finset Filter Real Mbl.Probability.Front
open scoped Function
open Classical in
/-- The indices of successful trials in a finite set. -/
def hits {ι Ω : Type*} (A : ι → Set Ω) (t : Finset ι) (ω : Ω) :=
  t.filter fun i => ω ∈ A i

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ι → Set Ω} {t : Finset ι} {p q : ℝ}

omit mΩ in
@[simp]
theorem mem_hits {i : ι} {ω : Ω} : i ∈ hits A t ω ↔ i ∈ t ∧ ω ∈ A i := by
  classical
  exact mem_filter

omit mΩ in
private theorem expansion (A : ι → Set Ω) (t : Finset ι) (ω : Ω) :
    (2:ℝ)^t.card * (1/2:ℝ)^(hits A t ω).card =
      ∑ s ∈ t.powerset, (⋂ i ∈ s, (A i)ᶜ).indicator (1 : Ω → ℝ) ω := by
  classical
  let f (i : ι) : ℝ := if ω ∈ (A i)ᶜ then 1 else 0
  trans ∏ i ∈ t, (1 + f i)
  · unfold hits
    rw [← prod_const, ← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : ω ∈ A i <;> norm_num [f,hi]
  · rw [prod_one_add]
    refine sum_congr rfl fun s _ => ?_
    simp only [f,prod_boole,Set.indicator,Set.mem_iInter,Pi.one_apply]

/-- A Chernoff bound requiring only the estimates on simultaneous
failures. In particular no independence hypothesis is needed if those
estimates follow from conditional probabilities. -/
theorem lower_tail (ha : ∀ i ∈ t, MeasurableSet (A i)) (hp : p ≤ 1)
    (hf : ∀ s : Finset ι, s ⊆ t → μ.real (⋂ i ∈ s, (A i)ᶜ) ≤ (1-p)^s.card) (q : ℝ) :
    μ.real {ω | ((hits A t ω).card : ℝ) ≤ q} ≤ exp (q - t.card*p/2) := by
  let Y (s : Finset ι) := (⋂ i ∈ s, (A i)ᶜ).indicator (1 : Ω → ℝ)
  let Z (ω : Ω) := ∑ s ∈ t.powerset, Y s ω
  have hm (s) (hs : s ∈ t.powerset) : MeasurableSet (⋂ i ∈ s, (A i)ᶜ) :=
    s.measurableSet_biInter fun i hi => (ha i (mem_powerset.mp hs hi)).compl
  have hi (s) (hs : s ∈ t.powerset) : Integrable (Y s) μ :=
    (integrable_const (1:ℝ)).indicator (hm s hs)
  have hz (ω) : Z ω = 2^t.card * (1/2:ℝ)^(hits A t ω).card :=
    (expansion A t ω).symm
  have hn : 0 ≤ᵐ[μ] Z := Eventually.of_forall fun ω => by
    change 0 ≤ Z ω
    rw [hz]
    positivity
  have hu : (∫ ω, Z ω ∂μ) ≤ (1+(1-p))^t.card := by
    unfold Z
    rw [integral_finsetSum _ hi,← prod_const,prod_one_add]
    refine sum_le_sum fun s hs => ?_
    unfold Y
    rw [integral_indicator_one (hm s hs),prod_const]
    exact hf s (mem_powerset.mp hs)
  let z := (2:ℝ)^t.card * exp (-q)
  have hsub : {ω | ((hits A t ω).card : ℝ) ≤ q} ⊆ {ω | z ≤ Z ω} := by
    intro ω hω
    change z ≤ Z ω
    rw [hz]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
    refine (exp_le_exp.mpr (neg_le_neg (show ((hits A t ω).card : ℝ) ≤ q from hω))).trans ?_
    rw [show -((hits A t ω).card : ℝ) = (hits A t ω).card * (-1:ℝ) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) he _
  refine (measureReal_mono hsub).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < z by unfold z; positivity)
  refine (mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) z).trans (hu.trans ?_)
  have he : 1+(1-p) ≤ 2 * exp (-p/2) := by linarith [add_one_le_exp (-p/2)]
  refine (pow_le_pow_left₀ (by linarith) he t.card).trans_eq ?_
  unfold z
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add]
  ring_nf

/-- Local conditional probabilities supply the simultaneous failure
bounds for every subcollection of disjoint trials. -/
theorem conditional_tail {σ : ι → MeasurableSpace Ω} {S : ℕ → Set ι}
    {E : ℕ → Set Ω} {u : Finset ℕ}
    (hσ : ∀ i, σ i ≤ mΩ) (hd : Pairwise (Disjoint on S))
    (ha : ∀ n, MeasurableSet[localSpace σ (S n)] (E n)) (hp : p ≤ 1)
    (hl : ∀ n ∈ u, LocalLower σ μ (S n) (E n) p) (q : ℝ) :
    μ.real {ω | ((hits E u ω).card : ℝ) ≤ q} ≤ exp (q - u.card*p/2) :=
  lower_tail (fun i _ => localSpace_le hσ _ _ (ha i)) hp
    (fun s hs => LocalLower.failures hσ hd ha s fun i hi => hl i (hs hi)) q

/-- Count successes in polynomially many tests at each size. Neither
independence of different tests nor independence of different sizes
is required. The thresholds can vary with the test. -/
theorem ae_counts {J : Type*} {boxes : ℕ → Finset J} {trials : ℕ → J → Finset ι}
    {E : ℕ → J → ι → Set Ω} {q : ℕ → J → ℝ} (d : ℕ)
    (hb : ∀ᶠ n in atTop, (boxes n).card ≤ n^d)
    (hf : ∀ᶠ n in atTop, ∀ b ∈ boxes n,
      μ.real {ω | ((hits (E n b) (trials n b) ω).card : ℝ) ≤ q n b} ≤
        exp (-((↑(d+2:ℕ):ℝ)*log n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ b ∈ boxes n,
      q n b < ((hits (E n b) (trials n b) ω).card : ℝ) := by
  let bad (n : ℕ) (b : J) := {ω | ((hits (E n b) (trials n b) ω).card : ℝ) ≤ q n b}
  let F (n : ℕ) := ⋃ b ∈ boxes n, bad n b
  have hh : ∀ᶠ n in atTop, μ.real (F n) ≤ 1 / (n:ℝ)^2 := by
    filter_upwards [hb,hf,eventually_gt_atTop (0:ℕ)] with n hn he hpos
    have hp : 0 < (n:ℝ) := by positivity
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum he).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (exp_pos _).le).trans_eq ?_
    rw [exp_neg,exp_nat_mul,exp_log hp,Nat.cast_pow,pow_add]
    field_simp
  filter_upwards [ae_eventually_avoid
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)) hh] with ω hω
  filter_upwards [hω] with n hn
  exact fun b hb => lt_of_not_ge fun h => hn (Set.mem_iUnion₂.mpr ⟨b,hb,h⟩)

/-- A convenient sufficient condition in terms of the expected number
of hits supplied by the common lower bound on the probability of a trial. -/
theorem ae_conditional_counts {J : Type*} {σ : ι → MeasurableSpace Ω}
    {boxes : ℕ → Finset J} {u : ℕ → J → Finset ℕ}
    {E : ℕ → J → ℕ → Set Ω} {S : ℕ → J → ℕ → Set ι} {p q : ℕ → J → ℝ}
    (hσ : ∀ i, σ i ≤ mΩ) (d : ℕ) (hb : ∀ᶠ n in atTop, (boxes n).card ≤ n^d)
    (hf : ∀ᶠ n in atTop, ∀ b ∈ boxes n,
      Pairwise (Disjoint on S n b) ∧
      (∀ m, MeasurableSet[localSpace σ (S n b m)] (E n b m)) ∧ p n b ≤ 1 ∧
      (∀ m ∈ u n b, LocalLower σ μ (S n b m) (E n b m) (p n b)) ∧
      q n b + (↑(d+2:ℕ):ℝ)*log n ≤ (u n b).card * p n b / 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ b ∈ boxes n,
      q n b < ((hits (E n b) (u n b) ω).card : ℝ) := by
  refine ae_counts d hb ?_
  filter_upwards [hf] with n hn
  intro b h
  obtain ⟨hd,ha,hp,hl,hc⟩ := hn b h
  exact (conditional_tail hσ hd ha hp hl (q n b)).trans (exp_le_exp.mpr (by linarith))

end Mbl.Counting.RarePattern
