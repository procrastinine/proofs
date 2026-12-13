module

public import Mbl.Memory.Runs

/-!
# All-time memory in randomly diluted Ising chains

A fixed field strength and a fixed dilution can give all-time memory
uniformly in the volume, even with unbounded runs of active sites. The
exceptional probability is the sum of a local spacing estimate and two
run probabilities. The two kinds of randomness may be correlated.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

open MeasureTheory Mbl.Probability
open scoped ENNReal

variable {I : Type*} [DecidableEq I] [Fintype I] {j : I}
    {D W : Bits I → ℝ} {V : I → ℝ}
    {S T U : Finset I} {M δ a ε : ℝ}

/-- A strictly supported conserved sign, uniform memory in operator norm
and normalized trace, and a bound for the infinite-time Cesàro limit. -/
def Permanent (D : Bits I → ℝ) (V : I → ℝ) (j : I) (U : Finset I) (ε : ℝ) : Prop :=
  (∃ R : Matrix (Bits I) (Bits I) ℂ, R.IsHermitian ∧ R * R = 1 ∧ trace R = 0 ∧
    Commute (hamiltonian D V) R ∧ Supported U R ∧ ‖siteZ j - R‖ ≤ ε) ∧
  (∀ t : ℝ, ‖orbit (hamiltonian D V) (siteZ j) t - siteZ j‖ ≤ ε ∧
    1 - corr (hamiltonian D V) (siteZ j) t ≤ ε ^ 2 / 2) ∧
  1 - plateau (hamiltonian_hermitian D V) (siteZ j) ≤ ε ^ 2 / 4

theorem Island.permanent (h : Island D V S T M δ a) (hj : j ∈ S) (htu : T ⊆ U)
    (ha : a < 1 / 2) (he : 2 * (a / (1 - a)) ≤ ε) : Permanent D V j U ε := by
  obtain ⟨R, hr, hrr, ht, hc, _, hs, hd⟩ := h.exact_sign hj ha
  obtain ⟨hm, hp⟩ := h.memory hj
  have hsq := pow_le_pow_left₀
    (mul_nonneg (by norm_num) (div_nonneg h.nonnegative (sub_nonneg.mpr h.contraction.le))) he 2
  exact ⟨⟨R, hr, hrr, ht, hc, Local.mono hs htu, hd.trans he⟩,
    fun t => ⟨(hm t).1.trans he, (hm t).2.trans (by linarith)⟩, hp.trans (by linarith)⟩

namespace Chain

variable {p : I → ℤ} {A : I → Prop} {n : ℕ} {γ : ℝ}

/-- A transverse field respects the given activity pattern in the specified
ball. No condition is imposed farther away. -/
def Allowed (p : I → ℤ) (j : I) (n : ℕ) (A : I → Prop) (γ : ℝ) (V : I → ℝ) : Prop :=
  ∀ i ∈ ball p j 1 n, |V i| ≤ γ ∧ (V i ≠ 0 → A i)

theorem Isolated.permanent (h : Isolated p A j (n + 1)) (hp : Function.Injective p)
    (hw : FiniteRange p 1 W) (x : I → ℝ)
    (hgap : Gap (energy W x) (ball p j 1 n) δ)
    (hv : Allowed p j (n + 1) A γ V) (hg : 0 ≤ γ)
    (hm : (2 * (n : ℝ) + 1) * γ ≤ M) (hδ : 0 < δ) (ha : 0 ≤ a) (ha' : a < 1 / 2)
    (hsmall : 2 * M ≤ a * δ) (he : 2 * (a / (1 - a)) ≤ ε) :
    Permanent (energy W x) V j (ball p j 1 (n + 1)) ε := by
  obtain ⟨S, T, hj, hst, hs, ht, hb, hf⟩ := h.regions
  have hn := nested p j 1 (Nat.le_succ n)
  have hmass := ball_mass (V := V) hp j 1 n (fun i hi => (hv i (hn hi)).1) hg
  rw [Nat.mul_one] at hmass
  have hi : Island (energy W x) V S T M δ a := by
    refine ⟨hst, (hw.neighborhood hb).energy hst x,
      fun i hit hne => hf i hit ((hv i (ht hit)).2 hne), hgap.restrict hs,
      ?_, hδ, ha, hsmall, by linarith⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
      (hmass.trans hm)
  exact hi.permanent hj ht ha' he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : Ω → I → Prop} {b : ℝ≥0∞} {x : Ω → I → ℝ} {Q : ℝ → ℝ≥0∞}

/-- The all-time memory event is uniform over choices of the weak active
transverse fields after observing the disorder. A run bound and conditional
longitudinal regularity suffice, even for dependent disorder. -/
theorem diluted_memory (hp : Function.Injective p) (hw : FiniteRange p 1 W)
    (hα : RunBound μ α b) (hx : Measurable x)
    (hμ : ∀ i ∈ ball p j 1 n, ConditionalBound (μ.map x) i Q)
    (hg : 0 ≤ γ) (hm : (2 * (n : ℝ) + 1) * γ ≤ M)
    (hδ : 0 < δ) (ha : 0 ≤ a) (ha' : a < 1 / 2)
    (hsmall : 2 * M ≤ a * δ) (he : 2 * (a / (1 - a)) ≤ ε) :
    μ {ω | ∃ V, Allowed p j (n + 1) (α ω) γ V ∧
      ¬ Permanent (energy W (x ω)) V j (ball p j 1 (n + 1)) ε} ≤
      2 * b ^ (n + 1) + (2 : ℝ≥0∞) ^ (4 * (n + 1)) * Q δ := by
  have : IsProbabilityMeasure (μ.map x) :=
    ⟨by rw [Measure.map_apply hx MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let E := {h | ¬ Gap (energy W h) (ball p j 1 n) δ}
  have hE : MeasurableSet E :=
    (ProductSystem.gap_measurable W spinValue (ball p j 1 n) δ).compl
  have hc : (ball p j 1 (n + 1)).card + (ball p j 1 n).card ≤ 4 * (n + 1) := by
    have h1 := ball_card hp j 1 (n + 1)
    have h2 := ball_card hp j 1 n
    omega
  have hgap : μ (x ⁻¹' E) ≤ (2 : ℝ≥0∞) ^ (4 * (n + 1)) * Q δ := by
    rw [← Measure.map_apply hx hE]
    exact (gap_failure_measure (hw j n) (nested p j 1 (Nat.le_succ _)) hμ hδ.le).trans
      (mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hc) _)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (hα.isolation_failure hp j (n + 1)) hgap))
  rintro ω ⟨V, hv, hf⟩
  by_cases hi : Isolated p (α ω) j (n + 1)
  · exact Or.inr (fun h => hf (hi.permanent hp hw (x ω) h hv hg hm hδ ha ha' hsmall he))
  · exact Or.inl hi

/-- Fixed-strength localization at a specified site of a diluted chain.
For any `n ≥ 2`, a transverse amplitude `2^(-9 n)` suffices for all times,
with a strictly local conserved spin within radius `n`. The probability
bound is uniform in the volume. If the conditional densities are bounded
and `b < 1`, the exceptional probability tends to zero with increasing
`n`, hence decreasing transverse strength. -/
theorem diluted_memory_density (hp : Function.Injective p) (hw : FiniteRange p 1 W)
    (hα : RunBound μ α b) (hx : Measurable x) {ρ : ℝ≥0∞}
    (hμ : ∀ i, ConditionalBound (μ.map x) i (fun s => ρ * ENNReal.ofReal s))
    (j : I) (hn : 2 ≤ n) :
    μ {ω | ∃ V, Allowed p j n (α ω) (dyadic (9 * n)) V ∧
      ¬ Permanent (energy W (x ω)) V j (ball p j 1 n) (4 * dyadic n)} ≤
        2 * b ^ n + ρ * ENNReal.ofReal (dyadic n) := by
  cases n with
  | zero => omega
  | succ k =>
    let n := k + 1
    let M := dyadic n * dyadic (5 * n) / 2
    have ha : dyadic n < 1 / 2 := by
      rw [dyadic, one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
      exact (show (2 : ℝ) < 2 ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hn)
    have hm : (2 * (k : ℝ) + 1) * dyadic (9 * n) ≤ M := by
      have hs := dyadic_small (show 1 ≤ n by omega) 1 5
      rw [one_mul] at hs
      refine (mul_le_mul_of_nonneg_right ?_ (dyadic_pos _).le).trans hs
      dsimp only [n]
      push_cast
      linarith
    have he : 2 * (dyadic n / (1 - dyadic n)) ≤ 4 * dyadic n := by
      have hd : dyadic n / (1 - dyadic n) ≤ 2 * dyadic n := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [dyadic_pos n]
      linarith
    exact (diluted_memory (j := j) hp hw hα hx (fun i _ => hμ i) (dyadic_pos _).le
      hm (dyadic_pos (5 * n)) (dyadic_pos n).le ha (by unfold M; linarith) he).trans_eq
      (congrArg (2 * b ^ n + ·) (dyadic_density ρ n))

end Chain

end Ising
end Mbl.Memory
