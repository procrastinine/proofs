module

public import Mbl.Counting.PowerCosts
public import Mbl.Counting.PowerDecayTransfer
public import Mbl.Counting.PowerDecaySchmidt

/-!
# Uniform power bounds on the line and on a finite interval

Both the Hilbert space and the evolution may vary with the parameter.
The constants in the conclusion are common to the entire family. At
the finite cut the comparison of the measured laws is required only
over a square whose side is proportional to the length of the interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.PowerDecay

open MeasureTheory Filter Real Mbl.Limits ScaleDecay PowerDrop EnergySchmidt Matrix
open scoped Matrix.Norms.L2Operator

private theorem dyadic {T : ℝ} (ht : 1 ≤ T) :
    ∃ n : ℕ, T ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ 2*T := by
  have hp : 0 < T := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  let n := ⌈log T / log 2⌉₊
  refine ⟨n,?_,?_⟩
  · rw [← log_le_log_iff hp (by positivity),log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_mul (by norm_num) hp.ne']
    have hn : (n:ℝ) ≤ log T / log 2 + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (log_nonneg ht) hl.le)).le
    refine (mul_le_mul_of_nonneg_right hn hl.le).trans_eq ?_
    rw [add_mul, div_mul_cancel₀ _ hl.ne',one_mul,add_comm]

section Family

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    {U : ∀ i, ℝ → Dynamics (E i)} {x : ∀ i, E i} {ν : ι → ℝ → Measure ℝ}
    [∀ i t, IsProbabilityMeasure (ν i t)] {h : ι → ℕ → ℝ}
    {A C D F H : ℝ} {n₀ : ℕ}

/-- The constants are independent of the index i. Bounds are obtained
simultaneously for all positive real times and all transfer radii. -/
theorem all_times (ha : 1 ≤ A) (hA : A < 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ = 1)
    (hc : ∀ i t a, (charFun (ν i t) a).re = (U i a).autocorrelation (x i) t)
    (hh : ∀ i n, 0 ≤ h i n) (hstart : ∀ i, h i n₀ / 2^n₀ ≤ H)
    (hg : ∀ i n, n₀ ≤ n → h i (n+1) ≤ A*h i n +
      D*2^n * weight (U i) (x i) (2^n) + F/2^n)
    (ht : PowerCosts.Comparison (fun i n => weight (U i) (x i) (2^n)) h n₀ C) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ K : ℝ, 0 < K ∧ ∀ i T, 0 < T →
      weight (U i) (x i) T ≤ K * T^(-c) ∧ ∀ R : ℝ,
        Escape.sampledReal (ν i) T R ≤ (1+R^2) * (K * T^(-c)) := by
  have hm (i : ι) := measurable_correlation (hc i)
  have hb (i : ι) (n : ℕ) := weight_bounds (hx i) (hm i) (t := 2^n) (by positivity)
  have hd (i : ι) (n : ℕ) (_ : n₀ ≤ n) :
      weight (U i) (x i) (2^(n+1)) ≤ weight (U i) (x i) (2^n) := by
    rw [pow_succ']
    exact PowerDrop.mono (hx i) (hm i) (by positivity)
  obtain ⟨c,hc₀,hc₁,K,hK,hk⟩ := PowerCosts.uniform ha hA hC hD hF hH hb hd hh hstart hg ht
  refine ⟨c,hc₀,hc₁,max 1 (2*K),by positivity,fun i T hT => ?_⟩
  have hw : weight (U i) (x i) T ≤ max 1 (2*K) * T^(-c) := by
    rcases le_total 1 T with ht'|ht'
    · obtain ⟨n,hn,hn'⟩ := dyadic ht'
      refine (longer (hx i) (hc i) hT hn hn').trans ?_
      refine (mul_le_mul_of_nonneg_left (hk i n) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul (le_max_right _ _)
        (rpow_le_rpow_of_nonpos hT hn (neg_nonpos.mpr hc₀.le)) (by positivity) (by positivity)
    · refine (weight_bounds (hx i) (hm i) hT).2.trans (one_le_mul_of_one_le_of_one_le
        (le_max_left _ _) ?_)
      simpa only [one_rpow] using rpow_le_rpow_of_nonpos hT ht' (neg_nonpos.mpr hc₀.le)
  exact ⟨hw,fun R => (line (hx i) (hc i) hT R).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))⟩

end Family

section Patch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : ℝ → Dynamics E} {x : E} {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]
    {B K F c L d : ℝ}
    (hx : ‖x‖ = 1)
    (hc : ∀ t a, (charFun (ν t) a).re = (U a).autocorrelation x t)
    (hw : ∀ T : ℝ, 0 < T → weight U x T ≤ K * T^(-c))
    (hF : 0 ≤ F) (hc₁ : c ≤ 1) (hd : 0 < d) (hL : 1 ≤ L)

include hx hc hw hF hc₁ hd hL

/-- Any interval with a comparison error of order L⁻² inherits the
power bound, including its full exponent for the transfer probabilities. -/
theorem patch_power (X : QuasimodeBox)
    (hp : Close X ν (d*L) (F/L^2)) (R : ℝ) :
    X.p (d*L) R ≤ (1+R^2) * ((K*d^(-c) + F + 2/d) * L^(-c)) := by
  have hl := zero_lt_one.trans_le hL
  have ht := mul_pos hd hl
  refine (patch hx hc X ht (by positivity) hp R).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hr : 1 / L ≤ L^(-c) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hL (by linarith)
  have hf : F/L^2 ≤ F*L^(-c) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((one_div_le_one_div_of_le hl (by nlinarith)).trans hr) hF
  have he : 2 * exp (-(d*L)) ≤ 2/d*L^(-c) := by
    have hb : exp (-(d*L)) ≤ 1/(d*L) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le ht (by linarith [add_one_le_exp (d*L)])
    refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [show (2:ℝ) * (1/(d*L)) = 2/d * (1/L) by field_simp]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hd' := hw _ ht
  rw [mul_rpow hd.le hl.le] at hd'
  linarith only [hf,he,hd']

/-- The mean largest squared Schmidt weight is small at the same cut.
Mean residuals are measured against arbitrary real energy labels. -/
theorem patch_schmidt (hK : 0 ≤ K) (hc₀ : 0 ≤ c) (X : Box B)
    (hp : Close X.toQuasimodeBox ν (d*L) (F/L^2))
    {V : Matrix (X.L × X.R) (X.L × X.R) ℂ}
    (hv : V ∈ unitary (Matrix (X.L × X.R) (X.L × X.R) ℂ))
    (e : X.L × X.R → ℝ) :
    meanWeight V ≤ (√(10*(K*d^(-c) + F + 2/d)) + 2*B) * L^(-(c/4)) +
      (d/4 + 2)*L*meanResidual X.H V e := by
  have ht := mul_pos hd (zero_lt_one.trans_le hL)
  refine (at_scale (A := K*d^(-c) + F + 2/d) (by positivity) hc₀ ht hL X
    (fun R _ => patch_power hx hc hw hF hc₁ hd hL _ hp R) hv e).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ?_))
  · linarith
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => Mbl.Probability.Packet.size_nonneg _) (by positivity)

end Patch

end Mbl.Counting.PowerDecay
