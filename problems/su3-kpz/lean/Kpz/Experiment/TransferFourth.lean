import Kpz.Experiment.TransferTail
import Kpz.LaxChain.FreqMoments

/-!
# The fourth moment of the transferred charge

Last step of the upper bound in thm:transfer-moments (i): for a nonzero traceless
Hermitian `q` there is `C` with `E J(t)⁴ ≤ C t^{4/3} e^{CΦ(log t)}` for all `t ≥ e`
(`transferLaw_fourth_sharp`).

The manuscript integrates the tail bound `P(|J| > u) ≤ 4(2+t)^{-5} + K_t u^{-4}`
(`u₀ ≤ u ≤ U`) and the exponential tail (`u ≥ U`) against `4u³ du`.  Here the same two bounds are
summed over the dyadic shells `2ⁿu₀ < |J| ≤ 2^{n+1}u₀` (`fourth_moment_of_dyadic_tails`), with
`L = 4ⁿ` cuts in the `n`-th shell; this replaces the integral `∫ 4u³ P(|J| > u) du` by a finite
sum and gives the same bound up to the values of the constants.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Topology ENNReal
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows
open Kpz.Lax Kpz.Transport

lemma pow_four_le_exp_half {y : ℝ} (hy : 0 ≤ y) : y ^ 4 ≤ 384 * Real.exp (y / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := y / 2) (by positivity) 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  have e : (y / 2) ^ 4 / 24 = y ^ 4 / 384 := by ring
  rw [e] at h
  linarith

lemma dyadic_pointwise {u0 : ℝ} (hu0 : 0 < u0) (n1 : ℕ) (x : ℝ) (hx : |x| ≤ 2 ^ n1 * u0) :
    x ^ 4 ≤ u0 ^ 4 + ∑ n ∈ range n1,
      Set.indicator {y : ℝ | 2 ^ n * u0 < |y|} (fun _ => (2 ^ (n + 1) * u0) ^ 4) x := by
  induction n1 with
  | zero =>
    rw [pow_zero, one_mul] at hx
    rw [Finset.range_zero, Finset.sum_empty, add_zero, ← Even.pow_abs (by decide : Even 4) x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 4
  | succ n ih =>
    rw [sum_range_succ]
    have hs : 0 ≤ ∑ n' ∈ range n, Set.indicator {y : ℝ | 2 ^ n' * u0 < |y|}
        (fun _ => (2 ^ (n' + 1) * u0) ^ 4) x :=
      Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) x
    by_cases h : |x| ≤ 2 ^ n * u0
    · have h1 := ih h
      have hnn : 0 ≤ Set.indicator {y : ℝ | 2 ^ n * u0 < |y|}
          (fun _ => (2 ^ (n + 1) * u0) ^ 4) x :=
        Set.indicator_nonneg (fun _ _ => by positivity) x
      linarith
    · rw [not_le] at h
      rw [Set.indicator_of_mem (show x ∈ {y : ℝ | 2 ^ n * u0 < |y|} from h)]
      have h2 : x ^ 4 ≤ (2 ^ (n + 1) * u0) ^ 4 := by
        rw [← Even.pow_abs (by decide : Even 4) x]
        exact pow_le_pow_left₀ (abs_nonneg x) hx 4
      linarith [pow_pos hu0 4]

/-- A fourth-moment bound from tail bounds on dyadic shells and exponential moments: if
`ν(|x| > 2ⁿu₀) ≤ a + κ/16ⁿ` for `n < n₁`, then
`∫ x⁴ dν ≤ u₀⁴ + 16u₀⁴ Σ_{n<n₁} 16ⁿ(a + κ/16ⁿ) + 384 e^{-2^{n₁}u₀/2} ∫ (eˣ + e⁻ˣ) dν`. -/
theorem fourth_moment_of_dyadic_tails (ν : Measure ℝ) [IsProbabilityMeasure ν] {u0 a κ E : ℝ}
    (hu0 : 0 < u0) (n1 : ℕ)
    (htail : ∀ n < n1, ν.real {y : ℝ | 2 ^ n * u0 < |y|} ≤ a + κ / 16 ^ n)
    (hp : Integrable (fun x : ℝ => Real.exp x) ν) (hm : Integrable (fun x : ℝ => Real.exp (-x)) ν)
    (hE : ∫ x, Real.exp x ∂ν + ∫ x, Real.exp (-x) ∂ν ≤ E) :
    Integrable (fun x : ℝ => x ^ 4) ν ∧
      ∫ x, x ^ 4 ∂ν ≤ u0 ^ 4 + 16 * u0 ^ 4 * ∑ n ∈ range n1, 16 ^ n * (a + κ / 16 ^ n) +
        384 * Real.exp (-(2 ^ n1 * u0 / 2)) * E := by
  set S : ℕ → Set ℝ := fun n => {y : ℝ | 2 ^ n * u0 < |y|} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_lt measurable_const continuous_abs.measurable
  set c : ℕ → ℝ := fun n => (2 ^ (n + 1) * u0) ^ 4 with hc
  set T : ℝ := 384 * Real.exp (-(2 ^ n1 * u0 / 2)) with hT
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hT0 : 0 ≤ T := by positivity
  have hind0 : ∀ n x, 0 ≤ (S n).indicator (fun _ => c n) x := fun n x =>
    Set.indicator_nonneg (fun _ _ => hc0 n) x
  have hpt : ∀ x : ℝ, x ^ 4 ≤ u0 ^ 4 + ∑ n ∈ range n1, (S n).indicator (fun _ => c n) x +
      T * (Real.exp x + Real.exp (-x)) := by
    intro x
    have hexp : 0 ≤ T * (Real.exp x + Real.exp (-x)) := by positivity
    have hsum : 0 ≤ ∑ n ∈ range n1, (S n).indicator (fun _ => c n) x :=
      Finset.sum_nonneg fun n _ => hind0 n x
    by_cases hx : |x| ≤ 2 ^ n1 * u0
    · have h1 := dyadic_pointwise hu0 n1 x hx
      linarith
    · rw [not_le] at hx
      have h1 : x ^ 4 ≤ 384 * Real.exp (|x| / 2) := by
        rw [← Even.pow_abs (by decide : Even 4) x]
        exact pow_four_le_exp_half (abs_nonneg x)
      have h3 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [Real.exp_pos (-x)]
        · rw [h]; linarith [Real.exp_pos x]
      have h2 : Real.exp (|x| / 2) ≤
          Real.exp (-(2 ^ n1 * u0 / 2)) * (Real.exp x + Real.exp (-x)) := by
        calc Real.exp (|x| / 2) ≤ Real.exp (-(2 ^ n1 * u0 / 2) + |x|) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (-(2 ^ n1 * u0 / 2)) * Real.exp |x| := Real.exp_add _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      have h4 : x ^ 4 ≤ T * (Real.exp x + Real.exp (-x)) := by
        calc x ^ 4 ≤ 384 * Real.exp (|x| / 2) := h1
          _ ≤ 384 * (Real.exp (-(2 ^ n1 * u0 / 2)) * (Real.exp x + Real.exp (-x))) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = _ := by rw [hT]; ring
      linarith [pow_pos hu0 4]
  have i1 : Integrable (fun _ : ℝ => u0 ^ 4) ν := integrable_const _
  have i2' : ∀ n ∈ range n1, Integrable (fun x : ℝ => (S n).indicator (fun _ => c n) x) ν :=
    fun n _ => (integrable_const (c n)).indicator (hSm n)
  have i2 : Integrable (fun x : ℝ => ∑ n ∈ range n1, (S n).indicator (fun _ => c n) x) ν :=
    integrable_finsetSum _ i2'
  have i3 : Integrable (fun x : ℝ => T * (Real.exp x + Real.exp (-x))) ν := (hp.add hm).const_mul T
  have i12 : Integrable (fun x : ℝ => u0 ^ 4 + ∑ n ∈ range n1, (S n).indicator (fun _ => c n) x) ν :=
    i1.add i2
  have hBi : Integrable (fun x : ℝ => u0 ^ 4 + ∑ n ∈ range n1, (S n).indicator (fun _ => c n) x +
      T * (Real.exp x + Real.exp (-x))) ν := i12.add i3
  refine ⟨hBi.mono' (measurable_id.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun x => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  · have hint : ∫ x, (u0 ^ 4 + ∑ n ∈ range n1, (S n).indicator (fun _ => c n) x +
        T * (Real.exp x + Real.exp (-x))) ∂ν =
        u0 ^ 4 + ∑ n ∈ range n1, ν.real (S n) * c n +
          T * (∫ x, Real.exp x ∂ν + ∫ x, Real.exp (-x) ∂ν) := by
      rw [integral_add i12 i3, integral_add i1 i2, integral_const, integral_finsetSum _ i2',
        integral_const_mul, integral_add hp hm]
      simp only [integral_indicator_const _ (hSm _), smul_eq_mul, probReal_univ, one_mul]
    have hsum : ∑ n ∈ range n1, ν.real (S n) * c n ≤
        16 * u0 ^ 4 * ∑ n ∈ range n1, 16 ^ n * (a + κ / 16 ^ n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have h := htail n (Finset.mem_range.1 hn)
      have h2 : ((2 : ℝ) ^ (n + 1)) ^ 4 = 16 * 16 ^ n := by
        rw [← pow_mul, mul_comm, pow_mul, pow_succ]
        norm_num
        ring
      have hcn : c n = 16 * u0 ^ 4 * 16 ^ n := by
        simp only [hc]
        rw [mul_pow, h2]
        ring
      rw [hcn]
      calc ν.real (S n) * (16 * u0 ^ 4 * 16 ^ n)
          ≤ (a + κ / 16 ^ n) * (16 * u0 ^ 4 * 16 ^ n) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
    have hTE := mul_le_mul_of_nonneg_left hE hT0
    calc ∫ x, x ^ 4 ∂ν ≤ ∫ x, (u0 ^ 4 + ∑ n ∈ range n1, (S n).indicator (fun _ => c n) x +
          T * (Real.exp x + Real.exp (-x))) ∂ν :=
          integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hBi (ae_of_all _ hpt)
      _ = _ := hint
      _ ≤ _ := by linarith

lemma geom16_le (m : ℕ) : ∑ n ∈ range m, (16 : ℝ) ^ n ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 16) m]

/-- `ℓ⁴ ≤ 645120 e^{Φ(ℓ)}`, used to absorb powers of `log t` into `e^{Φ(log t)}` (proof of thm:transfer-moments). -/
lemma pow_four_le_exp_Phi {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ℓ ^ 4 ≤ 645120 * Real.exp (Phi ℓ) := by
  have h := Real.pow_div_factorial_le_exp (Phi ℓ) (Phi_nonneg ℓ) 8
  have h8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [h8] at h
  have h2 := Phi_sq_ge hℓ
  have h3 : (ℓ / 2) ^ 4 ≤ (Phi ℓ ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have e : (Phi ℓ ^ 2) ^ 4 = Phi ℓ ^ 8 := by ring
  have e' : (ℓ / 2) ^ 4 = ℓ ^ 4 / 16 := by ring
  rw [e, e'] at h3
  rw [div_le_iff₀ (by norm_num)] at h
  linarith

/-- The tail bound on the `n`-th dyadic shell, with `L = 4ⁿ` cuts (proof of thm:transfer-moments). -/
lemma shell_tail (ν : Measure ℝ) {M K A lam a κ u0 : ℝ} (hM : 0 < M) (hlam0 : 0 ≤ lam)
    (hu0 : u0 = 13 * M * (1 + lam)) (ha : a = 4 * Real.exp (-(5 * lam)))
    (hκ : κ = K * A / u0 ^ 2)
    (htail : ∀ L : ℕ, 0 < L → ∀ u : ℝ, 0 < u → ν.real {x : ℝ | u < |x|} ≤
      4 * Real.exp (-(u ^ 2 / (32 * M ^ 2 * L))) + K * A / (L * u ^ 2)) (n : ℕ) :
    ν.real {y : ℝ | 2 ^ n * u0 < |y|} ≤ a + κ / 16 ^ n := by
  have hu0p : 0 < u0 := by rw [hu0]; positivity
  have h := htail (4 ^ n) (by positivity) (2 ^ n * u0) (by positivity)
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : (((4 ^ n : ℕ)) : ℝ) = (2 ^ n) ^ 2 := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h16 : (16 : ℝ) ^ n = (2 ^ n) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4] at h
  refine h.trans (add_le_add ?_ (le_of_eq ?_))
  · rw [ha]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_le_neg_iff]
    have e : (2 ^ n * u0) ^ 2 / (32 * M ^ 2 * (2 ^ n) ^ 2) = 169 * (1 + lam) ^ 2 / 32 := by
      rw [hu0]; field_simp; ring
    rw [e]
    nlinarith
  · rw [hκ, h16]
    field_simp

/-- The number of dyadic shells: `2^{n+1} u₀ ≥ 2Bt`, `2^{n+1} ≤ 2c(2+t)` and
`n + 1 ≤ (2 + 2 log c)(1 + log(2+t))` (proof of thm:transfer-moments, the choice of `U`). -/
lemma exists_cutoff {M B c t lam : ℝ} (hM : 0 < M) (hB0 : 0 ≤ B) (hc : c = 1 + B / M)
    (ht0 : 0 < t) (hlam : lam = Real.log (2 + t)) :
    ∃ n : ℕ, 2 * B * t ≤ 2 ^ (n + 1) * (13 * M * (1 + lam)) ∧
      (2 : ℝ) ^ (n + 1) ≤ 2 * c * (2 + t) ∧
      ((n + 1 : ℕ) : ℝ) ≤ (2 + 2 * Real.log c) * (1 + lam) := by
  have hc1 : 1 ≤ c := by
    have : 0 ≤ B / M := by positivity
    linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact Real.log_nonneg (by linarith)
  have hx1 : 1 ≤ c * (2 + t) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ c * (2 + t) := mul_le_mul hc1 (by linarith) zero_le_one (by linarith)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
  have hcM : c * M = M + B := by rw [hc]; field_simp
  refine ⟨n, ?_, ?_, ?_⟩
  · have h13 : 13 * M ≤ 13 * M * (1 + lam) := by nlinarith [mul_nonneg hM.le hlam0]
    have h1 : c * (2 + t) * (13 * M) ≤ 2 ^ (n + 1) * (13 * M * (1 + lam)) := by
      calc c * (2 + t) * (13 * M) ≤ 2 ^ (n + 1) * (13 * M) :=
            mul_le_mul_of_nonneg_right hn2.le (by positivity)
        _ ≤ 2 ^ (n + 1) * (13 * M * (1 + lam)) := mul_le_mul_of_nonneg_left h13 (by positivity)
    have e : c * (2 + t) * (13 * M) = 13 * (M + B) * (2 + t) := by rw [← hcM]; ring
    rw [e] at h1
    nlinarith [mul_nonneg hM.le ht0.le, mul_nonneg hB0 ht0.le]
  · rw [pow_succ]; linarith
  · have hlog : (n : ℝ) * Real.log 2 ≤ Real.log c + lam := by
      rw [← Real.log_pow, hlam, ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hn1
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) ≤ 2 * Real.log c + 2 * lam := by
      have h2 := mul_nonneg hn0 (sub_nonneg.mpr hl2)
      linarith
    have h3 := mul_nonneg hlc hlam0
    push_cast
    linarith [show (2 + 2 * Real.log c) * (1 + lam) =
      2 + 2 * lam + 2 * Real.log c + 2 * (Real.log c * lam) by ring]

lemma shell_sum_le {a κ : ℝ} (ha0 : 0 ≤ a) (m : ℕ) :
    ∑ n ∈ range m, (16 : ℝ) ^ n * (a + κ / 16 ^ n) ≤ a * 16 ^ m + κ * (m : ℝ) := by
  have h1 : ∀ n ∈ range m, (16 : ℝ) ^ n * (a + κ / 16 ^ n) = a * 16 ^ n + κ :=
    fun n _ => by field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (geom16_le m) ha0, mul_comm κ (m : ℝ)]

lemma first_shell_term {c t lam u0 : ℝ} {m : ℕ} (ht0 : 0 < t)
    (hlam : lam = Real.log (2 + t)) (hU2 : (2 : ℝ) ^ m ≤ 2 * c * (2 + t)) :
    u0 ^ 4 * (4 * Real.exp (-(5 * lam)) * 16 ^ m) ≤ 64 * c ^ 4 * u0 ^ 4 := by
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact Real.log_nonneg (by linarith)
  have h16 : (16 : ℝ) ^ m = (2 ^ m) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hpw : ((2 : ℝ) ^ m) ^ 4 ≤ (2 * c * (2 + t)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hU2 4
  have hexp : (2 + t) ^ 4 * Real.exp (-(5 * lam)) ≤ 1 := by
    have h1 : (2 + t) ^ 4 = Real.exp (4 * lam) := by
      rw [hlam, show (4 : ℝ) * Real.log (2 + t) = ((4 : ℕ) : ℝ) * Real.log (2 + t) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h1, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [h16]
  calc u0 ^ 4 * (4 * Real.exp (-(5 * lam)) * (2 ^ m) ^ 4)
      ≤ u0 ^ 4 * (4 * Real.exp (-(5 * lam)) * (2 * c * (2 + t)) ^ 4) := by gcongr
    _ = 64 * c ^ 4 * u0 ^ 4 * ((2 + t) ^ 4 * Real.exp (-(5 * lam))) := by ring
    _ ≤ 64 * c ^ 4 * u0 ^ 4 * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- **Fourth moment from the two tail bounds** (proof of thm:transfer-moments).  If a probability measure on `ℝ`
satisfies `ν(|x| > u) ≤ 4 exp(-u²/(32M²L)) + KA/(Lu²)` for all integers `L ≥ 1` and `u > 0`, and
`∫ e^{±x} dν ≤ e^{tB}`, then `∫ x⁴ dν ≤ D (1 + log(2+t))⁴ A` with an explicit `D = D(M, K, B)`. -/
theorem fourth_moment_of_tail_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] {M K B A t : ℝ}
    (hM : 0 < M) (hK : 0 ≤ K) (hB0 : 0 ≤ B) (hA1 : 1 ≤ A) (ht0 : 0 < t)
    (htail : ∀ L : ℕ, 0 < L → ∀ u : ℝ, 0 < u → ν.real {x : ℝ | u < |x|} ≤
      4 * Real.exp (-(u ^ 2 / (32 * M ^ 2 * L))) + K * A / (L * u ^ 2))
    (hp : Integrable (fun x : ℝ => Real.exp x) ν) (hm : Integrable (fun x : ℝ => Real.exp (-x)) ν)
    (hpb : ∫ x, Real.exp x ∂ν ≤ Real.exp (t * B)) (hmb : ∫ x, Real.exp (-x) ∂ν ≤ Real.exp (t * B)) :
    Integrable (fun x : ℝ => x ^ 4) ν ∧
      ∫ x, x ^ 4 ∂ν ≤ (169 ^ 2 * M ^ 4 * (1 + 1024 * (1 + B / M) ^ 4) +
        16 * 169 * M ^ 2 * K * (2 + 2 * Real.log (1 + B / M)) + 768) *
          ((1 + Real.log (2 + t)) ^ 4 * A) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + B / M := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.log (2 + t) := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u0 : ℝ, u0 = 13 * M * (1 + lam) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 * Real.exp (-(5 * lam)) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K * A / u0 ^ 2 := ⟨_, rfl⟩
  rw [← hc, ← hlam]
  have hc1 : 1 ≤ c := by
    have : 0 ≤ B / M := by positivity
    linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact Real.log_nonneg (by linarith)
  have hu0p : 0 < u0 := by rw [hu0]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨n, hU1, hU2, hn1le⟩ := exists_cutoff hM hB0 hc ht0 hlam
  rw [← hu0] at hU1
  obtain ⟨hi4, hb4⟩ := fourth_moment_of_dyadic_tails ν hu0p (n + 1)
    (fun n _ => shell_tail ν hM hlam0 hu0 ha hκ htail n) hp hm
    (E := 2 * Real.exp (t * B)) (by linarith)
  refine ⟨hi4, hb4.trans ?_⟩
  have hs1 := shell_sum_le (κ := κ) ha0 (n + 1)
  have hs2 : u0 ^ 4 * (a * 16 ^ (n + 1)) ≤ 64 * c ^ 4 * u0 ^ 4 := by
    rw [ha]; exact first_shell_term ht0 hlam hU2
  have hs3 : 384 * Real.exp (-(2 ^ (n + 1) * u0 / 2)) * (2 * Real.exp (t * B)) ≤ 768 := by
    have h1 : Real.exp (-(2 ^ (n + 1) * u0 / 2)) * Real.exp (t * B) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    calc 384 * Real.exp (-(2 ^ (n + 1) * u0 / 2)) * (2 * Real.exp (t * B))
        = 768 * (Real.exp (-(2 ^ (n + 1) * u0 / 2)) * Real.exp (t * B)) := by ring
      _ ≤ 768 * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 768 := by ring
  have hu04 : u0 ^ 4 = 169 ^ 2 * M ^ 4 * (1 + lam) ^ 4 := by rw [hu0]; ring
  have hκu : u0 ^ 4 * κ = 169 * M ^ 2 * (1 + lam) ^ 2 * K * A := by
    rw [hκ, hu0]; field_simp; ring
  have hP1 : 1 ≤ 1 + lam := by linarith
  have hP4 : 1 ≤ (1 + lam) ^ 4 := one_le_pow₀ hP1
  have hPA : 1 ≤ (1 + lam) ^ 4 * A := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hP4 hA1 zero_le_one (by positivity)
  have t1 : u0 ^ 4 + 16 * (64 * c ^ 4 * u0 ^ 4) ≤
      169 ^ 2 * M ^ 4 * (1 + 1024 * c ^ 4) * ((1 + lam) ^ 4 * A) := by
    have e : u0 ^ 4 + 16 * (64 * c ^ 4 * u0 ^ 4) =
        169 ^ 2 * M ^ 4 * (1 + 1024 * c ^ 4) * (1 + lam) ^ 4 := by rw [hu04]; ring
    rw [e]
    have : 169 ^ 2 * M ^ 4 * (1 + 1024 * c ^ 4) * (1 + lam) ^ 4 * 1 ≤
        169 ^ 2 * M ^ 4 * (1 + 1024 * c ^ 4) * (1 + lam) ^ 4 * A :=
      mul_le_mul_of_nonneg_left hA1 (by positivity)
    linarith
  have t2 : 16 * (u0 ^ 4 * κ) * ((n + 1 : ℕ) : ℝ) ≤
      16 * 169 * M ^ 2 * K * (2 + 2 * Real.log c) * ((1 + lam) ^ 4 * A) := by
    rw [hκu]
    have h1 : 16 * (169 * M ^ 2 * (1 + lam) ^ 2 * K * A) * ((n + 1 : ℕ) : ℝ) ≤
        16 * (169 * M ^ 2 * (1 + lam) ^ 2 * K * A) * ((2 + 2 * Real.log c) * (1 + lam)) :=
      mul_le_mul_of_nonneg_left hn1le (by positivity)
    have e : 16 * (169 * M ^ 2 * (1 + lam) ^ 2 * K * A) * ((2 + 2 * Real.log c) * (1 + lam)) =
        16 * 169 * M ^ 2 * K * (2 + 2 * Real.log c) * A * (1 + lam) ^ 3 := by ring
    have h2 : (1 + lam) ^ 3 ≤ (1 + lam) ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
    have h3 : 16 * 169 * M ^ 2 * K * (2 + 2 * Real.log c) * A * (1 + lam) ^ 3 ≤
        16 * 169 * M ^ 2 * K * (2 + 2 * Real.log c) * A * (1 + lam) ^ 4 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hsum : 16 * u0 ^ 4 * ∑ m ∈ range (n + 1), (16 : ℝ) ^ m * (a + κ / 16 ^ m) ≤
      16 * (64 * c ^ 4 * u0 ^ 4) + 16 * (u0 ^ 4 * κ) * ((n + 1 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ 16 * u0 ^ 4)
    have e : 16 * u0 ^ 4 * (a * 16 ^ (n + 1) + κ * ((n + 1 : ℕ) : ℝ)) =
        16 * (u0 ^ 4 * (a * 16 ^ (n + 1))) + 16 * (u0 ^ 4 * κ) * ((n + 1 : ℕ) : ℝ) := by ring
    linarith
  have t3 : (768 : ℝ) ≤ 768 * ((1 + lam) ^ 4 * A) := by linarith
  linarith

variable {d : ℕ} [NeZero d]

/-- A nonzero traceless matrix has size at least two. -/
lemma two_le_of_traceless {q : Matrix (Fin d) (Fin d) ℂ} (h0 : q ≠ 0) (htr : trace q = 0) :
    2 ≤ d := by
  by_contra h
  have hd1 : d = 1 := by have := NeZero.pos d; omega
  subst hd1
  apply h0
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hi, hj]
  simpa [Matrix.trace] using htr

open scoped Matrix.Norms.L2Operator in
/-- **thm:transfer-moments (i), fourth moment** (from its proof).  For the
permutation chain and a nonzero traceless Hermitian `q` there is `C > 0` (depending on `d` and
`q`) such that the transfer `J(t)` on the infinite chain satisfies
`E J(t)⁴ ≤ C t^{4/3} e^{CΦ(log t)}` for all `t ≥ e`. -/
theorem transferLaw_fourth_sharp {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 ≤ t), Real.exp 1 ≤ t →
      Integrable (fun x : ℝ => x ^ 4) (transferLaw hH h0 htr t ht : Measure ℝ) ∧
        ∫ x, x ^ 4 ∂(transferLaw hH h0 htr t ht : Measure ℝ) ≤
          C * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  have hd := two_le_of_traceless h0 htr
  obtain ⟨C0, hC0, hT⟩ := transferLaw_tail hd
  obtain ⟨M, K, hM, hK, htail⟩ := hT q hH h0 htr
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * ‖q‖ * Real.exp (2 * ‖q‖) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hc1 : 1 ≤ 1 + B / M := by
    have : 0 ≤ B / M := by positivity
    linarith
  have hlc : 0 ≤ Real.log (1 + B / M) := Real.log_nonneg hc1
  obtain ⟨D0, hD0def⟩ : ∃ D0 : ℝ, D0 = 169 ^ 2 * M ^ 4 * (1 + 1024 * (1 + B / M) ^ 4) +
      16 * 169 * M ^ 2 * K * (2 + 2 * Real.log (1 + B / M)) + 768 := ⟨_, rfl⟩
  have hD00 : 0 ≤ D0 := by rw [hD0def]; positivity
  refine ⟨max (D0 * 52254720) (C0 + 1), lt_max_of_lt_right (by linarith), fun t ht hte => ?_⟩
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le hte
  have ht2 : 2.7 < t := by have := Real.exp_one_gt_d9; linarith
  have hℓ1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 hte
  have hlam0 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hlam2 : Real.log (2 + t) ≤ 2 * Real.log t := by
    have h1 : 2 + t ≤ t ^ 2 := by nlinarith
    calc Real.log (2 + t) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) h1
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have hΦ0 : 0 ≤ Phi (Real.log t) := Phi_nonneg _
  have ht43 : 0 ≤ t ^ ((4 : ℝ) / 3) := by positivity
  have hA1 : 1 ≤ t ^ ((4 : ℝ) / 3) * Real.exp (C0 * Phi (Real.log t)) := by
    have h1 : 1 ≤ t ^ ((4 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : 1 ≤ Real.exp (C0 * Phi (Real.log t)) := Real.one_le_exp (mul_nonneg hC0 hΦ0)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h1 h2 zero_le_one ht43
  obtain ⟨hp', hpb⟩ := transferLaw_exp_le hH h0 htr t ht 1
  obtain ⟨hm', hmb⟩ := transferLaw_exp_le hH h0 htr t ht (-1)
  simp only [one_mul, abs_one, mul_one, abs_of_nonneg ht] at hp' hpb
  simp only [neg_mul, one_mul, abs_neg, abs_one, mul_one, abs_of_nonneg ht] at hm' hmb
  rw [← hB] at hpb hmb
  obtain ⟨hi4, hb4⟩ := fourth_moment_of_tail_bounds (transferLaw hH h0 htr t ht : Measure ℝ)
    hM hK hB0 hA1 ht0 (htail t ht hte) hp' hm' hpb hmb
  refine ⟨hi4, hb4.trans ?_⟩
  rw [← hD0def]
  have hPhi : (1 + Real.log (2 + t)) ^ 4 ≤ 52254720 * Real.exp (Phi (Real.log t)) := by
    have h3 : 1 + Real.log (2 + t) ≤ 3 * Real.log t := by linarith
    have h4 : (1 + Real.log (2 + t)) ^ 4 ≤ (3 * Real.log t) ^ 4 :=
      pow_le_pow_left₀ (by linarith) h3 4
    have h5 := pow_four_le_exp_Phi (ℓ := Real.log t) (by linarith)
    have e : (3 * Real.log t) ^ 4 = 81 * Real.log t ^ 4 := by ring
    linarith
  have h1 : (1 + Real.log (2 + t)) ^ 4 * (t ^ ((4 : ℝ) / 3) * Real.exp (C0 * Phi (Real.log t))) ≤
      52254720 * Real.exp (Phi (Real.log t)) *
        (t ^ ((4 : ℝ) / 3) * Real.exp (C0 * Phi (Real.log t))) :=
    mul_le_mul_of_nonneg_right hPhi (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 hD00
  have e : D0 * (52254720 * Real.exp (Phi (Real.log t)) *
      (t ^ ((4 : ℝ) / 3) * Real.exp (C0 * Phi (Real.log t)))) =
      D0 * 52254720 * t ^ ((4 : ℝ) / 3) * Real.exp ((C0 + 1) * Phi (Real.log t)) := by
    rw [show (C0 + 1) * Phi (Real.log t) = Phi (Real.log t) + C0 * Phi (Real.log t) by ring,
      Real.exp_add]
    ring
  have h3 : Real.exp ((C0 + 1) * Phi (Real.log t)) ≤
      Real.exp (max (D0 * 52254720) (C0 + 1) * Phi (Real.log t)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ0)
  have hD0' : 0 ≤ D0 * 52254720 := by positivity
  calc D0 * ((1 + Real.log (2 + t)) ^ 4 * (t ^ ((4 : ℝ) / 3) * Real.exp (C0 * Phi (Real.log t))))
      ≤ D0 * 52254720 * t ^ ((4 : ℝ) / 3) * Real.exp ((C0 + 1) * Phi (Real.log t)) := by
        rw [← e]; exact h2
    _ ≤ max (D0 * 52254720) (C0 + 1) * t ^ ((4 : ℝ) / 3) *
          Real.exp (max (D0 * 52254720) (C0 + 1) * Phi (Real.log t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) ht43) h3 (Real.exp_pos _).le
          (mul_nonneg (hD0'.trans (le_max_left _ _)) ht43)

end Kpz.Experiment
