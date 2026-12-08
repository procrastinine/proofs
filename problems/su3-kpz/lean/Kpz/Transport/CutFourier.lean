import Kpz.Transport.TwoCuts
import Kpz.Transport.MomentsCurrentTails

/-!
# Fourier representation of the two-cut covariance and averaged cuts

The covariance `cutCov q t m` of the charges transferred through two bonds at distance `m` is the
`m`-th Fourier coefficient of `k ↦ 2(1-C(k,t))/D_k²` (`cutCov_fourier`).  Consequently the norm of
a sum of `L` consecutive translates of the integrated current is controlled by the supremum over
`k` of that function, which is the estimate
`‖L⁻¹ Σ_{r=1}^L 𝖲^r 𝒜‖² ≤ 2χ C_d t^{4/3} e^{C_dΦ(log t)}/L`
in the proof of thm:transfer-moments: `shifted_cut_sum_le`.
-/
noncomputable section
open Filter Set Real MeasureTheory Matrix Finset
open scoped Topology ENNReal InnerProductSpace
namespace Kpz.Transport

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The Fejér quotient `(1-cos nk)/(1-cos k)`. -/
def fejerQ (n : ℕ) (k : ℝ) : ℝ := (1 - cos (n * k)) / (1 - cos k)

lemma fejerQ_nonneg (n : ℕ) (k : ℝ) : 0 ≤ fejerQ n k :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (cos_le_one _))

lemma measurable_fejerQ (n : ℕ) : Measurable (fejerQ n) := by
  unfold fejerQ; fun_prop

theorem brillouin_cos_int (m : ℤ) : (∫ k : ℝ, cos (m * k) ∂brillouin) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  rw [if_neg hm]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [brillouin, integral_smul_measure, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_mul_left _ hm', integral_cos, mul_neg, sin_neg, Real.sin_int_mul_pi]
  simp

lemma integrable_cos_mul_cos (a b : ℝ) : Integrable (fun k : ℝ => cos (a * k) * cos (b * k)) brillouin := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun k => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)

theorem brillouin_cos_mul_cos (m j : ℤ) : (∫ k : ℝ, cos (m * k) * cos (j * k) ∂brillouin) =
    (if m = j then 1 / 2 else 0) + (if m = -j then 1 / 2 else 0) := by
  have he (k : ℝ) : cos (m * k) * cos (j * k) =
      (1 / 2) * cos (((m - j : ℤ) : ℝ) * k) + (1 / 2) * cos (((m + j : ℤ) : ℝ) * k) := by
    push_cast
    rw [show ((m : ℝ) - j) * k = m * k - j * k by ring, show ((m : ℝ) + j) * k = m * k + j * k by ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hi (a : ℤ) : Integrable (fun k : ℝ => (1 / 2) * cos ((a : ℝ) * k)) brillouin := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (by norm_num [abs_of_pos]) (abs_nonneg _) (abs_cos_le_one _)
  simp_rw [he]
  rw [integral_add (hi _) (hi _), integral_const_mul, integral_const_mul, brillouin_cos_int,
    brillouin_cos_int]
  have e₁ : (m - j = 0) ↔ m = j := sub_eq_zero
  have e₂ : (m + j = 0) ↔ m = -j := add_eq_zero_iff_eq_neg
  simp only [e₁, e₂, mul_ite, mul_one, mul_zero]

private lemma one_sub_cos_ne {k : ℝ} (hk : 0 < Dk k) : 1 - cos k ≠ 0 := by
  have hD := Dk_sq k
  nlinarith [sq_pos_of_pos hk]

lemma fejerQ_step (n : ℕ) {k : ℝ} (hk : 0 < Dk k) :
    fejerQ (n + 2) k = 2 * fejerQ (n + 1) k - fejerQ n k + 2 * cos (((n + 1 : ℕ) : ℝ) * k) := by
  have hden := one_sub_cos_ne hk
  dsimp [fejerQ]
  push_cast
  have ha := Real.cos_add ((n + 1) * k) k
  have hb := Real.cos_sub ((n + 1) * k) k
  rw [show ((n : ℝ) + 1) * k + k = (n + 2) * k by ring] at ha
  rw [show ((n : ℝ) + 1) * k - k = n * k by ring] at hb
  field_simp [hden]
  rw [mul_comm k ((n : ℝ) + 1)]
  linarith

/-- Fourier coefficients of the Fejér quotient: `∫ cos(mk) (1-cos nk)/(1-cos k) dk/2π = (n-|m|)⁺`. -/
theorem fejerQ_coeff (n : ℕ) (m : ℤ) :
    Integrable (fun k => cos (m * k) * fejerQ n k) brillouin ∧
      (∫ k, cos (m * k) * fejerQ n k ∂brillouin) = max ((n : ℝ) - |(m : ℝ)|) 0 := by
  have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hz : fejerQ 0 = fun _ => 0 := by funext k; simp [fejerQ]
  have h1 : fejerQ 1 =ᵐ[brillouin] fun _ => 1 := by
    filter_upwards [ae_brillouin_Dk] with k hk
    simp [fejerQ, one_sub_cos_ne hk]
  have hcos : Integrable (fun k : ℝ => cos (m * k)) brillouin := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun k => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [hz, mul_zero, integral_zero, Nat.cast_zero, zero_sub]
    exact ⟨integrable_zero _ _ _, (max_eq_right (by simp)).symm⟩
  | one =>
    have he : (fun k => cos (m * k) * fejerQ 1 k) =ᵐ[brillouin] fun k => cos (m * k) := by
      filter_upwards [h1] with k hk; rw [hk, mul_one]
    refine ⟨hcos.congr he.symm, ?_⟩
    rw [integral_congr_ae he, brillouin_cos_int, habs]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]
      have : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
      have h' : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast this
      rw [Nat.cast_one, max_eq_right (by linarith)]
  | more n h₀ h₁ =>
    have hs : (fun k => cos (m * k) * fejerQ (n + 2) k) =ᵐ[brillouin] fun k =>
        2 * (cos (m * k) * fejerQ (n + 1) k) - cos (m * k) * fejerQ n k +
          2 * (cos (m * k) * cos (((n + 1 : ℕ) : ℤ) * k)) := by
      filter_upwards [ae_brillouin_Dk] with k hk
      rw [fejerQ_step n hk]; push_cast; ring
    have hc := integrable_cos_mul_cos (m : ℝ) (((n + 1 : ℕ) : ℤ) : ℝ)
    have hi := ((h₁.1.const_mul 2).sub h₀.1).add (hc.const_mul 2)
    refine ⟨hi.congr hs.symm, ?_⟩
    rw [integral_congr_ae hs, integral_add (f := fun k => 2 * (cos (m * k) * fejerQ (n + 1) k) -
        cos (m * k) * fejerQ n k) ((h₁.1.const_mul 2).sub h₀.1) (hc.const_mul 2),
      integral_sub (h₁.1.const_mul 2) h₀.1, integral_const_mul, integral_const_mul,
      brillouin_cos_mul_cos, h₀.2, h₁.2, habs]
    have key : ((if m = ((n + 1 : ℕ) : ℤ) then (1 : ℝ) / 2 else 0) +
        (if m = -((n + 1 : ℕ) : ℤ) then (1 : ℝ) / 2 else 0)) =
        if m.natAbs = n + 1 then 1 / 2 else 0 := by
      by_cases ha : m = ((n + 1 : ℕ) : ℤ)
      · have hb : ¬ m = -((n + 1 : ℕ) : ℤ) := by omega
        rw [if_pos ha, if_neg hb, if_pos (by omega), add_zero]
      · by_cases hb : m = -((n + 1 : ℕ) : ℤ)
        · rw [if_neg ha, if_pos hb, if_pos (by omega), zero_add]
        · rw [if_neg ha, if_neg hb, if_neg (by omega), add_zero]
    rw [key]
    rcases lt_trichotomy m.natAbs (n + 1) with h | h | h
    · have h' : (m.natAbs : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp h
      rw [if_neg (by omega), max_eq_left (by push_cast; linarith), max_eq_left (by linarith),
        max_eq_left (by push_cast; linarith)]
      push_cast; ring
    · have h' : (m.natAbs : ℝ) = n + 1 := by exact_mod_cast h
      rw [if_pos h, h', max_eq_left (by push_cast; linarith), max_eq_right (by linarith),
        max_eq_left (by push_cast; linarith)]
      push_cast; ring
    · have h' : (n : ℝ) + 2 ≤ (m.natAbs : ℝ) := by exact_mod_cast h
      rw [if_neg (by omega), max_eq_right (by push_cast; linarith), max_eq_right (by linarith),
        max_eq_right (by push_cast; linarith)]
      ring

/-- The spectral density of the cut covariances, `2(1-C(k,t))/D_k²`. -/
def cutDensity (q : Matrix (Fin d) (Fin d) ℂ) (t k : ℝ) : ℝ := 2 * (1 - chargeCos q k t) / (Dk k) ^ 2

/-- The covariance of the transfers through two bonds at distance `m` is the `m`-th Fourier
coefficient of `2(1-C(k,t))/D_k²`. -/
theorem cutCov_fourier (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (m : ℤ) :
    (∫ k, cos (m * k) * cutDensity q t k ∂brillouin) = cutCov q t m := by
  obtain ⟨c, -, hX⟩ := exists_concrete_chain hd
  obtain ⟨X, -, -, hct⟩ := hX q hH h0 ht
  let f (x : ℤ) (k : ℝ) := ct q t x * (cos (m * k) * fejerQ x.natAbs k)
  have hi (x : ℤ) : Integrable (f x) brillouin := (fejerQ_coeff x.natAbs m).1.const_mul _
  have he (k : ℝ) : cos (m * k) * cutDensity q t k = ∑' x : ℤ, f x k := by
    have hC : chargeCos q k t = Ckt X k t := by simp only [Ckt, chargeCos, hct]
    rw [cutDensity, hC, Dk_sq, show 2 - 2 * cos k = 2 * (1 - cos k) by ring,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), one_sub_Ckt, ← tsum_div_const, ← tsum_mul_left]
    congr 1; funext x; dsimp [f]
    rw [hct, fejerQ, Nat.cast_natAbs, Int.cast_abs]
    have hx : cos (|(x : ℝ)| * k) = cos (k * x) := by
      rcases abs_cases (x : ℝ) with ⟨hx, _⟩ | ⟨hx, _⟩
      · rw [hx, mul_comm]
      · rw [hx, neg_mul, cos_neg, mul_comm]
    rw [hx]; ring
  have hn (x : ℤ) : (∫ k, ‖f x k‖ ∂brillouin) ≤ |ct q t x| * |(x : ℝ)| := by
    have h0' := fejerQ_coeff x.natAbs 0
    simp only [Int.cast_zero, zero_mul, cos_zero, one_mul, abs_zero, sub_zero] at h0'
    calc (∫ k, ‖f x k‖ ∂brillouin) ≤ ∫ k, |ct q t x| * fejerQ x.natAbs k ∂brillouin := by
          apply integral_mono (hi x).norm (h0'.1.const_mul _)
          intro k
          simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerQ_nonneg _ _)]
          have := abs_cos_le_one ((m : ℝ) * k)
          have h2 := mul_nonneg (abs_nonneg (ct q t x)) (fejerQ_nonneg x.natAbs k)
          nlinarith [abs_nonneg (cos ((m : ℝ) * k)), abs_nonneg (ct q t x), fejerQ_nonneg x.natAbs k]
      _ = |ct q t x| * |(x : ℝ)| := by
          rw [integral_const_mul, h0'.2, max_eq_left (Nat.cast_nonneg _), Nat.cast_natAbs, Int.cast_abs]
  have hs : Summable fun x : ℤ => ∫ k, ‖f x k‖ ∂brillouin := by
    apply Summable.of_nonneg_of_le (fun x => integral_nonneg fun k => norm_nonneg _) hn
    have h := summable_ct X t 1 (by norm_num)
    simp only [hct, pow_one] at h
    simpa [mul_comm] using h
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs, cut_covariance_formula hH h0 ht]
  congr 1; funext x; dsimp only [f]
  rw [integral_const_mul, (fejerQ_coeff x.natAbs m).2, Nat.cast_natAbs, Int.cast_abs, mul_comm]

lemma cutDensity_nonneg (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t k : ℝ) :
    0 ≤ cutDensity q t k := by
  obtain ⟨c, -, hX⟩ := exists_concrete_chain hd
  obtain ⟨X, -, -, hct⟩ := hX q hH h0 ht
  have hC : chargeCos q k t = Ckt X k t := by simp only [Ckt, chargeCos, hct]
  rw [cutDensity, hC]
  exact div_nonneg (mul_nonneg (by norm_num) (one_sub_Ckt_nonneg X k t)) (sq_nonneg _)

lemma measurable_cutDensity (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    Measurable (cutDensity q t) := by
  obtain ⟨c, -, hX⟩ := exists_concrete_chain hd
  obtain ⟨X, -, -, hct⟩ := hX q hH h0 ht
  have hC : (fun k => chargeCos q k t) = fun k => Ckt X k t := by
    funext k; simp only [Ckt, chargeCos, hct]
  have hm : Measurable fun k => chargeCos q k t := hC ▸ (continuous_Ckt X t).measurable
  have hD : Measurable Dk := by unfold Dk; fun_prop
  unfold cutDensity
  exact ((measurable_const.sub hm).const_mul 2).div (hD.pow_const 2)

/-- The Dirichlet square `|Σ_{x<L} e^{ikx}|²` as a double cosine sum. -/
lemma dirichlet_square (L : ℕ) (k : ℝ) :
    (∑ x ∈ range L, ∑ y ∈ range L, cos ((((y : ℤ) + 1 - ((x : ℤ) + 1) : ℤ) : ℝ) * k)) =
      (∑ x ∈ range L, cos (x * k)) ^ 2 + (∑ x ∈ range L, sin (x * k)) ^ 2 := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  push_cast
  rw [show ((y : ℝ) + 1 - ((x : ℝ) + 1)) * k = y * k - x * k by ring, Real.cos_sub]
  ring

/-- **Averaged cuts** (proof of thm:transfer-moments).  There is `C ≥ 0`, depending only on `d`, such that for
every admissible charge, every `t ≥ e` and every `L`,
`‖Σ_{r=1}^L 𝖲^r N_t‖² ≤ L · χ · 2C t^{4/3} e^{CΦ(log t)}`, where `N_t = ∫_0^t U_u j_0 du`. -/
theorem shifted_cut_sum_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ t : ℝ, exp 1 ≤ t → ∀ L : ℕ,
      ‖∑ x ∈ range L, Sh ((x : ℤ) + 1) (Nt q t)‖ ^ 2 ≤
        L * (chi q * (2 * C * t ^ ((4 : ℝ) / 3) * exp (C * Phi (log t)))) := by
  obtain ⟨C, hC, T⟩ := Kpz.Main.current_inverse_endpoint hd
  refine ⟨C, hC, fun q hH h0 ht t hte L => ?_⟩
  have hχ := chi_pos hH h0
  have ht0 : 0 < t := (exp_pos 1).trans_le hte
  set M := 2 * C * t ^ ((4 : ℝ) / 3) * exp (C * Phi (log t)) with hM
  have hM0 : 0 ≤ M := by positivity
  let F := cutDensity q t
  have hFm : Measurable F := measurable_cutDensity hd hH h0 ht t
  have hF0 (k : ℝ) : 0 ≤ F k := cutDensity_nonneg hd hH h0 ht t k
  have hFM : ∀ᵐ k ∂brillouin, F k ≤ M := by
    filter_upwards [ae_brillouin_Dk] with k hk
    have h := (T q hH h0 ht k).2 t hte
    change 2 * (1 - chargeCos q k t) / (Dk k) ^ 2 ≤ M
    rw [div_le_iff₀ (sq_pos_of_pos hk), hM]
    nlinarith
  have hFi : Integrable F brillouin := by
    apply (integrable_const M).mono' hFm.aestronglyMeasurable
    filter_upwards [hFM] with k hk
    rwa [Real.norm_of_nonneg (hF0 k)]
  let P (k : ℝ) := ∑ x ∈ range L, ∑ y ∈ range L, cos ((((y : ℤ) + 1 - ((x : ℤ) + 1) : ℤ) : ℝ) * k)
  have hP0 (k : ℝ) : 0 ≤ P k := by
    change 0 ≤ ∑ x ∈ range L, ∑ y ∈ range L, cos ((((y : ℤ) + 1 - ((x : ℤ) + 1) : ℤ) : ℝ) * k)
    rw [dirichlet_square]; positivity
  have hcosi (a : ℤ) : Integrable (fun k : ℝ => cos ((a : ℝ) * k)) brillouin := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun k => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  have hcosF (a : ℤ) : Integrable (fun k : ℝ => cos ((a : ℝ) * k) * F k) brillouin := by
    apply (hFi.norm).mono' ((by fun_prop : Measurable fun k : ℝ => cos ((a : ℝ) * k)).mul hFm).aestronglyMeasurable
    exact ae_of_all _ fun k => by
      change ‖cos ((a : ℝ) * k) * F k‖ ≤ ‖F k‖
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  have hPint : (∫ k, P k ∂brillouin) = L := by
    change (∫ k, ∑ x ∈ range L, ∑ y ∈ range L, cos ((((y : ℤ) + 1 - ((x : ℤ) + 1) : ℤ) : ℝ) * k) ∂brillouin) = L
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hcosi _)]
    simp_rw [integral_finsetSum _ (fun y _ => hcosi _), brillouin_cos_int]
    have hdiag (x y : ℕ) : ((y : ℤ) + 1 - ((x : ℤ) + 1) = 0) ↔ x = y := by omega
    simp only [hdiag, Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_range.mp hx))]
    simp
  have hPi : Integrable P brillouin :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hcosi _
  have hPF : (∫ k, P k * F k ∂brillouin) ≤ L * M := by
    calc (∫ k, P k * F k ∂brillouin) ≤ ∫ k, P k * M ∂brillouin := by
          apply integral_mono_ae _ (hPi.mul_const M)
          · filter_upwards [hFM] with k hk
            exact mul_le_mul_of_nonneg_left hk (hP0 k)
          · have : (fun k => P k * F k) = fun k => ∑ x ∈ range L, ∑ y ∈ range L,
                cos ((((y : ℤ) + 1 - ((x : ℤ) + 1) : ℤ) : ℝ) * k) * F k := by
              funext k; simp only [P, Finset.sum_mul]
            rw [this]
            exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hcosF _
      _ = L * M := by rw [integral_mul_const, hPint]
  have hsum : ‖∑ x ∈ range L, Sh ((x : ℤ) + 1) (Nt q t)‖ ^ 2 =
      chi q * ∑ x ∈ range L, ∑ y ∈ range L, cutCov q t ((y : ℤ) + 1 - ((x : ℤ) + 1)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (⟪_, _⟫_ℂ).re = _
    rw [sum_inner, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [inner_sum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [inner_Sh, Sh_add, cutCov, show -((y : ℤ) + 1) + ((x : ℤ) + 1) = -((y : ℤ) + 1 - ((x : ℤ) + 1)) by ring,
      ← inner_Sh]
    field_simp
  rw [hsum]
  have hcov : (∑ x ∈ range L, ∑ y ∈ range L, cutCov q t ((y : ℤ) + 1 - ((x : ℤ) + 1))) =
      ∫ k, P k * F k ∂brillouin := by
    have : (fun k => P k * F k) = fun k => ∑ x ∈ range L, ∑ y ∈ range L,
        cos ((((y : ℤ) + 1 - ((x : ℤ) + 1) : ℤ) : ℝ) * k) * F k := by
      funext k; simp only [P, Finset.sum_mul]
    rw [this, integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hcosF _)]
    apply Finset.sum_congr rfl; intro x _
    rw [integral_finsetSum _ (fun y _ => hcosF _)]
    apply Finset.sum_congr rfl; intro y _
    exact (cutCov_fourier hd hH h0 ht t _).symm
  rw [hcov]
  calc chi q * ∫ k, P k * F k ∂brillouin ≤ chi q * (L * M) := mul_le_mul_of_nonneg_left hPF hχ.le
    _ = L * (chi q * M) := by ring

end Kpz.Transport
