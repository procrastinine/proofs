import Kpz.Experiment.CountingRate
import Kpz.Experiment.TransferTail
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.Liouville

/-!
# The transfer law on the infinite chain at a complex counting field

lem:twomeas-limit (iii) for the permutation chain along `Λ_N = [1-N, N]`, with
`z = iλ`; `J(t)` has the law `transferLaw`, the weak limit of the laws of `J_{Λ_N}(t)`.

* `transferLaw_exp_abs`: `E e^{s|J(t)|} < ∞` for every real `s`;
* `transferLaw_cexp`: `E e^{iλJ(t)} = τ(W_λ(t))` for every complex `λ`;
* `twomeas_moment_rate`: Cauchy's estimate on the circle `|λ| = η`,
  `|E J_Λ(t)^m - E J(t)^m| ≤ m! η^{-m} B` for every bound `B` of the rate of
  lem:twomeas-limit (ii) on the circle;
* `twomeas_moments`: eq:twomeas-moments with `C_LR = 1`, `v_LR = 32`;
* `twomeas_moment_tendsto`: all moments converge.
-/
noncomputable section
open Matrix Finset MeasureTheory Set Filter ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace Topology
namespace Kpz.Experiment

open Kpz.Rows
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- **lem:twomeas-limit (iii)**: `E e^{s|J(t)|} < ∞` for every real `s`. -/
theorem transferLaw_exp_abs (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {t : ℝ} (ht : 0 ≤ t)
    (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (s * |x|)) (transferLaw hH h0 htr t ht : Measure ℝ) := by
  have h1 := (transferLaw_exp_le hH h0 htr t ht s).1
  have h2 := (transferLaw_exp_le hH h0 htr t ht (-s)).1
  have h3 : Integrable (fun _ : ℝ => (1 : ℝ)) (transferLaw hH h0 htr t ht : Measure ℝ) :=
    integrable_const _
  refine ((h1.add h2).add h3).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have e1 := Real.exp_pos (s * x)
  have e2 := Real.exp_pos (-s * x)
  change Real.exp (s * |x|) ≤ Real.exp (s * x) + Real.exp (-s * x) + 1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith
  · rw [abs_of_nonpos hx, show s * -x = -s * x by ring]; linarith

/-- Every real exponential is integrable for the finite and the infinite transfer law. -/
lemma integrableExpSet_finite (hH : qᴴ = q) (N : ℕ) (t : ℝ) :
    integrableExpSet id (finiteTransferLaw hH N t) = univ :=
  eq_univ_of_forall fun _ => integrable_finiteTransferLaw hH t N _

lemma integrableExpSet_transferLaw (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {t : ℝ}
    (ht : 0 ≤ t) : integrableExpSet id (transferLaw hH h0 htr t ht : Measure ℝ) = univ :=
  eq_univ_of_forall fun s => (transferLaw_exp_le hH h0 htr t ht s).1

lemma integrable_cexp_transferLaw (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {t : ℝ}
    (ht : 0 ≤ t) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * x)) (transferLaw hH h0 htr t ht : Measure ℝ) := by
  have h := (transferLaw_exp_le hH h0 htr t ht z.re).1
  refine (integrable_norm_iff (by fun_prop)).mp (h.congr (ae_of_all _ fun x => ?_))
  simp [Complex.norm_exp]

/-- **lem:twomeas-limit (iii)**: `E e^{iλJ(t)} = τ(W_λ(t))` for every complex `λ`
(`z = iλ`). -/
theorem transferLaw_cexp (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {t : ℝ} (ht : 0 ≤ t)
    (z : ℂ) :
    ∫ x : ℝ, Complex.exp (z * x) ∂(transferLaw hH h0 htr t ht : Measure ℝ) = transferCF q z t := by
  have hw := finiteTransfer_tendsto hH h0 htr t ht
  set C := Real.exp (|t| * (2 * |2 * z.re| * ‖q‖ * Real.exp (2 * |2 * z.re| * ‖q‖))) with hC
  have hsq (x : ℝ) : ‖Complex.exp (z * x)‖ ^ 2 = Real.exp (2 * z.re * x) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1; simp; ring
  have key (f : ℝ → ℝ) (hf : Continuous f) (hle : ∀ x, |f x| ≤ ‖Complex.exp (z * x)‖) :
      Tendsto (fun n => ∫ x, f x ∂finiteTransferLaw hH n t) atTop
        (𝓝 (∫ x, f x ∂(transferLaw hH h0 htr t ht : Measure ℝ))) := by
    refine (weak_integral_of_square hw hf (fun n => integrable_finiteTransferLaw hH t n _)
      (C := C) fun n => ?_).2
    refine (integral_mono (integrable_finiteTransferLaw hH t n _)
      (integrable_finiteTransferLaw hH t n fun x => Real.exp (2 * z.re * x)) fun x => ?_).trans
      (finiteTransferLaw_exp_le hH n (2 * z.re) t)
    change f x ^ 2 ≤ Real.exp (2 * z.re * x)
    rw [← hsq, ← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle x) 2
  have hre := key (fun x => (Complex.exp (z * x)).re) (by fun_prop) fun x =>
    Complex.abs_re_le_norm _
  have him := key (fun x => (Complex.exp (z * x)).im) (by fun_prop) fun x =>
    Complex.abs_im_le_norm _
  have hsum : Tendsto (fun n => ∫ x : ℝ, Complex.exp (z * x) ∂finiteTransferLaw hH n t) atTop
      (𝓝 (∫ x : ℝ, Complex.exp (z * x) ∂(transferLaw hH h0 htr t ht : Measure ℝ))) := by
    have h := ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
    have e1 := integral_re_add_im (integrable_cexp_transferLaw hH h0 htr ht z)
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex] at e1
    have h' : Tendsto (fun n =>
        ((∫ x : ℝ, (Complex.exp (z * x)).re ∂finiteTransferLaw hH n t : ℝ) : ℂ) +
          ((∫ x : ℝ, (Complex.exp (z * x)).im ∂finiteTransferLaw hH n t : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 (∫ x : ℝ, Complex.exp (z * x) ∂(transferLaw hH h0 htr t ht : Measure ℝ))) := by
      rw [← e1]; exact h
    refine h'.congr fun n => ?_
    have hint : Integrable (fun x : ℝ => Complex.exp (z * x)) (finiteTransferLaw hH n t) := by
      refine (integrable_norm_iff (by fun_prop)).mp
        ((integrable_finiteTransferLaw hH t n fun x => Real.exp (z.re * x)).congr
          (ae_of_all _ fun x => ?_))
      simp [Complex.norm_exp]
    have e2 := integral_re_add_im hint
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex] at e2
    exact e2
  exact tendsto_nhds_unique hsum (finiteTransferLaw_cexp_tendsto hH z ht)

/-- The `m`-th derivative at `0` of `z ↦ E e^{zJ}` is the `m`-th moment. -/
lemma iteratedDeriv_complexMGF_zero {μ : Measure ℝ} (hμ : integrableExpSet id μ = univ) (m : ℕ) :
    iteratedDeriv m (complexMGF id μ) 0 = ((∫ x, x ^ m ∂μ : ℝ) : ℂ) := by
  rw [iteratedDeriv_complexMGF (by rw [hμ, interior_univ]; trivial)]
  simp only [id, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow]
  exact integral_ofReal

lemma differentiable_complexMGF {μ : Measure ℝ} (hμ : integrableExpSet id μ = univ) :
    Differentiable ℂ (complexMGF id μ) := fun z =>
  (hasDerivAt_complexMGF (by rw [hμ, interior_univ]; trivial)).differentiableAt

/-- **lem:twomeas-limit (iii), moment rate**: for `m ≥ 0`, `η > 0` and every bound `B`
of the rate of lem:twomeas-limit (ii) on the circle `|λ| = η`,
`|E J_Λ(t)^m - E J(t)^m| ≤ m! η^{-m} B`. -/
theorem twomeas_moment_rate (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ z : ℂ, ‖z‖ = η →
      2 * t * ‖cutC q z‖ * Real.exp ((32 + ‖cutC q z‖) * t - N) ≤ B) :
    |∫ x, x ^ m ∂finiteTransferLaw hH N t -
        ∫ x, x ^ m ∂(transferLaw hH h0 htr t ht : Measure ℝ)| ≤ m.factorial * B / η ^ m := by
  have hν := integrableExpSet_finite hH N t
  have hμ := integrableExpSet_transferLaw hH h0 htr ht
  have dν := differentiable_complexMGF hν
  have dμ := differentiable_complexMGF hμ
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) η,
      ‖(complexMGF id (finiteTransferLaw hH N t) -
        complexMGF id (transferLaw hH h0 htr t ht : Measure ℝ)) z‖ ≤ B := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have e : (complexMGF id (finiteTransferLaw hH N t) -
        complexMGF id (transferLaw hH h0 htr t ht : Measure ℝ)) z =
        ∫ j : ℝ, Complex.exp (z * j) ∂finiteTransferLaw hH N t - transferCF q z t := by
      rw [← transferLaw_cexp hH h0 htr ht z]; rfl
    rw [e]
    exact (twomeas_rate hH hN z ht).trans (hB z hz)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hη
    (dν.sub dμ).diffContOnCl hsphere
  rw [iteratedDeriv_sub (dν.contDiff.contDiffAt) (dμ.contDiff.contDiffAt),
    iteratedDeriv_complexMGF_zero hν, iteratedDeriv_complexMGF_zero hμ, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hcauchy
  exact hcauchy

/-- The rate of lem:twomeas-limit (ii) on the circle `|λ| = [2e‖q‖(1+t)]^{-1}` (eq:twomeas-moments). -/
lemma rate_on_circle (hH : qᴴ = q) (h0 : q ≠ 0) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (z : ℂ)
    (hz : ‖z‖ = (2 * Real.exp 1 * ‖q‖ * (1 + t))⁻¹) :
    2 * t * ‖cutC q z‖ * Real.exp ((32 + ‖cutC q z‖) * t - N) ≤
      2 * Real.exp 1 * Real.exp (32 * t - N) := by
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr h0
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ht1 : 0 < 1 + t := by linarith
  have hprod : 2 * ‖z‖ * ‖q‖ = (Real.exp 1 * (1 + t))⁻¹ := by
    rw [hz]; field_simp
  have hsmall : 2 * ‖z‖ * ‖q‖ ≤ 1 := by
    rw [hprod]
    refine inv_le_one_of_one_le₀ ?_
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hre : 2 * |z.re| * ‖q‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z)
      zero_le_two) hq.le).trans hsmall
  have hΔ : ‖cutC q z‖ ≤ (1 + t)⁻¹ := by
    refine (norm_cutC_le hH z).trans ?_
    calc 2 * ‖z‖ * ‖q‖ * Real.exp (2 * |z.re| * ‖q‖)
        ≤ (Real.exp 1 * (1 + t))⁻¹ * Real.exp 1 := by
          rw [← hprod]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
      _ = (1 + t)⁻¹ := by field_simp
  have hΔ0 : 0 ≤ ‖cutC q z‖ := norm_nonneg _
  have htΔ : t * ‖cutC q z‖ ≤ 1 := by
    calc t * ‖cutC q z‖ ≤ t * (1 + t)⁻¹ := mul_le_mul_of_nonneg_left hΔ ht
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one ht1]; linarith
  have hexp : Real.exp ((32 + ‖cutC q z‖) * t - N) ≤ Real.exp 1 * Real.exp (32 * t - N) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc 2 * t * ‖cutC q z‖ * Real.exp ((32 + ‖cutC q z‖) * t - N)
      = 2 * (t * ‖cutC q z‖) * Real.exp ((32 + ‖cutC q z‖) * t - N) := by ring
    _ ≤ 2 * 1 * (Real.exp 1 * Real.exp (32 * t - N)) :=
        mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by norm_num)
    _ = _ := by ring

/-- **eq:twomeas-moments** for the permutation chain on `Λ_N = [1-N, N]`:
`|E J_Λ(t)^m - E J(t)^m| ≤ 2e · m! (2e‖q‖(1+t))^m e^{32t - N}`
(`C_LR = 1`, `v_LR = 32`, `‖h‖ = 1`, `ℓ(Λ_N) = N`). -/
theorem twomeas_moments (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    |∫ x, x ^ m ∂finiteTransferLaw hH N t -
        ∫ x, x ^ m ∂(transferLaw hH h0 htr t ht : Measure ℝ)| ≤
      2 * Real.exp 1 * m.factorial * (2 * Real.exp 1 * ‖q‖ * (1 + t)) ^ m *
        Real.exp (32 * t - N) := by
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr h0
  have hη : 0 < (2 * Real.exp 1 * ‖q‖ * (1 + t))⁻¹ := by positivity
  have h := twomeas_moment_rate hH h0 htr hN ht m hη fun z hz => rate_on_circle hH h0 ht N z hz
  refine h.trans (le_of_eq ?_)
  rw [inv_pow, div_inv_eq_mul]; ring

/-- **lem:twomeas-limit (iii)**: every moment of `J(t)` is finite. -/
theorem integrable_pow_transferLaw (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {t : ℝ}
    (ht : 0 ≤ t) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (transferLaw hH h0 htr t ht : Measure ℝ) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (by rw [integrableExpSet_transferLaw hH h0 htr ht, interior_univ]; trivial) m

/-- **lem:twomeas-limit (iii)**: all moments converge. -/
theorem twomeas_moment_tendsto (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {t : ℝ}
    (ht : 0 ≤ t) (m : ℕ) :
    Tendsto (fun N => ∫ x, x ^ m ∂finiteTransferLaw hH N t) atTop
      (𝓝 (∫ x, x ^ m ∂(transferLaw hH h0 htr t ht : Measure ℝ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c := 2 * Real.exp 1 * m.factorial * (2 * Real.exp 1 * ‖q‖ * (1 + t)) ^ m * Real.exp (32 * t)
    with hc
  have hlim : Tendsto (fun N : ℕ => c * Real.exp (-(N : ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul c
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs]
  refine (twomeas_moments hH h0 htr hN ht m).trans (le_of_eq ?_)
  rw [hc, sub_eq_add_neg, Real.exp_add]; ring

end Kpz.Experiment
