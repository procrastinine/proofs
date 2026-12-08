import Kpz.Experiment.VolumeStep
import Kpz.Experiment.Wall

/-!
# thm:wall, finite-volume step with a rate

The first step of the proof of thm:wall: the transferred polarization
`P_μ(t) = ω_μ(∫_0^t τ_u(j_0) du)` is approximated by its finite-volume version on
`Λ_N = [-N+1, N]`, with an error `O(|μ| e^{-ct})` once `N` is a large multiple of `t`.

The manuscript uses the operator-norm Lieb–Robinson bound and the derivative of `μ ↦ ω_μ`.  Here
the same estimate is obtained in `ℋ`: for consecutive volumes,
`ω_μ(A_k) - ω_μ(A_{k+1}) = ⟨ρ_μ - 1, A_k - A_{k+1}⟩`, the density satisfies
`‖ρ_μ - 1‖² = (1 + μ²χ)^{|Λ|} - 1` (`wallDensity_dist`), and `‖A_k - A_{k+1}‖` is controlled by
`finiteBondTransfer_step_exp`.

* `wallTransfer_rate`: `|ω_μ(A_N) - P_μ(t)| ≤ 9 |μ| √χ t ‖j_0‖ e^{32t} e^{-N/2}` if `μ²χ ≤ 1/4`.
-/
noncomputable section
open Filter Set Finset Matrix MeasureTheory
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

lemma wallSign_sq (x : ℤ) : wallSign x ^ 2 = 1 := by
  unfold wallSign
  split_ifs <;> norm_num

lemma wallDensity_zero (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) : wallDensity q 0 b L = 1 := by
  simp [wallDensity, wallSite, tpv_one]

/-- `tr(q²) = d χ` for Hermitian `q`. -/
lemma trace_sq_eq_chi {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) :
    trace (q * q) = ((d : ℝ) * chi q : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have him : (trace (q * q)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, conjTranspose_mul, hH]
  apply Complex.ext
  · rw [Complex.ofReal_re, chi]
    field_simp
  · rw [Complex.ofReal_im, him]

lemma trace_wallSite_sq {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (hq : trace q = 0) (μ : ℝ)
    (x : ℤ) : trace (wallSite q μ x * wallSite q μ x) = (((d : ℝ) * (1 + μ ^ 2 * chi q) : ℝ) : ℂ) := by
  unfold wallSite
  have hs : ((wallSign x : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, wallSign_sq, Complex.ofReal_one]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, trace_add, trace_smul, trace_one, hq, Fintype.card_fin, trace_sq_eq_chi hH,
    smul_eq_mul]
  push_cast
  linear_combination (d : ℂ) * (μ : ℂ) ^ 2 * (chi q : ℂ) * hs

/-- `‖ρ_μ - 1‖² = (1 + μ²χ)^{|Λ|} - 1` in `ℋ`. -/
theorem wallDensity_dist {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (hq : trace q = 0) (μ : ℝ)
    (b : ℤ) (L : ℕ) :
    ‖emb b L (wallDensity q μ b L) - emb b L (wallDensity q 0 b L)‖ ^ 2 =
      (1 + μ ^ 2 * chi q) ^ L - 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [← emb_sub, wallDensity_zero, norm_sq_eq_re_inner (𝕜 := ℂ), inner_emb, conjTranspose_sub,
    conjTranspose_one, wallDensity_hermitian hH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, trace_sub, trace_sub, trace_sub,
    wallDensity_trace hq, trace_one]
  have h2 : trace (wallDensity q μ b L * wallDensity q μ b L) =
      (d : ℂ) ^ L * (((1 + μ ^ 2 * chi q) ^ L : ℝ) : ℂ) := by
    unfold wallDensity
    rw [tpv_mul, trace_tpv]
    simp only [trace_wallSite_sq hH hq]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_mul, mul_pow,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  have hc : (Fintype.card (Cfg d L) : ℂ) = (d : ℂ) ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [h2, hc]
  have e : ((d : ℂ) ^ L)⁻¹ * ((d : ℂ) ^ L * (((1 + μ ^ 2 * chi q) ^ L : ℝ) : ℂ) - (d : ℂ) ^ L -
      ((d : ℂ) ^ L - (d : ℂ) ^ L)) = (((1 + μ ^ 2 * chi q) ^ L - 1 : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e]
  exact Complex.ofReal_re _

/-- The integrated current of a finite chain is an operator of the chain. -/
lemma finiteBondTransfer_mem (q : Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t ∈ HL (Iv (1 - (k : ℤ)) (2 * k)) := by
  rw [finiteBondTransfer_eq_emb q k hk t]
  exact emb_mem _ _

/-- The unbiased expectation of the integrated current vanishes. -/
lemma wallExpectation_zero {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) :
    wallExpectation q 0 (1 - (k : ℤ)) (2 * k) (finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t) = 0 := by
  rw [← wallTraceTransfer_eq hH k hk t 0, wallTraceTransfer_unbiased]

/-- The wall state of the larger chain restricts to the wall state of the smaller chain. -/
lemma wallExpectation_restrict {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q = 0) (μ : ℝ) {k : ℕ}
    {A : Hs d} (hA : A ∈ HL (Iv (1 - (k : ℤ)) (2 * k))) :
    wallExpectation q μ (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) A =
      wallExpectation q μ (1 - (k : ℤ)) (2 * k) A := by
  have hsub : Iv (1 - (k : ℤ)) (2 * k) ⊆ Iv (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) :=
    Iv_subset (by push_cast; omega) (by push_cast; omega)
  unfold wallExpectation
  conv_lhs => rw [← EL_of_mem hA]
  rw [← inner_EL_symm, wallDensity_restrict hq μ hsub]

/-- The change of the finite-volume wall transfer between consecutive volumes. -/
theorem wallExpectation_step {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (hq : trace q = 0)
    (μ t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    |wallExpectation q μ (1 - (k : ℤ)) (2 * k) (finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t) -
      wallExpectation q μ (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1))
        (finiteBondTransfer q (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) t)| ≤
      Real.sqrt ((1 + μ ^ 2 * chi q) ^ (2 * (k + 1)) - 1) *
        ‖finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t -
          finiteBondTransfer q (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) t‖ := by
  set A := finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t with hA
  set A' := finiteBondTransfer q (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) t with hA'
  have hAm : A ∈ HL (Iv (1 - (k : ℤ)) (2 * k)) := finiteBondTransfer_mem q hk t
  have e1 : ∀ ν : ℝ, wallExpectation q ν (1 - (k : ℤ)) (2 * k) A -
      wallExpectation q ν (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) A' =
        (⟪emb (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1))
          (wallDensity q ν (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1))), A - A'⟫_ℂ).re := by
    intro ν
    rw [← wallExpectation_restrict hq ν hAm, inner_sub_right, Complex.sub_re]
    rfl
  have e0 : (⟪emb (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1))
      (wallDensity q 0 (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1))), A - A'⟫_ℂ).re = 0 := by
    rw [← e1 0, hA, hA', wallExpectation_zero hH hk t, wallExpectation_zero hH (by omega) t,
      sub_zero]
  rw [e1 μ, ← sub_zero (Complex.re _), ← e0, ← Complex.sub_re, ← inner_sub_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
  rw [← wallDensity_dist hH hq μ, Real.sqrt_sq (norm_nonneg _)]

/-! ### Scalar estimates -/

lemma sqrt_pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.sqrt ((1 + x) ^ m - 1) ≤ Real.sqrt (m * x) * Real.exp (m * x / 2) := by
  have h1 : (1 + x) ^ m ≤ Real.exp (m * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) m
  have hy : 0 ≤ (m : ℝ) * x := by positivity
  have h2 : Real.exp (m * x) - 1 ≤ m * x * Real.exp (m * x) := by
    have := Real.add_one_le_exp (-((m : ℝ) * x))
    have he : Real.exp (-((m : ℝ) * x)) * Real.exp (m * x) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos ((m : ℝ) * x)]
  have h3 : Real.sqrt (m * x) * Real.exp (m * x / 2) =
      Real.sqrt (m * x * Real.exp (m * x)) := by
    rw [Real.sqrt_mul hy, show Real.exp ((m : ℝ) * x) = Real.exp (m * x / 2) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le]
  rw [h3]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The step bound in geometric form, for `μ²χ ≤ 1/4`. -/
lemma wall_step_geometric {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 1 / 4) (k : ℕ) :
    Real.sqrt ((1 + x) ^ (2 * (k + 1)) - 1) * Real.exp (-1) ^ k ≤
      3 * Real.sqrt x * Real.exp (-(1 / 2)) ^ k := by
  have h1 := sqrt_pow_sub_one_le hx (2 * (k + 1))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [hcast] at h1
  have h2 : Real.sqrt (2 * ((k : ℝ) + 1) * x) ≤ 2 * Real.exp ((k : ℝ) / 4) * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [show 2 * Real.exp ((k : ℝ) / 4) = Real.sqrt ((2 * Real.exp ((k : ℝ) / 4)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have : (2 * Real.exp ((k : ℝ) / 4)) ^ 2 = 4 * Real.exp ((k : ℝ) / 2) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
        show (k : ℝ) / 4 + (k : ℝ) / 4 = (k : ℝ) / 2 by ring]
      norm_num
    rw [this]
    linarith [Real.add_one_le_exp ((k : ℝ) / 2)]
  have h3 : Real.exp (2 * ((k : ℝ) + 1) * x / 2) ≤ Real.exp (((k : ℝ) + 1) / 4) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    have he : Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hsx := Real.sqrt_nonneg x
  have hE : Real.exp ((k : ℝ) / 4) * Real.exp (((k : ℝ) + 1) / 4) * Real.exp (-1) ^ k =
      Real.exp (1 / 4) * Real.exp (-(1 / 2)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.sqrt ((1 + x) ^ (2 * (k + 1)) - 1) * Real.exp (-1) ^ k
      ≤ (2 * Real.exp ((k : ℝ) / 4) * Real.sqrt x * Real.exp (((k : ℝ) + 1) / 4)) *
          Real.exp (-1) ^ k :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul h2 h3 (Real.exp_pos _).le
          (by positivity))) (by positivity)
    _ = 2 * Real.sqrt x * (Real.exp ((k : ℝ) / 4) * Real.exp (((k : ℝ) + 1) / 4) *
          Real.exp (-1) ^ k) := by ring
    _ = 2 * Real.sqrt x * (Real.exp (1 / 4) * Real.exp (-(1 / 2)) ^ k) := by rw [hE]
    _ = 2 * Real.exp (1 / 4) * Real.sqrt x * Real.exp (-(1 / 2)) ^ k := by ring
    _ ≤ 3 * Real.sqrt x * Real.exp (-(1 / 2)) ^ k := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hsx) (by positivity)
        linarith

/-- **Finite-volume approximation of the wall transfer** (first step of the proof of
thm:wall): for `t ≥ 0`, `μ²χ ≤ 1/4` and `N ≥ 1`,
`|ω_μ(A_N) - P_μ(t)| ≤ 9 |μ| √χ t ‖j_0‖ e^{32t} e^{-N/2}`. -/
theorem wallTransfer_rate {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0)
    (hq : trace q = 0) {μ t : ℝ} (ht : 0 ≤ t) (hμ : μ ^ 2 * chi q ≤ 1 / 4) {N : ℕ} (hN : 1 ≤ N) :
    |wallExpectation q μ (1 - (N : ℤ)) (2 * N) (finiteBondTransfer q (1 - (N : ℤ)) (2 * N) t) -
      wallTransfer q t μ| ≤
      9 * (|μ| * Real.sqrt (chi q) * (t * ‖jv q 0‖ * Real.exp (32 * t))) *
        Real.exp (-(1 / 2)) ^ N := by
  have hχ := (chi_pos hH h0).le
  have hx : 0 ≤ μ ^ 2 * chi q := by positivity
  have hr2 : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
    rw [Real.exp_neg, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
  have hr1 : Real.exp (-(1 / 2)) < 1 := by linarith
  set c : ℝ := 3 * (|μ| * Real.sqrt (chi q)) * (t * ‖jv q 0‖ * Real.exp (32 * t)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsq : Real.sqrt (μ ^ 2 * chi q) = |μ| * Real.sqrt (chi q) := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ‖wallExpectation q μ (1 - (k : ℤ)) (2 * k) (finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t) -
        wallExpectation q μ (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1))
          (finiteBondTransfer q (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) t)‖ ≤
        c * Real.exp (-(1 / 2)) ^ k := by
    intro k hk
    rw [Real.norm_eq_abs]
    refine (wallExpectation_step hH hq μ t hk).trans ?_
    have h1 := finiteBondTransfer_step_exp q hk ht
    have h2 := wall_step_geometric hx hμ k
    rw [hsq] at h2
    have hT : 0 ≤ t * ‖jv q 0‖ * Real.exp (32 * t) := by positivity
    calc Real.sqrt ((1 + μ ^ 2 * chi q) ^ (2 * (k + 1)) - 1) *
          ‖finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t -
            finiteBondTransfer q (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) t‖
        ≤ Real.sqrt ((1 + μ ^ 2 * chi q) ^ (2 * (k + 1)) - 1) *
            (t * ‖jv q 0‖ * Real.exp (32 * t) * Real.exp (-1) ^ k) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (Real.sqrt ((1 + μ ^ 2 * chi q) ^ (2 * (k + 1)) - 1) * Real.exp (-1) ^ k) *
            (t * ‖jv q 0‖ * Real.exp (32 * t)) := by ring
      _ ≤ (3 * (|μ| * Real.sqrt (chi q)) * Real.exp (-(1 / 2)) ^ k) *
            (t * ‖jv q 0‖ * Real.exp (32 * t)) := mul_le_mul_of_nonneg_right h2 hT
      _ = c * Real.exp (-(1 / 2)) ^ k := by rw [hc]; ring
  have h := dist_limit_of_geometric_steps (frame_polarization_limit (swapBond d) hq t μ) hc0 (Real.exp_pos _).le hr1
    (N₀ := 1) hstep hN
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have hpos : 0 ≤ c * Real.exp (-(1 / 2)) ^ N := by positivity
  rw [div_le_iff₀ (by linarith)]
  have e : 9 * (|μ| * Real.sqrt (chi q) * (t * ‖jv q 0‖ * Real.exp (32 * t))) *
      Real.exp (-(1 / 2)) ^ N = 3 * (c * Real.exp (-(1 / 2)) ^ N) := by rw [hc]; ring
  rw [e]
  nlinarith

end Kpz.Experiment
