import Kpz.Singlet.InfiniteX1

/-!
# The height function (lem:height (i), (ii))

Let `η` be a Hermitian nearest-neighbour bond that conserves a Hermitian, traceless, nonzero
one-site charge `q`, and let `c_t(x) = Re ⟨q_x, τ_t(q_0)⟩/χ` be the charge correlation of the
infinite chain (`Kpz.Setting.Bond.ct`). The height function (sec:singlet-gauss, before
lem:height) is

  `h_t(r) = Σ_x |r - x| c_t(x)`        (`Kpz.Singlet.height`),

and for `r ≥ 0` the charge between the cuts `{0, 1}` and `{r, r+1}` is `Q_r = Σ_{y=1}^r q_y`,
`Q_{-r} = -Σ_{y=-r+1}^0 q_y` (`Kpz.Singlet.cutCharge`). With `𝒜 = ∫_0^t τ_u(j_0) du`
(`Kpz.Setting.Bond.Nt`):

* `height_second_diff`: `h_t(r+1) - 2h_t(r) + h_t(r-1) = 2c_t(r)`;
* `height_zero`, `chi_mul_height_zero`: `h_t(0) = X₁(t)` and `χ h_t(0) = V(t)`;
* `height_neg`: `h_t(-r) = h_t(r)` whenever `c_t` is even;
* `norm_Nt_add_cutCharge_sq`: **`‖𝒜 + Q_r‖² = χ h_t(r)` for every `r ∈ ℤ`** (lem:height (ii));
  `singlet_norm_Nt_add_cutCharge_sq`: the same for the singlet-projector chain.

The proof of (ii) follows the manuscript up to the overlaps: the telescoped continuity equation
(`Kpz.Singlet.sum_U_qv'`) gives `Re ⟨q_y, 𝒜⟩ = χ (Σ_{u<y} c_t(u) - 1{y ≥ 1})`, the boundary term
`⟨q_y, 𝖲^L 𝒜⟩ = ⟨q_{y-L}, 𝒜⟩` vanishing as `L → ∞` by Bessel's inequality for the orthogonal
family `(q_x)` (`tendsto_inner_qv`). It then compares the increments in `r` of both sides:
`Q_r = Q_{r-1} + q_r` for every `r ∈ ℤ`, and both increments equal `χ (2 Σ_{u<r} c_t(u) - 1)`.
No reflection symmetry of the bond is used, so (ii) holds for every conserving bond, and the
evenness `c_t(-x) = c_t(x)` enters only in `h_t(-r) = h_t(r)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

open Kpz.CurrentBound Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The height function `h_t(r) = Σ_x |r - x| c_t(x)` (sec:singlet-gauss, before lem:height). -/
def height (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (r : ℤ) : ℝ :=
  ∑' x : ℤ, |(r : ℝ) - x| * η.ct q t x

/-- The partial sum `Σ_{x < r} c_t(x)`. -/
def lowerSum (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (r : ℤ) : ℝ :=
  ∑' x : ℤ, if x < r then η.ct q t x else 0

/-- The charge between the cuts `{0, 1}` and `{r, r+1}` (sec:singlet-gauss, before lem:height):
`Q_r = Σ_{y=1}^r q_y` for `r ≥ 0` and `Q_r = -Σ_{y=r+1}^0 q_y` for `r < 0`. -/
def cutCharge (q : Matrix (Fin d) (Fin d) ℂ) (r : ℤ) : Hs d :=
  ∑ y ∈ Finset.Ioc 0 r, qv q y - ∑ y ∈ Finset.Ioc r 0, qv q y

/-! ### The charges `Q_r` -/

lemma cutCharge_zero : cutCharge (d := d) q 0 = 0 := by
  simp [cutCharge]

/-- `Q_r = Q_{r-1} + q_r` for every `r ∈ ℤ`. -/
lemma cutCharge_eq_sub_one_add (q : Matrix (Fin d) (Fin d) ℂ) (r : ℤ) :
    cutCharge q r = cutCharge q (r - 1) + qv q r := by
  unfold cutCharge
  by_cases hr : 1 ≤ r
  · have e1 : Finset.Ioc 0 r = insert r (Finset.Ioc 0 (r - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have e2 : Finset.Ioc r 0 = ∅ := by ext x; simp only [Finset.mem_Ioc]; simp; omega
    have e3 : Finset.Ioc (r - 1) 0 = ∅ := by ext x; simp only [Finset.mem_Ioc]; simp; omega
    have hn : r ∉ Finset.Ioc 0 (r - 1) := by simp only [Finset.mem_Ioc]; omega
    rw [e1, e2, e3, Finset.sum_insert hn]
    abel
  · have e1 : Finset.Ioc (r - 1) 0 = insert r (Finset.Ioc r 0) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have e2 : Finset.Ioc 0 r = ∅ := by ext x; simp only [Finset.mem_Ioc]; simp; omega
    have e3 : Finset.Ioc 0 (r - 1) = ∅ := by ext x; simp only [Finset.mem_Ioc]; simp; omega
    have hn : r ∉ Finset.Ioc r 0 := by simp only [Finset.mem_Ioc]; omega
    rw [e1, e2, e3, Finset.sum_insert hn]
    abel

/-- `⟨Q_{r-1}, q_r⟩ = -χ 1{r ≤ 0}`. -/
lemma inner_cutCharge_qv (hqH : qᴴ = q) (hq : trace q = 0) (r : ℤ) :
    ⟪cutCharge q (r - 1), qv q r⟫_ℂ = if r ≤ 0 then -((chi q : ℝ) : ℂ) else 0 := by
  unfold cutCharge
  rw [inner_sub_left, sum_inner, sum_inner]
  simp_rw [inner_qv_qv hqH hq]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Ioc]
  by_cases hr : r ≤ 0
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hr]; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hr]; ring

lemma norm_qv_sq (hqH : qᴴ = q) (hq : trace q = 0) (x : ℤ) : ‖qv (d := d) q x‖ ^ 2 = chi q := by
  rw [@norm_sq_eq_re_inner ℂ, inner_qv_qv hqH hq, ite_eq_left rfl]
  simp

/-! ### Bessel's inequality for the charges -/

/-- For every `v ∈ ℋ`, `⟨q_x, v⟩ → 0` as `|x| → ∞` (Bessel's inequality for the orthogonal
family `(q_x)_{x ∈ ℤ}`). -/
lemma tendsto_inner_qv (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (v : Hs d) :
    Tendsto (fun x : ℤ => ⟪qv q x, v⟫_ℂ) cofinite (𝓝 0) := by
  have hχ := chi_pos hqH hq0
  set c : ℝ := (Real.sqrt (chi q))⁻¹ with hc
  have hs : Real.sqrt (chi q) ≠ 0 := (Real.sqrt_pos.2 hχ).ne'
  have hcc : c * c * chi q = 1 := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hχ.le, inv_mul_cancel₀ hχ.ne']
  have hon : Orthonormal ℂ (fun x : ℤ => (c : ℂ) • qv q x) := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [inner_smul_left, inner_smul_right, inner_qv_qv hqH hq, Complex.conj_ofReal]
    split_ifs
    · rw [← mul_assoc]; exact_mod_cast hcc
    · ring
  have h1 := (hon.inner_products_summable v).tendsto_cofinite_zero
  have h2 : Tendsto (fun x : ℤ => ‖⟪(c : ℂ) • qv q x, v⟫_ℂ‖) cofinite (𝓝 0) := by
    have := h1.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
  have h3 := (tendsto_zero_iff_norm_tendsto_zero.2 h2).const_mul
    ((Real.sqrt (chi q) : ℝ) : ℂ)
  rw [mul_zero] at h3
  refine h3.congr fun x => ?_
  rw [inner_smul_left, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hc,
    mul_inv_cancel₀ hs, Complex.ofReal_one, one_mul]

/-! ### Summability -/

section Sums

variable (η : Bond d)

lemma height_summable (hq : trace q = 0) (t : ℝ) (r : ℤ) :
    Summable fun x : ℤ => |(r : ℝ) - x| * η.ct q t x := by
  refine ((η.ct_summable hq t).mul_left (|(r : ℝ)| + 1)).of_norm_bounded fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |(r : ℝ) - x| ≤ |(r : ℝ)| + |(x : ℝ)| := abs_sub _ _
  have h2 : |(x : ℝ)| ≤ 1 + (x : ℝ) ^ 2 := by
    nlinarith [sq_abs (x : ℝ), sq_nonneg (|(x : ℝ)| - 1)]
  nlinarith [abs_nonneg (r : ℝ), sq_nonneg (x : ℝ)]

lemma lowerSum_summable (hq : trace q = 0) (t : ℝ) (r : ℤ) :
    Summable fun x : ℤ => if x < r then η.ct q t x else 0 := by
  refine (ct_abs_summable η hq t).of_norm_bounded fun x => ?_
  split_ifs
  · rw [Real.norm_eq_abs]
  · simp

/-- `h_t(r) - h_t(r-1) = 2 Σ_{x<r} c_t(x) - 1`. -/
lemma height_sub (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (t : ℝ) (r : ℤ) :
    height η q t r - height η q t (r - 1) = 2 * lowerSum η q t r - 1 := by
  unfold height lowerSum
  rw [← (height_summable η hq t r).tsum_sub (height_summable η hq t (r - 1))]
  have e : ∀ x : ℤ, |(r : ℝ) - x| * η.ct q t x - |((r - 1 : ℤ) : ℝ) - x| * η.ct q t x
      = 2 * (if x < r then η.ct q t x else 0) - η.ct q t x := by
    intro x
    push_cast
    split_ifs with h
    · have hx : (x : ℝ) + 1 ≤ r := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · have hx : (r : ℝ) ≤ x := by exact_mod_cast not_lt.1 h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  rw [tsum_congr e, ((lowerSum_summable η hq t r).mul_left 2).tsum_sub (ct_summable' η hq t),
    tsum_mul_left, η.ct_sum hc hqH hq0 hq t]

/-- `Σ_{x<r+1} c_t(x) - Σ_{x<r} c_t(x) = c_t(r)`. -/
lemma lowerSum_succ_sub (hq : trace q = 0) (t : ℝ) (r : ℤ) :
    lowerSum η q t (r + 1) - lowerSum η q t r = η.ct q t r := by
  unfold lowerSum
  rw [← (lowerSum_summable η hq t (r + 1)).tsum_sub (lowerSum_summable η hq t r)]
  have e : ∀ x : ℤ, ((if x < r + 1 then η.ct q t x else 0) - if x < r then η.ct q t x else 0)
      = if x = r then η.ct q t r else 0 := by
    intro x
    by_cases h1 : x = r
    · subst h1; simp
    · by_cases h2 : x < r
      · rw [ite_eq_left (by omega), ite_eq_left h2, ite_eq_right h1, sub_self]
      · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1, sub_self]
  rw [tsum_congr e, tsum_ite_eq]

end Sums

/-! ### lem:height (i) -/

section HeightOne

variable (η : Bond d)

/-- **lem:height (i), first identity**: `h_t(r+1) - 2h_t(r) + h_t(r-1) = 2c_t(r)`. -/
theorem height_second_diff (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (t : ℝ) (r : ℤ) :
    height η q t (r + 1) - 2 * height η q t r + height η q t (r - 1) = 2 * η.ct q t r := by
  have h1 := height_sub η hc hqH hq0 hq t (r + 1)
  rw [add_sub_cancel_right] at h1
  have h2 := height_sub η hc hqH hq0 hq t r
  have h3 := lowerSum_succ_sub η hq t r
  linear_combination h1 - h2 + 2 * h3

/-- **lem:height (i), third identity**: `h_t(0) = X₁(t)`. -/
theorem height_zero (t : ℝ) : height η q t 0 = bondX1 η q t := by
  unfold height bondX1
  refine tsum_congr fun x => ?_
  rw [Int.cast_zero, zero_sub, abs_neg]

/-- **lem:height (i), third identity**: `χ h_t(0) = χ X₁(t) = V(t)`. -/
theorem chi_mul_height_zero (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (t : ℝ) : chi q * height η q t 0 = η.Vt q t := by
  rw [height_zero, vt_eq_chi_mul_bondX1 η hc hqH hq0 hq t]

/-- **lem:height (i), second identity**: `h_t(-r) = h_t(r)` whenever `c_t(-x) = c_t(x)` for all
`x`. -/
theorem height_neg {t : ℝ} (hev : ∀ x : ℤ, η.ct q t (-x) = η.ct q t x) (r : ℤ) :
    height η q t (-r) = height η q t r := by
  unfold height
  rw [← (Equiv.neg ℤ).tsum_eq (fun x : ℤ => |((-r : ℤ) : ℝ) - x| * η.ct q t x)]
  refine tsum_congr fun x => ?_
  simp only [Equiv.neg_apply, Int.cast_neg, hev]
  rw [show -(r : ℝ) - -(x : ℝ) = -((r : ℝ) - x) by ring, abs_neg]

end HeightOne

/-! ### lem:height (ii) -/

section HeightTwo

variable (η : Bond d)

/-- `Re ⟨q_y, 𝒜⟩ = χ (Σ_{u<y} c_t(u) - 1{y ≥ 1})`, with `𝒜 = ∫_0^t τ_u(j_0) du` (proof of
lem:height (ii)). -/
theorem re_inner_qv_Nt (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (t : ℝ) (y : ℤ) :
    (⟪qv q y, η.Nt q t⟫_ℂ).re = chi q * (lowerSum η q t y - if 1 ≤ y then 1 else 0) := by
  -- the terms of the telescoped continuity equation
  have hterm : ∀ i : ℕ, (⟪qv q y, η.U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1)⟫_ℂ).re
      = chi q * (η.ct q t (y - ((i : ℤ) + 1)) - if y = (i : ℤ) + 1 then 1 else 0) := by
    intro i
    rw [inner_sub_right, Complex.sub_re, re_inner_qv_U_qv' η hqH hq0, inner_qv_qv hqH hq]
    split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re] <;> ring
  have hL : ∀ L : ℕ, (⟪qv q y, η.Nt q t⟫_ℂ).re
      = chi q * ∑ i ∈ Finset.range L,
          (η.ct q t (y - ((i : ℤ) + 1)) - if y = (i : ℤ) + 1 then 1 else 0)
        + (⟪qv q y, Sh (L : ℤ) (η.Nt q t)⟫_ℂ).re := by
    intro L
    have hN : η.Nt q t = (∑ i ∈ Finset.range L,
        (η.U t (qv q ((i : ℤ) + 1)) - qv q ((i : ℤ) + 1))) + Sh (L : ℤ) (η.Nt q t) := by
      rw [sum_U_qv' η hc, sub_add_cancel]
    conv_lhs => rw [hN]
    rw [inner_add_right, Complex.add_re, inner_sum, Complex.re_sum, Finset.mul_sum]
    simp only [hterm]
  -- the partial sums converge
  have hS : HasSum (fun i : ℕ => η.ct q t (y - ((i : ℤ) + 1))) (lowerSum η q t y) := by
    have hf := (lowerSum_summable η hq t y).hasSum
    have hg : Function.Injective fun i : ℕ => y - ((i : ℤ) + 1) := by
      intro i j h; simp only at h; omega
    have hr : ∀ x ∉ Set.range fun i : ℕ => y - ((i : ℤ) + 1),
        (if x < y then η.ct q t x else 0) = 0 := by
      intro x hx
      rw [ite_eq_right]
      intro hxy
      exact hx ⟨(y - 1 - x).toNat, by simp only; omega⟩
    have := (hg.hasSum_iff hr).2 hf
    refine this.congr_fun fun i => ?_
    simp only [Function.comp_apply]
    rw [ite_eq_left (by omega)]
  have hδ : HasSum (fun i : ℕ => if y = (i : ℤ) + 1 then (1 : ℝ) else 0)
      (if 1 ≤ y then 1 else 0) := by
    by_cases hy : 1 ≤ y
    · rw [ite_eq_left hy]
      have := hasSum_ite_eq (y - 1).toNat (1 : ℝ)
      refine this.congr_fun fun i => ?_
      by_cases hi : i = (y - 1).toNat
      · rw [ite_eq_left hi, ite_eq_left (by omega)]
      · rw [ite_eq_right hi, ite_eq_right (by omega)]
    · rw [ite_eq_right hy]
      refine hasSum_zero.congr_fun fun i => ?_
      rw [ite_eq_right (by omega)]
  have h1 := ((hS.sub hδ).tendsto_sum_nat).const_mul (chi q)
  -- the boundary term vanishes
  have h2 : Tendsto (fun L : ℕ => (⟪qv q y, Sh (L : ℤ) (η.Nt q t)⟫_ℂ).re) atTop (𝓝 0) := by
    have hB := tendsto_inner_qv hqH hq0 hq (η.Nt q t)
    have hinj : Function.Injective fun L : ℕ => y - (L : ℤ) := by
      intro i j h; simp only at h; omega
    have hB' := hB.comp hinj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at hB'
    have hB'' := (Complex.continuous_re.tendsto 0).comp hB'
    rw [Complex.zero_re] at hB''
    refine hB''.congr fun L => ?_
    simp only [Function.comp_apply]
    have e : qv q y = Sh (L : ℤ) (qv q (y - (L : ℤ))) := by rw [Sh_qv, sub_add_cancel]
    rw [e, (Sh (L : ℤ)).inner_map_map]
  have h3 := h1.add h2
  rw [add_zero] at h3
  have h4 : Tendsto (fun L : ℕ => chi q * ∑ i ∈ Finset.range L,
          (η.ct q t (y - ((i : ℤ) + 1)) - if y = (i : ℤ) + 1 then 1 else 0)
        + (⟪qv q y, Sh (L : ℤ) (η.Nt q t)⟫_ℂ).re) atTop
      (𝓝 ((⟪qv q y, η.Nt q t⟫_ℂ).re)) := by
    simp only [← hL]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h4 h3

/-- **lem:height (ii)**: for every Hermitian nearest-neighbour bond `η` that conserves a
Hermitian, traceless, nonzero one-site charge `q`, every real `t` and every `r ∈ ℤ`,

  `‖𝒜 + Q_r‖² = χ h_t(r)`,

with `𝒜 = ∫_0^t τ_u(j_0) du`, `Q_r` the charge between the cuts `{0, 1}` and `{r, r+1}`
(`cutCharge`) and `h_t(r) = Σ_x |r - x| c_t(x)` (`height`). -/
theorem norm_Nt_add_cutCharge_sq (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (t : ℝ) (r : ℤ) :
    ‖η.Nt q t + cutCharge q r‖ ^ 2 = chi q * height η q t r := by
  have step : ∀ r : ℤ, ‖η.Nt q t + cutCharge q r‖ ^ 2 - chi q * height η q t r
      = ‖η.Nt q t + cutCharge q (r - 1)‖ ^ 2 - chi q * height η q t (r - 1) := by
    intro r
    have e1 : ‖η.Nt q t + cutCharge q r‖ ^ 2 = ‖η.Nt q t + cutCharge q (r - 1)‖ ^ 2
        + 2 * (⟪η.Nt q t + cutCharge q (r - 1), qv q r⟫_ℂ).re + ‖qv q r‖ ^ 2 := by
      rw [cutCharge_eq_sub_one_add q r, ← add_assoc, @norm_add_sq ℂ]
      rfl
    have e2 : (⟪η.Nt q t + cutCharge q (r - 1), qv q r⟫_ℂ).re
        = chi q * (lowerSum η q t r - if 1 ≤ r then 1 else 0) - if r ≤ 0 then chi q else 0 := by
      rw [inner_add_left, Complex.add_re, ← inner_conj_symm, Complex.conj_re,
        re_inner_qv_Nt η hc hqH hq0 hq t r, inner_cutCharge_qv hqH hq r]
      split_ifs <;> simp <;> ring
    have e3 := norm_qv_sq (d := d) hqH hq r
    have e4 := height_sub η hc hqH hq0 hq t r
    rw [e1, e2, e3]
    by_cases hr : 1 ≤ r
    · rw [ite_eq_left hr, ite_eq_right (by omega)]
      linear_combination (-(chi q)) * e4
    · rw [ite_eq_right hr, ite_eq_left (by omega)]
      linear_combination (-(chi q)) * e4
  have h0 : ‖η.Nt q t + cutCharge q 0‖ ^ 2 - chi q * height η q t 0 = 0 := by
    rw [cutCharge_zero, add_zero, chi_mul_height_zero η hc hqH hq0 hq t, Bond.Vt_eq_norm_Nt,
      sub_self]
  have hall : ∀ r : ℤ, ‖η.Nt q t + cutCharge q r‖ ^ 2 - chi q * height η q t r = 0 := by
    intro r
    refine Int.induction_on r h0 (fun i ih => ?_) (fun i ih => ?_)
    · rw [step ((i : ℤ) + 1), add_sub_cancel_right]; exact ih
    · rw [← step (-(i : ℤ))]; exact ih
  linarith [hall r]

/-- lem:height (ii) at `r = 0` is the cut identity: `‖𝒜‖² = V(t) = χ h_t(0)`. -/
theorem norm_Nt_sq_eq_chi_mul_height_zero (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (t : ℝ) : ‖η.Nt q t‖ ^ 2 = chi q * height η q t 0 := by
  have := norm_Nt_add_cutCharge_sq η hc hqH hq0 hq t 0
  rwa [cutCharge_zero, add_zero] at this

end HeightTwo

/-- **lem:height (ii) for the singlet-projector chain** (def:singlet): for every unitary `J`,
every Hermitian `X ≠ 0` with `Xᵀ J = -J X`, every real `t` and every `r ∈ ℤ`,
`‖𝒜 + Q_r‖² = χ h_t(r)`. -/
theorem singlet_norm_Nt_add_cutCharge_sq {J X : Matrix (Fin d) (Fin d) ℂ}
    (hJ : J ∈ unitaryGroup (Fin d) ℂ) (hX : Xᴴ = X) (hX0 : X ≠ 0) (hXJ : Xᵀ * J = -(J * X))
    (t : ℝ) (r : ℤ) :
    ‖(sBond J).Nt X t + cutCharge X r‖ ^ 2 = susceptibility X * height (sBond J) X t r :=
  norm_Nt_add_cutCharge_sq (sBond J) (sBond_conserves J X hX hXJ) hX hX0
    (trace_eq_zero_of_skew hJ hXJ) t r

end Kpz.Singlet
