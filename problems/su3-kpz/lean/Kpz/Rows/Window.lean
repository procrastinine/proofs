import Kpz.Rows.ChargeLax

/-!
# The frequency window (prop:window) for a Lax family

prop:window in the form used for a two-eigenvalue Lax family (proof of
thm:lax-family): for the zero-rapidity row `T = T_s` and `s` with `W_s ≥ κ`,

  `‖(1 - T(k)) e_k‖² ≤ (2γ_sW_s/κ) D_k²`,  `‖E_v(k)(1 - T(k)) x_k‖ ≤ √(2γ_sW_s/κ) v`,

and, by (R8), `√(2γ_sW_s/κ) ≤ C_W s²` and `W_s ≥ κ` for `s ≥ s₀`.

* `Gate.inner_ev_Trow_Sh_ev`: `⟨e, T 𝖲^m e⟩ = δ_{m0} + χ^{-1}A_1(o_{m-1} - o_m)`, `o_n = λ^n 1_{n≥0}`
  (lem:charge-row (i), (ii));
* `hasSum_window_series`: `Σ_m z^m (δ_{m0} + a(o_{m-1} - o_m)) = 1 + a(z-1)/(1-λz)`;
* `Gate.inner_ek_Tf_ek`: `⟨e_k, T(k)e_k⟩ = 1 + χ^{-1}A_1 (z-1)/(1-λz)`, `z = e^{-ik}`, for every
  gate with `ChargeGate` and `|λ| < 1`;
* `re_window`: `2 - 2 Re⟨e_k, T(k)e_k⟩ ≤ 2a D_k²/(1-λ)²` for real `a ≥ 0`, `0 ≤ λ < 1`;
* `lax_window_e`, `lax_window`: the two bounds of prop:window for `R_s(0)`;
* `lax_window_consts`: the constants `s₀`, `C_W` from (R8).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Filter Topology Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.LaxFamily Kpz.Setting

open Kpz.LaxFamily

/-! ### The series -/

/-- `o_n = λ^n` for `n ≥ 0` and `0` for `n < 0`. -/
def ovQ (lam : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then lam ^ n.toNat else 0

lemma ovQ_neg (lam : ℂ) {n : ℤ} (hn : n < 0) : ovQ lam n = 0 := by
  unfold ovQ; rw [if_neg (by omega)]

lemma ovQ_nat (lam : ℂ) (n : ℕ) : ovQ lam n = lam ^ n := by
  unfold ovQ; rw [if_pos (Int.natCast_nonneg n), Int.toNat_natCast]

/-- The series of the proof of prop:window:
`Σ_m z^m (δ_{m0} + a(λ^{m-1}1_{m≥1} - λ^m 1_{m≥0})) = 1 + a(z-1)/(1-λz)` for `|λz| < 1`. -/
theorem hasSum_window_series {lam z : ℂ} (a : ℂ) (hl : ‖lam * z‖ < 1) :
    HasSum (fun m : ℤ => z ^ m * ((if m = 0 then 1 else 0) + a * (ovQ lam (m - 1) - ovQ lam m)))
      (1 + a * (z - 1) / (1 - lam * z)) := by
  have hz1 : 1 - lam * z ≠ 0 := by
    intro h
    have h1 : lam * z = 1 := by linear_combination -h
    rw [h1, norm_one] at hl
    exact lt_irrefl _ hl
  have hg3 : HasSum (fun n : ℕ => (lam * z) ^ n) (1 - lam * z)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hl
  have hg2 : HasSum (fun n : ℕ => z ^ n * ovQ lam ((n : ℤ) - 1)) (z * (1 - lam * z)⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ i ∈ Finset.range 1, z ^ i * ovQ lam ((i : ℤ) - 1) = 0 := by
      simp [ovQ]
    rw [h0, sub_zero]
    convert hg3.mul_left z using 1
    funext n
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ovQ_nat]
    ring
  have hg1 : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  have hnat : HasSum (fun n : ℕ => z ^ (n : ℤ) * ((if (n : ℤ) = 0 then 1 else 0)
      + a * (ovQ lam ((n : ℤ) - 1) - ovQ lam n)))
      (1 + a * (z * (1 - lam * z)⁻¹ - (1 - lam * z)⁻¹)) := by
    convert hg1.add ((hg2.sub hg3).mul_left a) using 1
    funext n
    rw [zpow_natCast, ovQ_nat]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [ovQ]
    · rw [if_neg (by omega), if_neg (by omega), mul_pow]
      ring
  have hneg : HasSum (fun n : ℕ => z ^ (-((n : ℤ) + 1)) * ((if -((n : ℤ) + 1) = 0 then 1 else 0)
      + a * (ovQ lam (-((n : ℤ) + 1) - 1) - ovQ lam (-((n : ℤ) + 1))))) 0 := by
    convert hasSum_zero with n
    rw [if_neg (by omega), ovQ_neg _ (by omega), ovQ_neg _ (by omega)]
    simp
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ => z ^ m * ((if m = 0 then 1 else 0) + a * (ovQ lam (m - 1) - ovQ lam m)))
    hnat hneg
  have e : 1 + a * (z - 1) / (1 - lam * z)
      = 1 + a * (z * (1 - lam * z)⁻¹ - (1 - lam * z)⁻¹) + 0 := by ring
  rw [e]
  exact h

/-! ### The charge vector under a row -/

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d] {G : Gate α d}
  {Q : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ}

/-- `⟨e, T 𝖲^m e⟩ = δ_{m0} + χ^{-1}(⟨q_0, b_{m-1}⟩ - ⟨q_0, b_m⟩)` (lem:charge-row (i) and
`⟨q_0, q_m⟩ = χδ_{m0}`). -/
theorem inner_ev_Trow_Sh_ev_of_comm
    (hC : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (m : ℤ) :
    ⟪ev q, G.Trow (Sh m (ev q))⟫_ℂ = (if m = 0 then 1 else 0)
      + ((chi q : ℝ) : ℂ)⁻¹ * (⟪qv q 0, G.bn Q (m - 1)⟫_ℂ - ⟪qv q 0, G.bn Q m⟫_ℂ) := by
  have hchi := chi_pos hqH hq0
  unfold ev
  rw [map_smul, Sh_qv, zero_add, map_smul, G.Trow_qv_of_comm hC, inner_smul_left,
    inner_smul_right, inner_sub_right, inner_add_right, inner_qv_qv hqH hq, conj_inv_sqrt]
  have hsq : ((Real.sqrt (chi q) : ℝ) : ℂ) * ((Real.sqrt (chi q) : ℝ) : ℂ) = ((chi q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hchi.le]
  have hc0 : ((chi q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hchi.ne'
  rw [← mul_assoc, ← mul_inv, hsq]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    field_simp
    ring
  · rw [if_neg (Ne.symm hm), if_neg hm]
    ring

/-- `⟨e, T 𝖲^m e⟩ = δ_{m0} + χ^{-1}A_1(o_{m-1} - o_m)` (lem:charge-row (i), (ii), and
`⟨q_0, q_m⟩ = χδ_{m0}`), `A_1 = d^{-1}Tr(q^* 𝒯_b(Q))`. -/
theorem inner_ev_Trow_Sh_ev (hC : G.ChargeGate Q q lam) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (m : ℤ) :
    ⟪ev q, G.Trow (Sh m (ev q))⟫_ℂ = (if m = 0 then 1 else 0)
      + ((chi q : ℝ) : ℂ)⁻¹ * (((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb Q 1))
        * (ovQ lam (m - 1) - ovQ lam m) := by
  rw [inner_ev_Trow_Sh_ev_of_comm hC.comm hqH hq0 hq, G.inner_qv_bn hC hq, G.inner_qv_bn hC hq]
  unfold ovQ
  split_ifs <;> ring

/-- **`⟨e_k, T(k) e_k⟩ = 1 + χ^{-1}A_1 (z-1)/(1-λz)`**, `z = e^{-ik}` (proof of prop:window),
for a gate with `ChargeGate` and `|λ| < 1`, at every `k`. -/
theorem inner_ek_Tf_ek (hC : G.ChargeGate Q q lam) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (hl : ‖lam‖ < 1) (k : ℝ) :
    ⟪ek q k, G.Tf k (ek q k)⟫_ℂ
      = 1 + ((chi q : ℝ) : ℂ)⁻¹ * (((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb Q 1))
        * (Complex.exp (-(k : ℂ) * Complex.I) - 1)
        / (1 - lam * Complex.exp (-(k : ℂ) * Complex.I)) := by
  have hz : ‖Complex.exp (-(k : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(k : ℂ) * Complex.I = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hlz : ‖lam * Complex.exp (-(k : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, hz, mul_one]; exact hl
  have hcm := G.inner_ev_Trow_Sh_ev hC hqH hq0 hq
  have hsum : Summable fun m : ℤ => ‖⟪ev q, G.Trow (Sh m (ev q))⟫_ℂ‖ := by
    rw [summable_norm_iff]
    have h1 := hasSum_window_series (lam := lam) (z := 1)
      (((chi q : ℝ) : ℂ)⁻¹ * (((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb Q 1)))
      (by rw [mul_one]; exact hl)
    simp only [_root_.one_zpow, one_mul] at h1
    simp only [hcm]
    exact h1.summable
  have h := G.hasSum_inner_ek_fib hq k hsum
  simp only [hcm] at h
  exact h.unique (hasSum_window_series _ hlz)

end Gate

/-! ### Contractions and the real part -/

/-- For a contraction `T` and a unit vector `e`, `‖e - Te‖² ≤ 2 - 2 Re⟨e, Te⟩`. -/
lemma norm_sub_apply_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (e : H) (he : ‖e‖ = 1) :
    ‖e - T e‖ ^ 2 ≤ 2 * (1 - (⟪e, T e⟫_ℂ).re) := by
  have h := @norm_sub_sq ℂ H _ _ _ e (T e)
  have hTe : ‖T e‖ ≤ 1 := (T.le_opNorm e).trans (by rw [he, mul_one]; exact hT)
  have hTe2 : ‖T e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (T e)]
  rw [h, he]
  simp only [RCLike.re_to_complex]
  nlinarith

/-- `D_k² = 2(1 - cos k)`. -/
lemma Dk_sq (k : ℝ) : Dk k ^ 2 = 2 * (1 - Real.cos k) := by
  unfold Dk
  rw [mul_pow, sq_abs]
  have e1 := Real.cos_two_mul (k / 2)
  have e2 := Real.sin_sq_add_cos_sq (k / 2)
  rw [show 2 * (k / 2) = k by ring] at e1
  linarith

/-- The real part in the proof of prop:window (with the proof of thm:lax-family): for real `a ≥ 0` and
`0 ≤ λ < 1`, `2(1 - Re(1 + a(z-1)/(1-λz))) = 2a(1+λ)(1-cos k)/|1-λz|² ≤ 2a D_k²/(1-λ)²`,
`z = e^{-ik}`. -/
lemma re_window (a l k : ℝ) (ha : 0 ≤ a) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    2 * (1 - (1 + (a : ℂ) * (Complex.exp (-(k : ℂ) * Complex.I) - 1)
      / (1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I))).re)
      ≤ 2 * a / (1 - l) ^ 2 * Dk k ^ 2 := by
  have harg : -(k : ℂ) * Complex.I = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hzre : (Complex.exp (-(k : ℂ) * Complex.I)).re = Real.cos k := by
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hzim : (Complex.exp (-(k : ℂ) * Complex.I)).im = -Real.sin k := by
    rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hre : (1 + (a : ℂ) * (Complex.exp (-(k : ℂ) * Complex.I) - 1)
      / (1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I))).re
      = 1 + (a * (Real.cos k - 1) * (1 - l * Real.cos k) + (-(a * Real.sin k)) * (l * Real.sin k))
        / ((1 - l * Real.cos k) * (1 - l * Real.cos k) + (l * Real.sin k) * (l * Real.sin k)) := by
    rw [Complex.add_re, Complex.one_re, Complex.div_re, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, hzre, hzim]
    ring
  rw [hre, Dk_sq]
  have hcs := Real.sin_sq_add_cos_sq k
  have hc1 := Real.cos_le_one k
  have hN : a * (Real.cos k - 1) * (1 - l * Real.cos k) + (-(a * Real.sin k)) * (l * Real.sin k)
      = -(a * (1 + l) * (1 - Real.cos k)) := by
    linear_combination (-a * l) * hcs
  have hD : (1 - l * Real.cos k) * (1 - l * Real.cos k) + (l * Real.sin k) * (l * Real.sin k)
      = (1 - l) ^ 2 + 2 * l * (1 - Real.cos k) := by
    linear_combination l ^ 2 * hcs
  rw [hN, hD]
  have h1l : 0 < (1 - l) ^ 2 := by have : 0 < 1 - l := by linarith
                                   positivity
  have hc0 : 0 ≤ 1 - Real.cos k := by linarith
  have hDpos : 0 < (1 - l) ^ 2 + 2 * l * (1 - Real.cos k) := by positivity
  have key : a * (1 + l) * (1 - Real.cos k) / ((1 - l) ^ 2 + 2 * l * (1 - Real.cos k))
      ≤ 2 * a * (1 - Real.cos k) / (1 - l) ^ 2 := by
    calc a * (1 + l) * (1 - Real.cos k) / ((1 - l) ^ 2 + 2 * l * (1 - Real.cos k))
        ≤ 2 * a * (1 - Real.cos k) / ((1 - l) ^ 2 + 2 * l * (1 - Real.cos k)) := by
          apply div_le_div_of_nonneg_right _ hDpos.le
          have : 0 ≤ a * (1 - Real.cos k) := mul_nonneg ha hc0
          nlinarith
      _ ≤ 2 * a * (1 - Real.cos k) / (1 - l) ^ 2 := by
          apply div_le_div_of_nonneg_left _ h1l
          · nlinarith
          · exact mul_nonneg (mul_nonneg zero_le_two ha) hc0
  have e : 2 * (1 - (1 + -(a * (1 + l) * (1 - Real.cos k))
      / ((1 - l) ^ 2 + 2 * l * (1 - Real.cos k))))
      = 2 * (a * (1 + l) * (1 - Real.cos k) / ((1 - l) ^ 2 + 2 * l * (1 - Real.cos k))) := by
    ring
  have e2 : 2 * a / (1 - l) ^ 2 * (2 * (1 - Real.cos k))
      = 2 * (2 * a * (1 - Real.cos k) / (1 - l) ^ 2) := by ring
  rw [e, e2]
  linarith

/-! ### The Lax row at zero rapidity -/

section Lax

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- **prop:window, first bound** (in the form of the proof of thm:lax-family): for the zero-rapidity row
`T_s` of a Lax family and `s` with `W_s ≥ κ`, `‖(1 - T_s(k)) e_k‖² ≤ (2γ_sW_s/κ) D_k²`. -/
theorem lax_window_e [NeZero n] (F : LaxData S ι) (hF1 : F.R1) {s : ℕ} (hs : 1 ≤ s)
    [Nonempty (ι s)] {y : Fin N → ℝ} (hy : y ≠ 0) (hκ : 0 < F.κ) (hγ : 0 ≤ F.γ s)
    (hWκ : F.κ ≤ F.W s) (k : ℝ) :
    ‖ek (S.V.act y) k - (laxGate F hF1 s hs 0).Tf k (ek (S.V.act y) k)‖ ^ 2
      ≤ 2 * F.γ s * F.W s / F.κ * Dk k ^ 2 := by
  have hqH := S.V.act_herm y
  have hq0 := S.V.act_ne_zero S.cV_pos y hy
  have hq := S.V.trace_act y
  have hchi := chi_pos hqH hq0
  have hW := (hF1 s hs).1
  have hC := chargeGate_lax F hF1 hs 0 y
  have hA := lax_A1 F hF1 hs 0 y
  have hl' : laxLam F s 0 = 1 - F.κ / F.W s := by
    unfold laxLam; simp
  have hl0 : 0 ≤ laxLam F s 0 := by
    rw [hl']; have := div_le_one_of_le₀ hWκ hW.le; linarith
  have hl1 : laxLam F s 0 < 1 := by
    rw [hl']; have := div_pos hκ hW; linarith
  have hnl : ‖((laxLam F s 0 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]; exact hl1
  have hin := (laxGate F hF1 s hs 0).inner_ek_Tf_ek hC hqH hq0 hq hnl k
  rw [hA] at hin
  have ha : ((chi (S.V.act y) : ℝ) : ℂ)⁻¹
      * ((chi (S.V.act y) * (F.κ * F.γ s / ((0 : ℝ) ^ 2 + F.W s)) : ℝ) : ℂ)
      = ((F.κ * F.γ s / F.W s : ℝ) : ℂ) := by
    have hc0 : ((chi (S.V.act y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hchi.ne'
    rw [show ((0 : ℝ) ^ 2 + F.W s) = F.W s by ring]
    push_cast
    field_simp
  rw [ha] at hin
  have hnorm := norm_sub_apply_sq_le _ ((laxGate F hF1 s hs 0).norm_Tf_le k) _
    (norm_ek hqH hq0 hq k)
  rw [hin] at hnorm
  have ha0 : 0 ≤ F.κ * F.γ s / F.W s := div_nonneg (mul_nonneg hκ.le hγ) hW.le
  have hre := re_window (F.κ * F.γ s / F.W s) (laxLam F s 0) k ha0 hl0 hl1
  refine hnorm.trans (hre.trans (le_of_eq ?_))
  rw [hl', show (1 : ℝ) - (1 - F.κ / F.W s) = F.κ / F.W s by ring]
  have hκ0 : F.κ ≠ 0 := hκ.ne'
  have hW0 : F.W s ≠ 0 := hW.ne'
  field_simp

/-- **prop:window, second bound** (in the form of the proof of thm:lax-family): for `s` with `W_s ≥ κ`,
`D_k ≠ 0` and `v ≥ 0`, `‖E_v(k)(1 - T_s(k)) x_k‖ ≤ √(2γ_sW_s/κ) v`. -/
theorem lax_window [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF2 : F.R2) {s : ℕ} (hs : 1 ≤ s)
    [Nonempty (ι s)] {y : Fin N → ℝ} (hy : y ≠ 0) (hκ : 0 < F.κ) (hγ : 0 ≤ F.γ s)
    (hWκ : F.κ ≤ F.W s) {k : ℝ} (hk : Dk k ≠ 0) {v : ℝ} (hv : 0 ≤ v) :
    ‖(bondOf S).Pk k (Set.Icc (-v) v) ((bondOf S).xk (S.V.act y) k
        - (laxGate F hF1 s hs 0).Tf k ((bondOf S).xk (S.V.act y) k))‖
      ≤ Real.sqrt (2 * F.γ s * F.W s / F.κ) * v := by
  have hqH := S.V.act_herm y
  have hq0 := S.V.act_ne_zero S.cV_pos y hy
  have hq := S.V.trace_act y
  have hW := (hF1 s hs).1
  have hw := (bondOf S).ward_fib (bondOf_conserves S y hy) hqH hq0 hq ((bondOf S).specRes_Pk k)
    (T := (laxGate F hF1 s hs 0).Tf k) (fun t => lax_Tf_Uf F hF1 hF2 hs 0 k t) hv
  have he := lax_window_e F hF1 hs hy hκ hγ hWκ k
  have hDk : 0 < Dk k := lt_of_le_of_ne (by unfold Dk; positivity) (Ne.symm hk)
  have hc : 0 ≤ 2 * F.γ s * F.W s / F.κ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hγ) hW.le) hκ.le
  have hE : ‖ek (S.V.act y) k - (laxGate F hF1 s hs 0).Tf k (ek (S.V.act y) k)‖
      ≤ Real.sqrt (2 * F.γ s * F.W s / F.κ) * Dk k := by
    calc _ = Real.sqrt (‖ek (S.V.act y) k
            - (laxGate F hF1 s hs 0).Tf k (ek (S.V.act y) k)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * F.γ s * F.W s / F.κ * Dk k ^ 2) := Real.sqrt_le_sqrt he
      _ = Real.sqrt (2 * F.γ s * F.W s / F.κ) * Dk k := by
          rw [Real.sqrt_mul hc, Real.sqrt_sq hDk.le]
  have h2 : Dk k * ‖(bondOf S).Pk k (Set.Icc (-v) v) ((bondOf S).xk (S.V.act y) k
        - (laxGate F hF1 s hs 0).Tf k ((bondOf S).xk (S.V.act y) k))‖
      ≤ Dk k * (Real.sqrt (2 * F.γ s * F.W s / F.κ) * v) := by
    refine hw.trans ?_
    calc v * ‖ek (S.V.act y) k - (laxGate F hF1 s hs 0).Tf k (ek (S.V.act y) k)‖
        ≤ v * (Real.sqrt (2 * F.γ s * F.W s / F.κ) * Dk k) := mul_le_mul_of_nonneg_left hE hv
      _ = Dk k * (Real.sqrt (2 * F.γ s * F.W s / F.κ) * v) := by ring
  exact le_of_mul_le_mul_left h2 hDk

/-- **The window constants from (R8)** (proof of thm:lax-family): there are `s₀ ≥ 1` and `C_W > 0` such that
for `s ≥ s₀`, `W_s ≥ κ` and `√(2γ_sW_s/κ) ≤ C_W s²`. -/
theorem lax_window_consts (F : LaxData S ι) (hF1 : F.R1) (hF8 : F.R8) (hκ : 0 < F.κ)
    (hγ : ∀ s, 0 ≤ F.γ s) :
    ∃ s0 : ℕ, ∃ CW : ℝ, 1 ≤ s0 ∧ 0 < CW ∧ ∀ s : ℕ, s0 ≤ s →
      F.κ ≤ F.W s ∧ Real.sqrt (2 * F.γ s * F.W s / F.κ) ≤ CW * (s : ℝ) ^ 2 := by
  obtain ⟨σ, Γ, C, hσ, hΓ, h8⟩ := hF8
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hM : 0 ≤ 2 * (Γ + |C|) * (σ ^ 2 + |C|) / F.κ := by
    have := abs_nonneg C
    have : 0 ≤ Γ + |C| := by linarith
    positivity
  refine ⟨⌈(|C| + F.κ) / σ ^ 2⌉₊ + 1, Real.sqrt (2 * (Γ + |C|) * (σ ^ 2 + |C|) / F.κ) + 1,
    by omega, by positivity, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := by omega
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsC : (|C| + F.κ) / σ ^ 2 ≤ s := by
    have h1 := Nat.le_ceil ((|C| + F.κ) / σ ^ 2)
    have h2 : ((⌈(|C| + F.κ) / σ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
    push_cast at h2
    linarith
  obtain ⟨hWs, hγs⟩ := h8 s hs1
  have hW0 := (hF1 s hs1).1
  have hγ0 := hγ s
  have habsW := abs_le.1 hWs
  have habsγ := abs_le.1 hγs
  have hCs : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hCs' : -(|C| * s) ≤ C * s := by
    have := neg_abs_le C
    nlinarith
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  constructor
  · have h1 : |C| + F.κ ≤ σ ^ 2 * s := by rwa [div_le_iff₀ hσ2, mul_comm] at hsC
    have h2 : 1 * F.κ ≤ (s : ℝ) * (σ ^ 2 * s - |C|) :=
      mul_le_mul hs1' (by linarith) hκ.le (by linarith)
    nlinarith
  · have hC0 := abs_nonneg C
    have hWle : F.W s ≤ (σ ^ 2 + |C|) * (s : ℝ) ^ 2 := by nlinarith
    have hγle : F.γ s ≤ (Γ + |C|) * (s : ℝ) ^ 2 := by nlinarith
    have hprod : 2 * F.γ s * F.W s / F.κ
        ≤ 2 * (Γ + |C|) * (σ ^ 2 + |C|) / F.κ * ((s : ℝ) ^ 2) ^ 2 := by
      have hm := mul_le_mul hγle hWle hW0.le (by nlinarith)
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    calc Real.sqrt (2 * F.γ s * F.W s / F.κ)
        ≤ Real.sqrt (2 * (Γ + |C|) * (σ ^ 2 + |C|) / F.κ * ((s : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (2 * (Γ + |C|) * (σ ^ 2 + |C|) / F.κ) * (s : ℝ) ^ 2 := by
          rw [Real.sqrt_mul hM, Real.sqrt_sq (by positivity)]
      _ ≤ (Real.sqrt (2 * (Γ + |C|) * (σ ^ 2 + |C|) / F.κ) + 1) * (s : ℝ) ^ 2 := by
          nlinarith

end Lax

end Kpz.Rows
