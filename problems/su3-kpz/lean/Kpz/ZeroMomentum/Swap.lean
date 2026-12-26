import Kpz.ZeroMomentum.Row

/-!
# The zero-wavevector inputs: `Kpz.ZeroMomentum.ChainZero` for the concrete chain

* `continuous_integral_Ik`: `k ↦ ∫ f dI_k` is continuous for bounded continuous `f`
  (weak continuity of `I_k`, lem:measures-everywhere; from `Kpz.Setting.continuous_IkP`).
* `defect_Tuf_ek`: `2(1 - Re⟨e_k, T_{s,u}(k) e_k⟩) = (γ_s/W)(1+λ) D_k²/|1-λz|²` (proof of kz:lem:row).
* `row_good`: **kz:lem:row** (eq. kz:eq:row) at every `k` with `D_k ≠ 0`, every
  `s ≥ 1`, real `u` and `h > 0`.
* `row_at`, `row_zero`: kz:eq:row at every `k`, in particular at `k = 0`, from `Bond.row_limit`.
* `chainZero`, `exists_concrete_chainZero`: the structure `Kpz.ZeroMomentum.ChainZero c (Kf d)` with `I = Ik q`,
  `S = Sk q`, `ct = ct q`; its fields `row0` (= `row_zero` at `u = (s+1)/2`), `X2_formula`
  (eq:X2-current-measure, from `Kpz.Chain.X2_eq_of_tendsto`) and `ct_neg`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal BoundedContinuousFunction

namespace Kpz.ZeroMomentum

open Kpz.Fibre Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Weak continuity of `I_k` in `k` (lem:measures-everywhere). -/
lemma continuous_integral_Ik (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (f : ℝ →ᵇ ℝ) : Continuous fun k => ∫ ω, f ω ∂(Ik q k) :=
  (swapBond d).continuous_integral_Ik (swap_conserves q) hqH hq0
    (by rw [iota_swap hqH hq0 hq]; norm_num) f

/-- `2(1 - Re⟨e_k, T_{s,u}(k) e_k⟩) = (γ_s/W)(1+λ) D_k²/|1-λz|²`, `z = e^{-ik}`, `λ = 1 - 1/W`
(proof of kz:lem:row). -/
lemma defect_Tuf_ek (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ}
    (hs : 1 ≤ s) (u k : ℝ) :
    2 * (1 - (⟪ek q k, (symGate s u).Tf k (ek q k)⟫_ℂ).re)
      = gam d s / Wu s u * ((1 + (1 - 1 / Wu s u)) * Dk k ^ 2)
        / ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2 := by
  have hin := inner_ek_Tuf hd hqH hq0 hq hs u k
  have hW := one_le_Wu hs u
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl, sub_nonneg, div_le_one (by linarith)]; exact hW
  have hl1 : l < 1 := by
    rw [hl]; have : 0 < 1 / Wu s u := by positivity
    linarith
  have hcs := Real.sin_sq_add_cos_sq k
  have hc1 : Real.cos k ≤ 1 := Real.cos_le_one k
  have hNge : (1 - l) ^ 2 ≤ 1 - 2 * l * Real.cos k + l ^ 2 := by nlinarith
  have hNpos : 0 < 1 - 2 * l * Real.cos k + l ^ 2 := lt_of_lt_of_le (by nlinarith) hNge
  have hN : ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2
      = 1 - 2 * l * Real.cos k + l ^ 2 := by
    rw [norm_one_sub_sq, Kpz.Dk_sq]; ring
  have hre : (⟪ek q k, (symGate s u).Tf k (ek q k)⟫_ℂ).re
      = 1 - gam d s / Wu s u * ((1 + l) * (1 - Real.cos k)
          / (1 - 2 * l * Real.cos k + l ^ 2)) := by
    rw [hin, ← hl, z_eq, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      re_frac l _ _ hcs hNpos]
    ring
  rw [hre, ← hl, hN, Kpz.Dk_sq]
  field_simp
  ring

/-- The denominator `|1 - λ e^{-ik}|` does not vanish for `0 ≤ λ < 1`. -/
lemma denominator_pos {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (k : ℝ) :
    0 < ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) fun h1 => ?_
  have hN2 := norm_one_sub_sq k l
  rw [← h1] at hN2
  nlinarith [mul_nonneg hl0 (sq_nonneg (Dk k)), sq_pos_of_pos (sub_pos.2 hl1)]

/-- `Bond.row_bound` for the permutation chain. -/
lemma swap_row_bound (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {k : ℝ} (hk : Dk k ≠ 0)
    {Φ : Kf d →L[ℂ] Kf d} (hΦ : ‖Φ‖ ≤ 1)
    (hcomm : ∀ t, Φ * (swapBond d).Uf t k = (swapBond d).Uf t k * Φ) {a b : ℝ} (hb : 0 ≤ b)
    (ha : a * Dk k ≤ ‖⟪xk q k, Φ (ek q k)⟫_ℂ‖)
    (he : 2 * (1 - (⟪ek q k, Φ (ek q k)⟫_ℂ).re) ≤ (b * Dk k) ^ 2) {h : ℝ} (hh : 0 < h) :
    a ≤ b * Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) := by
  rw [← xk_swap] at ha
  exact (swapBond d).row_bound swapBond_rv_h (swap_conserves q) hqH hq0 hq hk hΦ hcomm hb ha he hh

/-- **kz:lem:row** (eq. kz:eq:row) at a wavevector with `D_k ≠ 0`: for `s ≥ 1`,
real `u` and `h > 0`,
`2|u|γ_s/(W²|1-λe^{-ik}|) ≤ √((1+λ)γ_s/W)/|1-λe^{-ik}| I_k([-h,h])^{1/2} + ∫_{|ω|≥h} dI_k/|ω|`. -/
theorem row_good (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) {k : ℝ} (hk : Dk k ≠ 0) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2
        / ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          / ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
          * Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal)
        + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) := by
  have hW := one_le_Wu hs u
  have hW0 : 0 < Wu s u := by linarith
  have hγ := gam_nonneg d s
  have hov := overlap_fib hd hqH hq0 hq hs u k
  have hde := defect_Tuf_ek hd hqH hq0 hq hs u k
  rw [(hasSum_overlap d s u k hs).tsum_eq] at hov
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl, sub_nonneg, div_le_one (by linarith)]; exact hW
  have hl1 : l < 1 := by
    rw [hl]; have : 0 < 1 / Wu s u := by positivity
    linarith
  rw [← hl] at hov hde ⊢
  have hN := denominator_pos hl0 hl1 k
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ :=
    ⟨_, rfl⟩
  rw [← hNdef] at hde hN ⊢
  have hA0 : 0 ≤ (1 + l) * gam d s / Wu s u := by positivity
  have h1 : 2 * |u| * gam d s / Wu s u ^ 2 / N * Dk k
      = ‖⟪xk q k, (symGate s u).Tf k (ek q k)⟫_ℂ‖ := by
    rw [hov, norm_div,
      norm_mul, norm_mul, norm_z, norm_z_sub_one, ← hNdef, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg hγ,
      abs_of_pos (by positivity : 0 < Wu s u ^ 2)]
    ring
  have h2 : 2 * (1 - (⟪ek q k, (symGate s u).Tf k (ek q k)⟫_ℂ).re)
      = (Real.sqrt ((1 + l) * gam d s / Wu s u) / N * Dk k) ^ 2 := by
    rw [hde, mul_pow, div_pow, Real.sq_sqrt hA0]
    ring
  exact swap_row_bound hqH hq0 hq hk ((symGate s u).norm_Tf_le k) (fun t => Tf_Uf s u t k)
    (by positivity) h1.le h2.le hh

/-- The rapidity-row inequality at every real wavevector. -/
theorem row_at (hd : 2 ≤ d) (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          * Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal)
        + ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
          * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) := by
  have hW := one_le_Wu hs u
  have hW0 : 0 < Wu s u := by linarith
  have hr : ∀ᵐ k, _ := ae_Dk_ne_zero.mono fun k hk => row_good hd hqH hq0 hq hk hs u hh
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl, sub_nonneg, div_le_one (by linarith)]; exact hW
  have hl1 : l < 1 := by
    rw [hl]; have : 0 < 1 / Wu s u := by positivity
    linarith
  rw [← hl] at hr ⊢
  have hN := denominator_pos hl0 hl1
  have hc : Continuous fun k : ℝ => ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ := by
    fun_prop
  have H := (swapBond d).row_limit (swap_conserves q) hqH hq0
    (by rw [iota_swap hqH hq0 hq]; norm_num) (k₀ := k)
    (a := fun k => 2 * |u| * gam d s / Wu s u ^ 2
      / ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖)
    (b := fun k => Real.sqrt ((1 + l) * gam d s / Wu s u)
      / ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖)
    (continuous_const.div hc fun k => (hN k).ne').continuousAt
    (continuous_const.div hc fun k => (hN k).ne').continuousAt
    (div_nonneg (Real.sqrt_nonneg _) (hN k).le) hh hr
  change 2 * |u| * gam d s / Wu s u ^ 2
      / ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
    ≤ Real.sqrt ((1 + l) * gam d s / Wu s u)
      / ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
        * Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) at H
  have H' := mul_le_mul_of_nonneg_right H (hN k).le
  rw [div_mul_cancel₀ _ (hN k).ne'] at H'
  refine H'.trans (le_of_eq ?_)
  rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (hN k).ne', mul_comm (∫ _ in _, _ ∂_)]

/-- **kz:eq:row at `k = 0`**: for `s ≥ 1`, real `u` and `h > 0`,
`2|u|γ_s/W² ≤ √((1+λ)γ_s/W) I_0([-h,h])^{1/2} + |1-λ| ∫_{|ω|≥h} dI_0/|ω|`. -/
theorem row_zero (hd : 2 ≤ d) (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          * Real.sqrt ((Ik q 0 (Set.Icc (-h) h)).toReal)
        + |1 - (1 - 1 / Wu s u)| * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q 0) := by
  have H := row_at hd hqH hq0 hq 0 hs u hh
  rwa [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at H

/-- **The structure `Kpz.ZeroMomentum.ChainZero`** for `q` real diagonal with the row fields at every `k`:
the chain of `Kpz.Fibre.chain` with `row0` (kz:lem:row at `k = 0`, `u = (s+1)/2`),
`X2_formula` (eq:X2-current-measure) and `ct_neg` (lem:symmetries). -/
def chainZero {c : Consts} (hcd : c.d = d)
    (hrow : ∀ k : ℝ, RowFields c (Kf d) k (xk q k) (ek q k) (fun s => (symGate s 0).Tf k)
      (fun s r => (symGate s (r : ℝ)).Tf k))
    (hd : 2 ≤ d) (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) : ChainZero c (Kf d) where
  toChain := chain hrow hd hqH hq0 hq
  row0 := fun s h hs hh => by
    have e : gam c.d s = gam d s := by rw [hcd]
    rw [e]
    exact row_zero hd hqH hq0 hq hs (((s : ℝ) + 1) / 2) hh
  X2_formula := fun t _ =>
    (chain hrow hd hqH hq0 hq).X2_eq_of_tendsto t
      (((continuous_integral_Ik hqH hq0 hq (kernB t)).tendsto 0).mono_left
        nhdsWithin_le_nhds)
  ct_neg := ct_neg

/-- **The infinite permutation chain at zero wavevector.** There are constants `c` (depending only
on `d`) such that for every traceless Hermitian `q ≠ 0` there is a `Kpz.ZeroMomentum.ChainZero c (Kf d)` whose
measures and correlations are `Ik q`, `Sk q`, `ct q`. -/
theorem exists_concrete_chainZero (hd : 2 ≤ d) :
    ∃ c : Consts, c.d = d ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      ∃ X : ChainZero c (Kf d), X.I = Ik q ∧ X.S = Sk q ∧ X.ct = ct q := by
  obtain ⟨c, hcd, -, -, -, -, hrow⟩ := fibre_fields hd
  refine ⟨c, hcd, fun q hqH hq0 hq => ?_⟩
  obtain ⟨G, hG, hdiag, hreal, hne, htr⟩ := exists_real_diag hqH hq0 hq
  have hqH' : (G * q * Gᴴ)ᴴ = G * q * Gᴴ := conjTranspose_of_diag_real hdiag hreal
  refine ⟨chainZero hcd (hrow (G * q * Gᴴ) hdiag hreal hne htr) hd hqH' hne htr,
    ?_, ?_, ?_⟩
  · funext k; exact Ik_conj hG q k
  · funext k; exact Sk_conj hG q k
  · funext t x; exact ct_conj hG q t x

end Kpz.ZeroMomentum
