import Kpz.Fibre.Chain
import Kpz.ZeroMomentum.Split
import Kpz.Fibre.WardSym

/-!
# The zero-wavevector inputs: `Kpz.ZeroMomentum.ChainZero` for the concrete chain

* `continuous_integral_Ik`: `k ↦ ∫ f dI_k` is continuous for bounded continuous `f`
  (weak continuity of `I_k`, lem:measures-everywhere; from `Kpz.Setting.continuous_IkP`).
* `inner_Pk_Icc`: `⟨1_{[-h,h]}(K(k)) x_k, e_k⟩ = 0` when `D_k ≠ 0` (symmetry of `S_k` and
  the weak form of `K(k)e_k = c_k x_k`).
* `norm_sub_Tuf_ek_sq`: `‖(1 - T_{s,u}(k)) e_k‖² ≤ (γ_s/W)(1+λ) D_k²/|1-λz|²` (proof of kz:lem:row).
* `row_good`: **kz:lem:row** (eq. kz:eq:row) at every `k` with `D_k ≠ 0`, every
  `s ≥ 1`, real `u` and `h > 0`.
* `row_zero`: kz:eq:row at `k = 0`, by the portmanteau inequalities along `k → 0`.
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
    (hq : trace q = 0) (f : ℝ →ᵇ ℝ) : Continuous fun k => ∫ ω, f ω ∂(Ik q k) := by
  have hc := continuous_IkP hqH hq0 hq
  have h1 : Continuous fun k =>
      2 * ∫ ω, f ω ∂((IkP hqH hq0 hq k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun k₀ =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hc.tendsto k₀)) f)
  refine h1.congr fun k => ?_
  show 2 * ∫ ω, f ω ∂((2 : ℝ≥0∞)⁻¹ • Ik q k) = _
  rw [integral_smul_measure]
  simp

/-- `⟨1_{[-h,h]}(K(k)) x_k, e_k⟩ = 0` when `D_k ≠ 0`. -/
lemma inner_Pk_Icc (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) {k : ℝ} (hk : Dk k ≠ 0) (h : ℝ) :
    ⟪(swapBond d).Pk k (Set.Icc (-h) h) (xk q k), ek q k⟫_ℂ = 0 := by
  have hS := (swapBond d).specRes_Pk (d := d) k
  have hsm : hS.sm (ek q k) = Sk q k :=
    (hS.sm_eq_of_charFun (ek q k) (Sk q k)
      (fun t => by rw [(swapBond d).charFun_Sk hq]; exact ((swapBond d).inner_ek_Uf hq k t).symm)).symm
  refine hS.inner_proj_eq_zero ((swapBond d).uGroup_Uf k) (c := ck k) ?_
    (tendsto_weak_deriv_ek hqH hq0 hq k) ?_ measurableSet_Icc ?_
  · rw [← norm_ne_zero_iff, norm_ck]; exact hk
  · rw [hsm]; exact Sk_symm hqH hq0 hq k
  · intro ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩

lemma norm_sub_sq_le_of_contr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e y : E} (he : ‖e‖ = 1) (hy : ‖y‖ ≤ 1) : ‖e - y‖ ^ 2 ≤ 2 - 2 * (⟪e, y⟫_ℂ).re := by
  have h := _root_.norm_sub_sq (𝕜 := ℂ) e y
  have hre : RCLike.re ⟪e, y⟫_ℂ = (⟪e, y⟫_ℂ).re := rfl
  rw [he, hre] at h
  have h2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  linarith

/-- `‖(1 - T_{s,u}(k)) e_k‖² ≤ (γ_s/W)(1+λ) D_k²/|1-λz|²`, `z = e^{-ik}`, `λ = 1 - 1/W`
(proof of kz:lem:row). -/
lemma norm_sub_Tuf_ek_sq (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ}
    (hs : 1 ≤ s) (u k : ℝ) :
    ‖ek q k - (symGate s u).Tf k (ek q k)‖ ^ 2
      ≤ gam d s / Wu s u * ((1 + (1 - 1 / Wu s u)) * Dk k ^ 2)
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
  have hT : ‖(symGate s u).Tf k (ek q k)‖ ≤ 1 := by
    have := ((symGate s u).Tf k).le_opNorm (ek q k)
    rw [norm_ek hqH hq0 hq, mul_one] at this
    exact this.trans ((symGate s u).norm_Tf_le k)
  have hsq := norm_sub_sq_le_of_contr (norm_ek hqH hq0 hq (k := k)) hT
  rw [hre] at hsq
  rw [← hl, hN, Kpz.Dk_sq]
  refine hsq.trans (le_of_eq ?_)
  field_simp
  ring

/-- **kz:lem:row** (eq. kz:eq:row) at a wavevector with `D_k ≠ 0`: for `s ≥ 1`,
real `u` and `h > 0`,
`2|u|γ_s/W² ≤ √((1+λ)γ_s/W) I_k([-h,h])^{1/2} + |1-λe^{-ik}| ∫_{|ω|≥h} dI_k/|ω|`. -/
theorem row_good {c : Consts} {k : ℝ}
    (hrow : RowFields c (Kf d) k (xk q k) (ek q k) (fun s => (symGate s 0).Tf k)
      (fun s r => (symGate s (r : ℝ)).Tf k))
    (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (hk : Dk k ≠ 0) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          * Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal)
        + ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
          * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) := by
  have hsplit := (fibre hrow hd hqH hq0 hq hk).split (Ik_univ hqH hq0 hq k)
    (Dk_nonneg k) (Sk_ward hqH hq0 hq k) ((symGate s u).Tf k) ((symGate s u).norm_Tf_le k)
    (fun B hB => Tf_Pk s u k hB) hh (inner_Pk_Icc hqH hq0 hq hk h)
  change ‖⟪xk q k, (symGate s u).Tf k (ek q k)⟫_ℂ‖
    ≤ Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal) * ‖ek q k - (symGate s u).Tf k (ek q k)‖
      + Dk k * ∫ ω in {ω : ℝ | h < |ω|}, |ω|⁻¹ ∂(Ik q k) at hsplit
  have hW := one_le_Wu hs u
  have hW0 : 0 < Wu s u := by linarith
  have hγ := gam_nonneg d s
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl, sub_nonneg, div_le_one (by linarith)]; exact hW
  have hl1 : l < 1 := by
    rw [hl]; have : 0 < 1 / Wu s u := by positivity
    linarith
  have hDpos : 0 < Dk k := lt_of_le_of_ne (Dk_nonneg k) (Ne.symm hk)
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ :=
    ⟨_, rfl⟩
  have hN2 : N ^ 2 = (1 - l) ^ 2 + l * Dk k ^ 2 := by rw [hNdef, norm_one_sub_sq]
  have hN0 : 0 ≤ N := by rw [hNdef]; exact norm_nonneg _
  have hNpos : 0 < N := by
    rcases hN0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rw [← h1] at hN2
      nlinarith [mul_nonneg hl0 (sq_nonneg (Dk k)), sq_pos_of_pos (sub_pos.2 hl1)]
  -- the overlap
  have hov : ‖⟪xk q k, (symGate s u).Tf k (ek q k)⟫_ℂ‖ = 2 * |u| * gam d s / Wu s u ^ 2 * Dk k / N := by
    rw [overlap_fib hd hqH hq0 hq hs u k, (hasSum_overlap d s u k hs).tsum_eq, ← hl, norm_div,
      norm_mul, norm_mul, norm_z, norm_z_sub_one, ← hNdef, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg hγ,
      abs_of_pos (by positivity : 0 < Wu s u ^ 2)]
    ring
  -- the defect of `e_k`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt ((1 + l) * gam d s / Wu s u) := ⟨_, rfl⟩
  have hA0 : 0 ≤ (1 + l) * gam d s / Wu s u := by positivity
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have he : ‖ek q k - (symGate s u).Tf k (ek q k)‖ ≤ a * Dk k / N := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    have h1 := norm_sub_Tuf_ek_sq hd hqH hq0 hq hs u k
    rw [← hl, ← hNdef] at h1
    rw [div_pow, mul_pow, ha, Real.sq_sqrt hA0]
    refine h1.trans (le_of_eq ?_)
    ring
  -- the far part
  have hm : MeasurableSet {ω : ℝ | h ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint : IntegrableOn (fun ω : ℝ => |ω|⁻¹) {ω : ℝ | h ≤ |ω|} (Ik q k) :=
    (integrable_const h⁻¹).integrableOn.mono'
      (continuous_abs.measurable.inv.aestronglyMeasurable.restrict)
      ((ae_restrict_iff' hm).mpr (ae_of_all _ fun ω hω => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
        exact inv_anti₀ hh hω))
  have hR : ∫ ω in {ω : ℝ | h < |ω|}, |ω|⁻¹ ∂(Ik q k)
      ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) :=
    setIntegral_mono_set hint (ae_of_all _ fun ω => inv_nonneg.mpr (abs_nonneg ω))
      (Filter.Eventually.of_forall (fun ω (hω : h < |ω|) => (le_of_lt hω : h ≤ |ω|)))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal) := ⟨_, rfl⟩
  have hΨ0 : 0 ≤ Ψ := by rw [hΨ]; exact Real.sqrt_nonneg _
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * |u| * gam d s / Wu s u ^ 2 := ⟨_, rfl⟩
  rw [← hl, ← ha, ← hΨ, ← hNdef, ← hRdef, ← hG]
  rw [hov, ← hΨ, ← hG] at hsplit
  rw [← hRdef] at hR
  have h5 : G * Dk k / N ≤ Ψ * (a * Dk k / N) + Dk k * R :=
    hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left he hΨ0)
      (mul_le_mul_of_nonneg_left hR hDpos.le))
  have h6 : G * Dk k ≤ (a * Ψ + N * R) * Dk k := by
    have h7 := mul_le_mul_of_nonneg_right h5 hNpos.le
    have e1 : G * Dk k / N * N = G * Dk k := by field_simp
    have e2 : (Ψ * (a * Dk k / N) + Dk k * R) * N = (a * Ψ + N * R) * Dk k := by
      field_simp
    rwa [e1, e2] at h7
  exact le_of_mul_le_mul_right h6 hDpos

/-- `D_k ≠ 0` for `k ≠ 0` near `0`. -/
lemma eventually_Dk_ne_zero : ∀ᶠ k in 𝓝[≠] (0 : ℝ), Dk k ≠ 0 := by
  have h1 : ∀ᶠ k in 𝓝 (0 : ℝ), |k| < 1 := by
    have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
    exact this
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds h1]
    with k hk hk1
  have hk0 : k ≠ 0 := hk
  intro hz
  unfold Dk at hz
  have hs0 : Real.sin (k / 2) = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · norm_num at h
    · exact abs_eq_zero.1 h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs0
  have hn0 : n = 0 := by
    by_contra hne
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h3 : Real.pi ≤ |(n : ℝ) * Real.pi| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    rw [hn, abs_div, abs_two] at h3
    linarith [Real.pi_gt_three]
  rw [hn0] at hn
  simp at hn
  exact hk0 (by linarith)

/-- **kz:eq:row at `k = 0`**: for `s ≥ 1`, real `u` and `h > 0`,
`2|u|γ_s/W² ≤ √((1+λ)γ_s/W) I_0([-h,h])^{1/2} + |1-λ| ∫_{|ω|≥h} dI_0/|ω|`. -/
theorem row_zero {c : Consts}
    (hrow : ∀ k : ℝ, RowFields c (Kf d) k (xk q k) (ek q k) (fun s => (symGate s 0).Tf k)
      (fun s r => (symGate s (r : ℝ)).Tf k))
    (hd : 2 ≤ d) (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          * Real.sqrt ((Ik q 0 (Set.Icc (-h) h)).toReal)
        + |1 - (1 - 1 / Wu s u)| * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q 0) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt ((1 + l) * gam d s / Wu s u) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  obtain ⟨Ψ₀, hΨ₀⟩ : ∃ Ψ₀ : ℝ, Ψ₀ = (Ik q 0 (Set.Icc (-h) h)).toReal := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q 0) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * |u| * gam d s / Wu s u ^ 2 := ⟨_, rfl⟩
  rw [← hl, ← ha, ← hΨ₀, ← hR₀, ← hG]
  by_contra hcon
  rw [not_le] at hcon
  -- a margin `δ > 0`
  have hcont : Continuous fun δ : ℝ => a * Real.sqrt (Ψ₀ + δ) + (|1 - l| + δ) * (R₀ + δ) :=
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).add
      ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id))
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), a * Real.sqrt (Ψ₀ + δ) + (|1 - l| + δ) * (R₀ + δ) < G :=
    (hcont.tendsto 0).eventually (gt_mem_nhds (by simpa using hcon))
  obtain ⟨δ, hδG, hδ⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  -- eventually along `k → 0`, `k ≠ 0`
  have hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ ω, f ω ∂(Ik q k)) (𝓝[≠] 0)
      (𝓝 (∫ ω, f ω ∂(Ik q 0))) := fun f =>
    ((continuous_integral_Ik hqH hq0 hq f).tendsto 0).mono_left nhdsWithin_le_nhds
  have e1 := eventually_real_Icc_le hw h hδ0
  have e2 := eventually_setIntegral_inv_le hw hh hδ0
  have e3 : ∀ᶠ k : ℝ in 𝓝[≠] (0 : ℝ),
      ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ < |1 - l| + δ := by
    have hc : Continuous fun k : ℝ => ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ := by
      fun_prop
    have h0 : ‖1 - (l : ℂ) * Complex.exp (-((0 : ℝ) : ℂ) * Complex.I)‖ = |1 - l| := by
      rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := (hc.tendsto 0).eventually (gt_mem_nhds (show
      ‖1 - (l : ℂ) * Complex.exp (-((0 : ℝ) : ℂ) * Complex.I)‖ < |1 - l| + δ by
        rw [h0]; linarith))
    exact eventually_nhdsWithin_of_eventually_nhds this
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (e1.and (e2.and (e3.and eventually_Dk_ne_zero))).exists
  have hrk := row_good (hrow k) hd hqH hq0 hq hk4 hs u hh
  rw [← hl, ← ha, ← hG] at hrk
  rw [← hΨ₀] at hk1
  rw [← hR₀] at hk2
  have hRk0 : 0 ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) :=
    integral_nonneg fun ω => inv_nonneg.mpr (abs_nonneg ω)
  have h1 : a * Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal) ≤ a * Real.sqrt (Ψ₀ + δ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk1) ha0
  have h2 : ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
        * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) ≤ (|1 - l| + δ) * (R₀ + δ) :=
    mul_le_mul hk3.le hk2 hRk0 (by positivity)
  linarith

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
    exact row_zero hrow hd hqH hq0 hq hs (((s : ℝ) + 1) / 2) hh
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
