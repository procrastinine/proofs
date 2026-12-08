import Kpz.LaxChain.FreqMoments

/-!
# thm:freq-moments(i),(iv) and cor:freq-tail(i)–(iii) for a Lax family

For `LChain` (thm:lax-family), with the floor constant
`b = (2/3)^{3/2}Γ√κ/σ²` of eq:lf-floor in place of `b_d`. Throughout, `ε = D_k^{3/2}` (written
`√D_k³`), `L = log(1/D_k)` and `h_k = ε e^{AΦ(L)}` with the constant `A` of
`freq_moments_iv_sharp`. "For all small `k ≠ 0`" is written as "whenever `0 < D_k ≤ D₀`", uniformly
in the chain.

* `tail_probability` (cor:freq-tail(i)): `S_k{|ω| ≥ h} ≤ C D_k² h^{-4/3} e^{CΦ(log(1/h))}` for
  `0 < h ≤ e^{-1}`.
* `tail_decay`, `quantile_bound` (cor:freq-tail(ii)): `S_k{|ω| ≥ D_k^{3/2-δ}} → 0`, and
  `S_k{|ω| ≤ D_k^{3/2-δ}} ≥ q` for small `k`, i.e. the `q`-quantile of `|ω|` under `S_k` is at most
  `D_k^{3/2-δ}`.
* `freq_moments_iv_band` (thm:freq-moments(iv), second claim):
  `S_k{aε < |ω| < h_k} ≥ ((b - a)/2) e^{-AΦ(L)}` for `0 < a < b`.
* `freq_moments_i` (thm:freq-moments(i)): `∫_{0<|ω|<D_k^{3/2-δ}} |ω| dS_k ≥ (b - η) ε` for every
  `η > 0` and small `k`, i.e. the `liminf` of `D_k^{-3/2}` times the integral is at least `b`.
* `freq_tail_iii` (cor:freq-tail(iii)): `D_k^{-β} S_k{aε < |ω| < D_k^{3/2-δ}} → ∞`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal

namespace Kpz.LaxChain

/-- **cor:freq-tail(i)**: there is `C ≥ 0` with
`S_k{|ω| ≥ h} ≤ C D_k² h^{-4/3} e^{CΦ(log(1/h))}` for every `k` and `0 < h ≤ e^{-1}`. -/
theorem tail_probability (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k h : ℝ), 0 < h → h ≤ Real.exp (-1) →
      ((X.S k) {ω : ℝ | h ≤ |ω|}).toReal
        ≤ C * Dk k ^ 2 * h ^ (-(4 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / h))) := by
  obtain ⟨C, hC, T⟩ := first_tail c
  refine ⟨C, hC, ?_⟩
  intro H _ _ _ X k h hp he
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Real.log (1 / h) := ⟨_, rfl⟩
  have hh : Real.exp (-ℓ) = h := by
    rw [hℓdef, one_div, Real.log_inv, neg_neg, Real.exp_log hp]
  have hℓ : 1 ≤ ℓ := by
    rw [← hh, Real.exp_le_exp] at he
    linarith
  have := X.S_prob k
  have hi := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have hm : MeasurableSet {ω : ℝ | h ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hu := T H X k ℓ hℓ
  rw [hh] at hu
  have hl : ((X.S k) {ω : ℝ | h ≤ |ω|}).toReal * h ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω| ∂X.S k := by
    calc _ = ∫ _ in {ω : ℝ | h ≤ |ω|}, h ∂X.S k := by
            rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm
            (fun _ hw => hw)
  have hr : h ^ (-(4 : ℝ) / 3) * Real.exp (C * Phi ℓ) * h = Real.exp (ℓ / 3 + C * Phi ℓ) := by
    conv_lhs => rw [← hh, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [← hℓdef]
  apply le_of_mul_le_mul_right _ hp
  calc _ ≤ C * Dk k ^ 2 * Real.exp (ℓ / 3 + C * Phi ℓ) := hl.trans hu
    _ = _ := by rw [← hr]; ring

/-- `D = e^{-L}` for `L = log(1/D)`. -/
lemma Dk_eq_exp_log {k : ℝ} (hD : 0 < Dk k) : Dk k = Real.exp (-Real.log (1 / Dk k)) := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hD]

/-- `0 < D_k ≤ e^{-L₀}` gives `L₀ ≤ log(1/D_k)`. -/
lemma le_log_of_Dk_le {k L₀ : ℝ} (hD : 0 < Dk k) (h : Dk k ≤ Real.exp (-L₀)) :
    L₀ ≤ Real.log (1 / Dk k) := by
  rw [Dk_eq_exp_log hD, Real.exp_le_exp] at h
  linarith

/-- **cor:freq-tail(ii)**, first claim: for `0 < δ < 3/2`,
`S_k{|ω| ≥ D_k^{3/2-δ}} → 0` as `k → 0`, uniformly in the chain. -/
theorem tail_decay (c : LConsts) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      ((X.S k) {ω : ℝ | Dk k ^ (3 / 2 - δ) ≤ |ω|}).toReal ≤ ε := by
  obtain ⟨C, hC, hT⟩ := tail_probability c
  obtain ⟨Lo, hLo⟩ := Phi_little_o (ε := 2 * δ / 3 / (2 * C + 1)) (by positivity)
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 3 / 2 - δ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; linarith
  have hs2 : s ≤ 2 := by rw [hs_def]; linarith
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ,
      L₀ = max (max 1 (1 / s)) (max Lo (3 * C / (2 * δ * ε))) := ⟨_, rfl⟩
  refine ⟨Real.exp (-L₀), Real.exp_pos _, ?_⟩
  intro H _ _ _ X k hD0 hD1
  rw [← hs_def]
  have hLL₀ := le_log_of_Dk_le hD0 hD1
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / Dk k) := ⟨_, rfl⟩
  rw [← hL] at hLL₀
  have hDL : Dk k = Real.exp (-L) := hL ▸ Dk_eq_exp_log hD0
  have hL1 : 1 ≤ L := by
    rw [hL₀] at hLL₀; exact (le_max_left _ _).trans ((le_max_left _ _).trans hLL₀)
  have hLs : 1 / s ≤ L := by
    rw [hL₀] at hLL₀; exact (le_max_right _ _).trans ((le_max_left _ _).trans hLL₀)
  have hLo' : Lo ≤ L := by
    rw [hL₀] at hLL₀; exact (le_max_left _ _).trans ((le_max_right _ _).trans hLL₀)
  have hLC : 3 * C / (2 * δ * ε) ≤ L := by
    rw [hL₀] at hLL₀; exact (le_max_right _ _).trans ((le_max_right _ _).trans hLL₀)
  have hsL : 1 ≤ s * L := by
    rw [div_le_iff₀ hs] at hLs; linarith
  have hh : Dk k ^ s = Real.exp (-(s * L)) := by
    rw [hDL, ← Real.exp_mul]; congr 1; ring
  have hhpos : 0 < Dk k ^ s := Real.rpow_pos_of_pos hD0 _
  have hhe : Dk k ^ s ≤ Real.exp (-1) := by rw [hh, Real.exp_le_exp]; linarith
  have h' := hT H X k _ hhpos hhe
  have hE : Real.log (1 / Dk k ^ s) = s * L := by
    rw [hh, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
  have hP : Phi (s * L) ≤ 2 * Phi L :=
    (Phi_mono (by positivity) (by nlinarith)).trans (Phi_two_mul (by linarith))
  refine h'.trans ?_
  rw [hE, hh, hDL]
  calc C * Real.exp (-L) ^ 2 * Real.exp (-(s * L)) ^ (-(4 : ℝ) / 3) * Real.exp (C * Phi (s * L))
      = C * Real.exp (-(4 * δ / 3) * L + C * Phi (s * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_mul]
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        rw [hs_def]; push_cast; ring
    _ ≤ C * Real.exp (-(2 * δ / 3 * L)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        have hΦo := hLo L hLo'
        have a1 := mul_le_mul_of_nonneg_left hP hC
        have a2 : 2 * C * Phi L ≤ 2 * δ / 3 * L := by
          have := mul_le_mul_of_nonneg_left hΦo (by positivity : (0 : ℝ) ≤ 2 * C)
          calc 2 * C * Phi L ≤ 2 * C * (2 * δ / 3 / (2 * C + 1) * L) := this
            _ = (2 * C / (2 * C + 1)) * (2 * δ / 3 * L) := by field_simp
            _ ≤ 1 * (2 * δ / 3 * L) :=
                mul_le_mul_of_nonneg_right (by rw [div_le_one (by linarith)]; linarith)
                  (by positivity)
            _ = _ := one_mul _
        linarith
    _ ≤ C * (1 / (1 + 2 * δ / 3 * L)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_inv (by positivity)) hC
    _ ≤ ε := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hLC
        nlinarith

/-- **cor:freq-tail(ii)**, second claim: for `0 < δ < 3/2` and `q < 1`,
`S_k{|ω| ≤ D_k^{3/2-δ}} ≥ q` for all small `k ≠ 0`; equivalently the `q`-quantile
`Q_q(k) = inf{v ≥ 0 : S_k{|ω| ≤ v} ≥ q}` is at most `D_k^{3/2-δ}`. -/
theorem quantile_bound (c : LConsts) {δ q : ℝ} (hδ : 0 < δ) (hδ' : δ < 3 / 2) (hq : q < 1) :
    ∃ D₀ : ℝ, 0 < D₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      q ≤ ((X.S k) {ω : ℝ | |ω| ≤ Dk k ^ (3 / 2 - δ)}).toReal := by
  obtain ⟨D₀, hD₀, h⟩ := tail_decay c hδ hδ' (sub_pos.mpr hq)
  refine ⟨D₀, hD₀, fun H _ _ _ X k hD0 hD1 => ?_⟩
  have := X.S_prob k
  have ht := h H X k hD0 hD1
  obtain ⟨v, hv⟩ : ∃ v, v = Dk k ^ (3 / 2 - δ) := ⟨_, rfl⟩
  rw [← hv] at ht ⊢
  have hw : MeasurableSet {ω : ℝ | |ω| < v} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hcompl : {ω : ℝ | |ω| < v}ᶜ = {ω : ℝ | v ≤ |ω|} := by ext; simp
  have hs := measureReal_compl (μ := X.S k) hw
  rw [hcompl] at hs
  have hmono := measureReal_mono (μ := X.S k)
    (show {ω : ℝ | |ω| < v} ⊆ {ω : ℝ | |ω| ≤ v} from fun x h => show |x| ≤ v from
      (show |x| < v from h).le)
  simp only [Measure.real] at hs hmono
  simp only [measure_univ, ENNReal.toReal_one] at hs
  linarith

/-- If a probability measure gives `|ω|` first moment at least `((b+a)/2)ε` on `|ω| < εW`, then
the band `aε < |ω| < εW` has mass at least `(b-a)/(2W)` (the last step of the proof of
thm:freq-moments(iv)). -/
lemma window_band {μ : Measure ℝ} [IsProbabilityMeasure μ] (hi : Integrable abs μ)
    {b a ε W : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hW : 0 < W)
    (hl : ((b + a) / 2) * ε ≤ ∫ ω in {ω : ℝ | |ω| < ε * W}, |ω| ∂μ) :
    (b - a) / 2 / W ≤ (μ {ω : ℝ | a * ε < |ω| ∧ |ω| < ε * W}).toReal := by
  obtain ⟨L, hLdef⟩ : ∃ L : Set ℝ, L = {ω : ℝ | |ω| < ε * W} := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Set ℝ, B = {ω : ℝ | a * ε < |ω| ∧ |ω| < ε * W} := ⟨_, rfl⟩
  rw [← hLdef] at hl
  rw [← hBdef]
  have hmL : MeasurableSet L := hLdef ▸ measurableSet_lt continuous_abs.measurable measurable_const
  have hmB : MeasurableSet B := hBdef ▸
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have hsub : B ⊆ L := fun x h => by rw [hBdef] at h; rw [hLdef]; exact h.2
  have hs := setIntegral_sdiff hmB hi.integrableOn hsub (μ := μ)
  have hu : ∫ ω in L \ B, |ω| ∂μ ≤ a * ε := by
    calc _ ≤ ∫ _ in L \ B, a * ε ∂μ :=
          setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
            (hmL.diff hmB) (fun x hx => by
              rw [hLdef, hBdef] at hx
              exact le_of_not_gt (fun h => hx.2 ⟨h, hx.1⟩))
      _ ≤ _ := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (mul_nonneg ha hε.le)
            (by simpa [Measure.real] using measureReal_le_one (μ := μ) (s := L \ B))
  have hu' : ∫ ω in B, |ω| ∂μ ≤ (μ B).toReal * (ε * W) := by
    calc _ ≤ ∫ _ in B, ε * W ∂μ :=
          setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hmB
            (fun x hx => by rw [hBdef] at hx; exact hx.2.le)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl
  apply (div_le_iff₀ hW).mpr
  apply le_of_mul_le_mul_right _ hε
  linarith

/-- **thm:freq-moments(iv)**, second claim: with `A` as in
`freq_moments_iv_sharp`, for each `0 < a < b` there is `D₀ > 0` such that
`S_k{aε < |ω| < h_k} ≥ ((b-a)/2) e^{-AΦ(L)}` whenever `0 < D_k ≤ D₀`. -/
theorem freq_moments_iv_band (c : LConsts) : ∃ A : ℝ, 0 ≤ A ∧ ∀ a : ℝ, 0 < a → a < c.bL →
    ∃ D₀ : ℝ, 0 < D₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      (c.bL - a) / 2 * Real.exp (-(A * Phi (Real.log (1 / Dk k)))) ≤
        ((X.S k) {ω : ℝ | a * Real.sqrt (Dk k) ^ 3 < |ω| ∧
          |ω| < Real.sqrt (Dk k) ^ 3 * Real.exp (A * Phi (Real.log (1 / Dk k)))}).toReal := by
  obtain ⟨A, hA, hsharp⟩ := freq_moments_iv_sharp c
  refine ⟨A, hA, fun a ha hab => ?_⟩
  obtain ⟨D₀, hD₀, h⟩ := hsharp ((c.bL - a) / 2) (by linarith)
  refine ⟨D₀, hD₀, fun H _ _ _ X k hD0 hD1 => ?_⟩
  have := X.S_prob k
  have hl := h H X k hD0 hD1
  have hε : 0 < Real.sqrt (Dk k) ^ 3 := pow_pos (Real.sqrt_pos.mpr hD0) 3
  have hb := window_band (integrable_abs_of_ward (X.I_univ k) (X.ward k)) hε ha.le
    (Real.exp_pos (A * Phi (Real.log (1 / Dk k)))) (b := c.bL)
    (by convert hl using 2; ring)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact hb

/-- `h_k ≤ D_k^{3/2-δ}` once `AΦ(L) ≤ δL`. -/
lemma window_le_rpow {k A δ : ℝ} (hD : 0 < Dk k)
    (h : A * Phi (Real.log (1 / Dk k)) ≤ δ * Real.log (1 / Dk k)) :
    Real.sqrt (Dk k) ^ 3 * Real.exp (A * Phi (Real.log (1 / Dk k))) ≤ Dk k ^ (3 / 2 - δ) := by
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / Dk k) := ⟨_, rfl⟩
  rw [← hL] at h ⊢
  have hDL : Dk k = Real.exp (-L) := hL ▸ Dk_eq_exp_log hD
  rw [hDL, sqrt_exp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_mul, Real.exp_le_exp]
  push_cast
  linarith

/-- **thm:freq-moments(i)**: for `δ > 0` and `η > 0`,
`∫_{0<|ω|<D_k^{3/2-δ}} |ω| dS_k ≥ (b - η) D_k^{3/2}` for all small `k ≠ 0`, uniformly in the
chain; that is, `liminf_{k→0} D_k^{-3/2} ∫_{0<|ω|<D_k^{3/2-δ}} |ω| dS_k ≥ b`. -/
theorem freq_moments_i (c : LConsts) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ D₀ : ℝ, 0 < D₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      (c.bL - η) * Real.sqrt (Dk k) ^ 3 ≤
        ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < Dk k ^ (3 / 2 - δ)}, |ω| ∂(X.S k) := by
  obtain ⟨A, hA, hsharp⟩ := freq_moments_iv_sharp c
  obtain ⟨D₁, hD₁, h⟩ := hsharp η hη
  obtain ⟨Lo, hLo⟩ := Phi_little_o (ε := δ / (A + 1)) (by positivity)
  refine ⟨min D₁ (Real.exp (-max Lo 0)), lt_min hD₁ (Real.exp_pos _),
    fun H _ _ _ X k hD0 hD1 => ?_⟩
  have := X.S_prob k
  have hl := h H X k hD0 (hD1.trans (min_le_left _ _))
  have hLL := le_log_of_Dk_le hD0 (hD1.trans (min_le_right _ _))
  have hΦ := hLo _ ((le_max_left _ _).trans hLL)
  have hL0 : 0 ≤ Real.log (1 / Dk k) := (le_max_right _ _).trans hLL
  have hw : A * Phi (Real.log (1 / Dk k)) ≤ δ * Real.log (1 / Dk k) := by
    have h1 := mul_le_mul_of_nonneg_left hΦ hA
    have h2 : A * (δ / (A + 1) * Real.log (1 / Dk k))
        = A / (A + 1) * (δ * Real.log (1 / Dk k)) := by ring
    have h3 : A / (A + 1) * (δ * Real.log (1 / Dk k)) ≤ δ * Real.log (1 / Dk k) :=
      mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    linarith
  have hle := window_le_rpow hD0 hw
  have hi := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  refine hl.trans ?_
  have hmt : MeasurableSet {ω : ℝ | |ω| < Dk k ^ (3 / 2 - δ)} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hzero : ∫ ω in {ω : ℝ | |ω| < Dk k ^ (3 / 2 - δ)}, |ω| ∂(X.S k)
      = ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < Dk k ^ (3 / 2 - δ)}, |ω| ∂(X.S k) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmt
      (fun x (hx : 0 < |x| ∧ |x| < Dk k ^ (3 / 2 - δ)) => hx.2) (fun x hx => by
        have h0 : ¬ (0 < |x|) := fun h => hx.2 ⟨h, hx.1⟩
        exact le_antisymm (not_lt.mp h0) (abs_nonneg x))
  rw [← hzero]
  refine setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall fun x => abs_nonneg x) (Eventually.of_forall fun x hx => ?_)
  exact lt_of_lt_of_le hx hle

/-- **cor:freq-tail(iii)**: for `0 < a < b`, `δ > 0`, `β > 0` and every `M`,
`D_k^{-β} S_k{aD_k^{3/2} < |ω| < D_k^{3/2-δ}} ≥ M` for all small `k ≠ 0`, uniformly in the chain. -/
theorem freq_tail_iii (c : LConsts) {a δ β : ℝ} (ha : 0 < a) (hab : a < c.bL) (hδ : 0 < δ)
    (hβ : 0 < β) (M : ℝ) :
    ∃ D₀ : ℝ, 0 < D₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      M ≤ Dk k ^ (-β) * ((X.S k) {ω : ℝ | a * Real.sqrt (Dk k) ^ 3 < |ω| ∧
        |ω| < Dk k ^ (3 / 2 - δ)}).toReal := by
  obtain ⟨A, hA, hband⟩ := freq_moments_iv_band c
  obtain ⟨D₁, hD₁, h⟩ := hband a ha hab
  obtain ⟨K, hK⟩ : ∃ K, K = (c.bL - a) / 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; linarith
  obtain ⟨Lo, hLo⟩ := Phi_little_o (ε := min δ (β / 2) / (A + 1)) (by positivity)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = max (max Lo 0) (2 * M / (K * β)) := ⟨_, rfl⟩
  refine ⟨min D₁ (Real.exp (-L₀)), lt_min hD₁ (Real.exp_pos _),
    fun H _ _ _ X k hD0 hD1 => ?_⟩
  have := X.S_prob k
  have hb := h H X k hD0 (hD1.trans (min_le_left _ _))
  rw [← hK] at hb
  have hLL := le_log_of_Dk_le hD0 (hD1.trans (min_le_right _ _))
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / Dk k) := ⟨_, rfl⟩
  rw [← hL] at hb hLL
  have hDL : Dk k = Real.exp (-L) := hL ▸ Dk_eq_exp_log hD0
  have hLo' : Lo ≤ L := by
    rw [hL₀] at hLL; exact (le_max_left _ _).trans ((le_max_left _ _).trans hLL)
  have hL0 : 0 ≤ L := by
    rw [hL₀] at hLL; exact (le_max_right _ _).trans ((le_max_left _ _).trans hLL)
  have hLM : 2 * M / (K * β) ≤ L := by rw [hL₀] at hLL; exact (le_max_right _ _).trans hLL
  have hΦ := hLo L hLo'
  have hAΦ : A * Phi L ≤ min δ (β / 2) * L := by
    have h1 := mul_le_mul_of_nonneg_left hΦ hA
    have h2 : A * (min δ (β / 2) / (A + 1) * L) = A / (A + 1) * (min δ (β / 2) * L) := by ring
    have h3 : A / (A + 1) * (min δ (β / 2) * L) ≤ min δ (β / 2) * L :=
      mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    linarith
  have hAδ : A * Phi L ≤ δ * L :=
    hAΦ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0)
  have hAβ : A * Phi L ≤ β / 2 * L :=
    hAΦ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0)
  -- the band up to `h_k` lies in the band up to `D_k^{3/2-δ}`
  have hle := window_le_rpow hD0 (hL ▸ hAδ)
  rw [← hL] at hle
  have hmono : ((X.S k) {ω : ℝ | a * Real.sqrt (Dk k) ^ 3 < |ω| ∧
      |ω| < Real.sqrt (Dk k) ^ 3 * Real.exp (A * Phi L)}).toReal
      ≤ ((X.S k) {ω : ℝ | a * Real.sqrt (Dk k) ^ 3 < |ω| ∧ |ω| < Dk k ^ (3 / 2 - δ)}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩)
  have hpow : Dk k ^ (-β) = Real.exp (β * L) := by
    rw [hDL, ← Real.exp_mul]; congr 1; ring
  rw [hpow]
  have hexp : K * (1 + β / 2 * L) ≤ Real.exp (β * L) * (K * Real.exp (-(A * Phi L))) := by
    rw [← mul_assoc, mul_comm (Real.exp _) K, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hK0.le
    have e1 : β / 2 * L ≤ β * L + -(A * Phi L) := by linarith
    calc 1 + β / 2 * L = β / 2 * L + 1 := by ring
      _ ≤ Real.exp (β / 2 * L) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr e1
  have hM : M ≤ K * (1 + β / 2 * L) := by
    rw [div_le_iff₀ (by positivity)] at hLM
    nlinarith
  calc M ≤ Real.exp (β * L) * (K * Real.exp (-(A * Phi L))) := hM.trans hexp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb.trans hmono) (Real.exp_pos _).le

end Kpz.LaxChain
