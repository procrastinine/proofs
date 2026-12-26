import Kpz.LaxChain.FreqMoments

/-!
# The transfer through one bond: lem:Xp-formula (p = 1), thm:spatial (p = 1), thm:bond bounds,
# cor:second-moment

`X₁(t) = Σ_x |x| c_t(x)`, `X₂(t) = Σ_x x² c_t(x)` and `C(k,t) = Σ_x cos(kx) c_t(x)`
(sec:spreading, cor:second-moment), for an `LChain` (thm:lax-family) and for a chain of Part I.

* The kernel `(1 - cos y)/y²` and `a₁ = ∫_0^∞ (1 - cos y) y⁻² dy ∈ [43/96, 4π]`.
* `Xp_formula` (lem:Xp-formula with `p = 1`): `a₁ X₁(t) = ∫_0^∞ (1 - C(k,t)) k⁻² dk`.
* `bond_exp`, `bond` (thm:bond; thm:spatial with `p = 1`):
  `c t^{2/3} e^{-CΦ(log t)} ≤ X₁(t) ≤ C t^{2/3} e^{CΦ(log t)}` for `t ≥ t₀`.
* `tendsto_X2`, `second_moment` (cor:second-moment):
  `X₂(t) ≤ C t^{4/3} e^{CΦ(log t)}` for `t ≥ e`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Kpz

/-! ### The kernel `(1 - cos y)/y²` -/

/-- `(1 - cos y)/y²` (with the Lean convention `y/0 = 0` at `y = 0`). -/
def ker (y : ℝ) : ℝ := (1 - Real.cos y) / y ^ 2

lemma ker_nonneg (y : ℝ) : 0 ≤ ker y :=
  div_nonneg (by linarith [Real.cos_le_one y]) (sq_nonneg y)

lemma ker_le (y : ℝ) : ker y ≤ 4 * (1 + y ^ 2)⁻¹ := by
  unfold ker
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy2 : 0 < y ^ 2 := by positivity
  have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have h2 : 1 - Real.cos y ≤ 2 := by linarith [Real.neg_one_le_cos y]
  have h3 := mul_le_mul_of_nonneg_right h2 hy2.le
  rw [div_le_iff₀ hy2, show 4 * (1 + y ^ 2)⁻¹ * y ^ 2 = 4 * y ^ 2 / (1 + y ^ 2) by ring,
    le_div_iff₀ (by positivity)]
  nlinarith

lemma measurable_ker : Measurable ker := by
  unfold ker; fun_prop

lemma integrable_ker : Integrable ker :=
  (integrable_inv_one_add_sq.const_mul 4).mono' measurable_ker.aestronglyMeasurable
    (ae_of_all _ (fun y => by rw [Real.norm_of_nonneg (ker_nonneg y)]; exact ker_le y))

/-- `a₁ = ∫_0^∞ (1 - cos y) y⁻² dy` (before lem:Xp-formula, with `p = 1`). -/
def a1 : ℝ := ∫ y in Ioi 0, ker y

lemma a1_ge : 43 / 96 ≤ a1 := by
  calc (43 / 96 : ℝ) = ∫ _ in Ioc (0 : ℝ) 1, (43 / 96 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; simp
    _ ≤ ∫ y in Ioc (0 : ℝ) 1, ker y :=
        setIntegral_mono_on (integrableOn_const (by simp)) integrable_ker.integrableOn
          measurableSet_Ioc (fun y hy => by
            have hy0 : 0 < y := hy.1
            have hy1 : |y| ≤ 1 := by rw [abs_of_pos hy0]; exact hy.2
            have := one_sub_cos_ge hy1
            unfold ker
            rw [le_div_iff₀ (by positivity)]
            linarith)
    _ ≤ ∫ y in Ioi 0, ker y :=
        setIntegral_mono_set integrable_ker.integrableOn (ae_of_all _ ker_nonneg)
          (ae_of_all _ (fun _ hy => hy.1))

lemma a1_pos : 0 < a1 := lt_of_lt_of_le (by norm_num) a1_ge

lemma a1_le : a1 ≤ 4 * π := by
  calc a1 ≤ ∫ y, ker y := setIntegral_le_integral integrable_ker (ae_of_all _ ker_nonneg)
    _ ≤ ∫ y, 4 * (1 + y ^ 2)⁻¹ :=
        integral_mono integrable_ker (integrable_inv_one_add_sq.const_mul 4) ker_le
    _ = 4 * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

lemma ker_scale (x k : ℝ) : (1 - Real.cos (k * x)) / k ^ 2 = |x| ^ 2 * ker (|x| * k) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ker]
  have hcos : Real.cos (k * x) = Real.cos (|x| * k) := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_comm]
    · rw [h, ← Real.cos_neg]; ring_nf
  rw [hcos]
  unfold ker
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hx' : |x| ≠ 0 := abs_ne_zero.mpr hx
  field_simp

/-- `∫_0^∞ (1 - cos kx) k⁻² dk = a₁ |x|` (proof of lem:Xp-formula). -/
lemma kernel_integral (x : ℝ) : ∫ k in Ioi 0, (1 - Real.cos (k * x)) / k ^ 2 = |x| * a1 := by
  simp_rw [ker_scale x]
  rw [integral_const_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [integral_comp_mul_left_Ioi ker 0 (abs_pos.mpr hx), mul_zero, smul_eq_mul, a1]
  have hx' : |x| ≠ 0 := abs_ne_zero.mpr hx
  field_simp

lemma kernel_integrableOn (x : ℝ) :
    IntegrableOn (fun k => (1 - Real.cos (k * x)) / k ^ 2) (Ioi 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  simp_rw [ker_scale x]
  exact ((integrable_ker.comp_mul_left' (abs_ne_zero.mpr hx)).const_mul _).integrableOn

lemma kernel_nonneg (x k : ℝ) : 0 ≤ (1 - Real.cos (k * x)) / k ^ 2 :=
  div_nonneg (by linarith [Real.cos_le_one (k * x)]) (sq_nonneg k)

/-! ### Sums over `ℤ` -/

section Sums

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma pow_abs_le_one_add_sq (y : ℝ) (m : ℕ) (hm : m ≤ 2) : |y| ^ m ≤ 1 + y ^ 2 := by
  interval_cases m
  · simp; positivity
  · simp only [pow_one]; nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (|y| - 1)]
  · rw [sq_abs]; linarith

/-- `X₁(t) = Σ_x |x| c_t(x)` (before lem:Xp-formula, `p = 1`). -/
def X1 (X : Chain c H) (t : ℝ) : ℝ := ∑' x : ℤ, |(x : ℝ)| * X.ct t x

/-- `C(k,t) = Σ_x cos(kx) c_t(x)` (introduction of sec:spreading; real part, see field `fourier`). -/
def Ckt (X : Chain c H) (k t : ℝ) : ℝ := ∑' x : ℤ, Real.cos (k * x) * X.ct t x

end Sums

/-! ### Upper and lower bounds for `∫_0^∞ f(k) k⁻² dk` -/

lemma upper_aux {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ k, 0 ≤ f k) (h2 : ∀ k, f k ≤ 2)
    {M : ℝ} (hM : 0 < M) (hMk : ∀ k, f k ≤ M * k ^ 2) :
    IntegrableOn (fun k => f k / k ^ 2) (Ioi 0) ∧
      ∫ k in Ioi 0, f k / k ^ 2 ≤ 2 * π * Real.sqrt (2 * M) := by
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (M / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = M / 2 := by rw [ha]; exact Real.sq_sqrt (by positivity)
  have dom : ∀ k, f k / k ^ 2 ≤ 2 * M * (1 + (a * k) ^ 2)⁻¹ := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp; positivity
    have hk2 : 0 < k ^ 2 := by positivity
    rw [mul_pow, ha2, div_le_iff₀ hk2, show 2 * M * (1 + M / 2 * k ^ 2)⁻¹ * k ^ 2
      = 2 * M * k ^ 2 / (1 + M / 2 * k ^ 2) by ring, le_div_iff₀ (by positivity)]
    have e1 := hMk k
    have e2 := mul_le_mul_of_nonneg_right (h2 k) (by positivity : 0 ≤ M / 2 * k ^ 2)
    nlinarith
  have gint : Integrable (fun k : ℝ => 2 * M * (1 + (a * k) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' ha0.ne').const_mul _
  have hmeas : Measurable (fun k => f k / k ^ 2) := hf.div (by fun_prop)
  have fint : IntegrableOn (fun k => f k / k ^ 2) (Ioi 0) :=
    gint.integrableOn.mono' hmeas.aestronglyMeasurable (ae_of_all _ (fun k => by
      rw [Real.norm_of_nonneg (div_nonneg (h0 k) (sq_nonneg k))]; exact dom k))
  refine ⟨fint, ?_⟩
  have hsq : a * Real.sqrt (2 * M) = M := by
    rw [ha, ← Real.sqrt_mul (by positivity), show M / 2 * (2 * M) = M ^ 2 by ring]
    exact Real.sqrt_sq hM.le
  calc ∫ k in Ioi 0, f k / k ^ 2 ≤ ∫ k in Ioi 0, 2 * M * (1 + (a * k) ^ 2)⁻¹ :=
        setIntegral_mono_on fint gint.integrableOn measurableSet_Ioi (fun k _ => dom k)
    _ ≤ ∫ k, 2 * M * (1 + (a * k) ^ 2)⁻¹ :=
        setIntegral_le_integral gint (ae_of_all _ (fun k => by simp only [Pi.zero_apply]; positivity))
    _ = 2 * M * (a⁻¹ * π) := by
        rw [integral_const_mul,
          Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹) a,
          integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr ha0)]
    _ = 2 * π * (M / a) := by ring
    _ = 2 * π * Real.sqrt (2 * M) := by
        congr 1
        rw [div_eq_iff ha0.ne']; linarith [hsq]

lemma lower_aux {f : ℝ → ℝ} (hint : IntegrableOn (fun k => f k / k ^ 2) (Ioi 0))
    (h0 : ∀ k, 0 ≤ f k) {κ c₀ : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c₀)
    (hlow : ∀ k, κ ≤ k → k ≤ 2 * κ → c₀ * k ^ 3 ≤ f k) :
    c₀ * κ ^ 2 ≤ ∫ k in Ioi 0, f k / k ^ 2 := by
  have hsub : Ioc κ (2 * κ) ⊆ Ioi 0 := fun k hk => hκ.trans hk.1
  calc c₀ * κ ^ 2 = ∫ _ in Ioc κ (2 * κ), c₀ * κ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring
    _ ≤ ∫ k in Ioc κ (2 * κ), f k / k ^ 2 :=
        setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
          measurableSet_Ioc (fun k hk => by
            have hk0 : 0 < k := hκ.trans hk.1
            have e1 := hlow k hk.1.le hk.2
            rw [le_div_iff₀ (by positivity)]
            have e2 : c₀ * κ * k ^ 2 ≤ c₀ * k ^ 3 := by
              rw [show c₀ * k ^ 3 = c₀ * k * k ^ 2 by ring]
              have := mul_le_mul_of_nonneg_left hk.1.le hc
              exact mul_le_mul_of_nonneg_right this (sq_nonneg k)
            linarith)
    _ ≤ ∫ k in Ioi 0, f k / k ^ 2 :=
        setIntegral_mono_set hint
          (ae_of_all _ (fun k => div_nonneg (h0 k) (sq_nonneg k))) (ae_of_all _ fun _ hy => hsub hy)

/-! ### thm:bond -/

lemma Dk_sq_le (k : ℝ) : Dk k ^ 2 ≤ k ^ 2 := by
  have := pow_le_pow_left₀ (Dk_nonneg k) (Dk_le_abs k) 2
  rwa [sq_abs] at this

/-! ### cor:second-moment -/

/-- `(1 - cos kx)/k² → x²/2` as `k → 0`, `k ≠ 0`. -/
lemma tendsto_one_sub_cos_div (x : ℝ) :
    Tendsto (fun k : ℝ => (1 - Real.cos (k * x)) / k ^ 2) (𝓝[≠] 0) (𝓝 (x ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (|x| + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hev : ∀ᶠ k in 𝓝[≠] (0 : ℝ), k ≠ 0 ∧ |k| < δ := by
    have h1 : ∀ᶠ k in 𝓝 (0 : ℝ), |k| < δ := by
      have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using hδ0))
      simpa using this
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds h1]
      with k hk1 hk2
    exact ⟨hk1, hk2⟩
  refine squeeze_zero_norm' (a := fun k => 5 / 96 * x ^ 4 * k ^ 2) ?_ ?_
  · filter_upwards [hev] with k ⟨hk0, hkδ⟩
    have hkx : |k * x| ≤ 1 := by
      rw [abs_mul]
      have e1 : |k| * |x| ≤ δ * |x| := mul_le_mul_of_nonneg_right hkδ.le (abs_nonneg x)
      have e2 : δ * |x| ≤ 1 := by
        rw [hδ, one_div, inv_mul_le_iff₀ (by positivity)]; linarith
      linarith
    have hb := Real.cos_bound hkx
    have hk2 : 0 < k ^ 2 := by positivity
    have e : (1 - Real.cos (k * x)) / k ^ 2 - x ^ 2 / 2
        = -(Real.cos (k * x) - (1 - (k * x) ^ 2 / 2)) / k ^ 2 := by
      field_simp <;> ring
    rw [norm_norm, Real.norm_eq_abs, e, abs_div, abs_neg, abs_of_pos hk2, div_le_iff₀ hk2]
    calc |Real.cos (k * x) - (1 - (k * x) ^ 2 / 2)| ≤ |k * x| ^ 4 * (5 / 96) := hb
      _ = 5 / 96 * x ^ 4 * k ^ 2 * k ^ 2 := by
          rw [abs_mul, mul_pow, show |x| ^ 4 = (x ^ 2) ^ 2 by rw [← sq_abs x]; ring,
            show |k| ^ 4 = (k ^ 2) ^ 2 by rw [← sq_abs k]; ring]; ring
  · have : Tendsto (fun k : ℝ => 5 / 96 * x ^ 4 * k ^ 2) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun k : ℝ => 5 / 96 * x ^ 4 * k ^ 2) := by fun_prop
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using h.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds

section Second

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `X₂(t) = Σ_x x² c_t(x)` (cor:second-moment). -/
def X2 (X : Chain c H) (t : ℝ) : ℝ := ∑' x : ℤ, (x : ℝ) ^ 2 * X.ct t x

end Second

end Kpz

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Kpz.Fibre.GenChainData

variable {ι : ℝ} {I S : ℝ → Measure ℝ} {ct : ℝ → ℤ → ℝ} (X : GenChainData ι I S ct)

include X

/-- `Σ_x |x|^m |c_t(x)| < ∞` for `m ≤ 2` (from the field `ct_summable`). -/
lemma summable_ct (t : ℝ) (m : ℕ) (hm : m ≤ 2) :
    Summable (fun x : ℤ => |(x : ℝ)| ^ m * |ct t x|) :=
  Summable.of_nonneg_of_le (fun x => by positivity)
    (fun x => mul_le_mul_of_nonneg_right (pow_abs_le_one_add_sq _ m hm) (abs_nonneg _))
    (X.ct_summable t)

lemma summable_abs_ct (t : ℝ) : Summable (fun x : ℤ => |ct t x|) := by
  simpa using X.summable_ct t 0 (by norm_num)

lemma summable_cos_ct (k t : ℝ) : Summable (fun x : ℤ => Real.cos (k * x) * ct t x) :=
  Summable.of_norm_bounded (g := fun x : ℤ => |ct t x|) (X.summable_abs_ct t) (fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

lemma one_sub_cos_sum (k t : ℝ) :
    1 - ∑' x : ℤ, Real.cos (k * x) * ct t x = ∑' x : ℤ, ct t x * (1 - Real.cos (k * x)) := by
  have hs : Summable (fun x : ℤ => ct t x) := (X.summable_abs_ct t).of_abs
  conv_lhs => rw [← X.ct_sum t]
  rw [← hs.tsum_sub (X.summable_cos_ct k t)]
  congr 1; funext x; ring

lemma one_sub_cos_sum_eq (k t : ℝ) :
    1 - ∑' x : ℤ, Real.cos (k * x) * ct t x = ∫ ω, (1 - Real.cos (ω * t)) ∂(S k) := by
  haveI := X.S_prob k
  have hcos : Integrable (fun ω : ℝ => Real.cos (ω * t)) (S k) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
  rw [integral_sub (integrable_const 1) hcos, X.fourier]
  simp

/-- Proof of cor:second-moment: `(1 - C(k,t))/k² → X₂(t)/2` as `k → 0`. -/
lemma tendsto_second (t : ℝ) :
    Tendsto (fun k => (1 - ∑' x : ℤ, Real.cos (k * x) * ct t x) / k ^ 2) (𝓝[≠] 0)
      (𝓝 ((∑' x : ℤ, (x : ℝ) ^ 2 * ct t x) / 2)) := by
  have hpt : (fun k => (1 - ∑' x : ℤ, Real.cos (k * x) * ct t x) / k ^ 2)
      = fun k => ∑' x : ℤ, ct t x * ((1 - Real.cos (k * x)) / k ^ 2) := by
    funext k
    rw [X.one_sub_cos_sum, ← tsum_div_const]
    congr 1; funext x; ring
  have hX2 : (∑' x : ℤ, (x : ℝ) ^ 2 * ct t x) / 2 = ∑' x : ℤ, ct t x * ((x : ℝ) ^ 2 / 2) := by
    rw [← tsum_div_const]; congr 1; funext x; ring
  rw [hpt, hX2]
  refine tendsto_tsum_of_dominated_convergence (bound := fun x : ℤ => |(x : ℝ)| ^ 2 * |ct t x| / 2)
    ((X.summable_ct t 2 (by norm_num)).div_const 2)
    (fun x => (tendsto_one_sub_cos_div x).const_mul _) ?_
  refine Eventually.of_forall (fun k x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _), sq_abs]
  have hk : (1 - Real.cos (k * x)) / k ^ 2 ≤ (x : ℝ) ^ 2 / 2 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp; positivity
    rw [div_le_iff₀ (by positivity)]
    have := Real.one_sub_sq_div_two_le_cos (x := k * x)
    nlinarith
  calc |ct t x| * ((1 - Real.cos (k * x)) / k ^ 2) ≤ |ct t x| * ((x : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = (x : ℝ) ^ 2 * |ct t x| / 2 := by ring

end Kpz.Fibre.GenChainData

namespace Kpz.LaxChain

/-! ### Sums over `ℤ` -/

section Sums

variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The measures and correlations of a chain. -/
lemma LChain.data (X : LChain c H) : Fibre.GenChainData c.ι X.I X.S X.ct :=
  ⟨X.S_prob, X.I_univ, X.ward, X.extend, X.m1_cont, X.ct_summable, X.ct_sum, X.fourier⟩

lemma summable_ct (X : LChain c H) (t : ℝ) (m : ℕ) (hm : m ≤ 2) :
    Summable (fun x : ℤ => |(x : ℝ)| ^ m * |X.ct t x|) := X.data.summable_ct t m hm

lemma summable_abs_ct (X : LChain c H) (t : ℝ) : Summable (fun x : ℤ => |X.ct t x|) :=
  X.data.summable_abs_ct t

/-- `X₁(t) = Σ_x |x| c_t(x)` (before lem:Xp-formula, `p = 1`). -/
def X1 (X : LChain c H) (t : ℝ) : ℝ := ∑' x : ℤ, |(x : ℝ)| * X.ct t x

/-- `C(k,t) = Σ_x cos(kx) c_t(x)` (introduction of sec:spreading; real part, see field `fourier`). -/
def Ckt (X : LChain c H) (k t : ℝ) : ℝ := ∑' x : ℤ, Real.cos (k * x) * X.ct t x

lemma one_sub_Ckt (X : LChain c H) (k t : ℝ) :
    1 - Ckt X k t = ∑' x : ℤ, X.ct t x * (1 - Real.cos (k * x)) := X.data.one_sub_cos_sum k t

lemma one_sub_Ckt_eq (X : LChain c H) (k t : ℝ) :
    1 - Ckt X k t = ∫ ω, (1 - Real.cos (ω * t)) ∂(X.S k) := X.data.one_sub_cos_sum_eq k t

lemma one_sub_Ckt_nonneg (X : LChain c H) (k t : ℝ) : 0 ≤ 1 - Ckt X k t := by
  rw [one_sub_Ckt_eq]
  exact integral_nonneg (fun ω => by simp only [Pi.zero_apply]; linarith [Real.cos_le_one (ω * t)])

lemma one_sub_Ckt_le_two (X : LChain c H) (k t : ℝ) : 1 - Ckt X k t ≤ 2 := by
  haveI := X.S_prob k
  rw [one_sub_Ckt_eq]
  have hf : Integrable (fun ω : ℝ => 1 - Real.cos (ω * t)) (X.S k) :=
    (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (ω * t), Real.neg_one_le_cos (ω * t)]))
  calc ∫ ω, (1 - Real.cos (ω * t)) ∂(X.S k) ≤ ∫ _, (2 : ℝ) ∂(X.S k) :=
        integral_mono hf (integrable_const _) (fun ω => by
          simp only; linarith [Real.neg_one_le_cos (ω * t)])
    _ = 2 := by simp

lemma continuous_Ckt (X : LChain c H) (t : ℝ) : Continuous fun k => Ckt X k t :=
  continuous_tsum (fun x => by fun_prop) (summable_abs_ct X t) (fun x k => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

/-- **lem:Xp-formula** with `p = 1`: `a₁ X₁(t) = ∫_0^∞ (1 - C(k,t)) k⁻² dk`. -/
theorem Xp_formula (X : LChain c H) (t : ℝ) :
    a1 * X1 X t = ∫ k in Ioi 0, (1 - Ckt X k t) / k ^ 2 := by
  have hpt : (fun k => (1 - Ckt X k t) / k ^ 2)
      = fun k => ∑' x : ℤ, X.ct t x * ((1 - Real.cos (k * x)) / k ^ 2) := by
    funext k
    rw [one_sub_Ckt, ← tsum_div_const]
    congr 1; funext x; ring
  rw [hpt]
  have hint : ∀ x : ℤ, Integrable (fun k => X.ct t x * ((1 - Real.cos (k * x)) / k ^ 2))
      (volume.restrict (Ioi 0)) := fun x => (kernel_integrableOn x).const_mul _
  have hnorm : ∀ x : ℤ, ∫ k in Ioi 0, ‖X.ct t x * ((1 - Real.cos (k * x)) / k ^ 2)‖
      = |(x : ℝ)| ^ 1 * |X.ct t x| * a1 := by
    intro x
    have : (fun k => ‖X.ct t x * ((1 - Real.cos (k * x)) / k ^ 2)‖)
        = fun k => |X.ct t x| * ((1 - Real.cos (k * x)) / k ^ 2) := by
      funext k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _)]
    rw [this, integral_const_mul, kernel_integral]; ring
  have hsum : Summable fun x : ℤ => ∫ k in Ioi 0, ‖X.ct t x * ((1 - Real.cos (k * x)) / k ^ 2)‖ :=
    ((summable_ct X t 1 (by norm_num)).mul_right a1).congr (fun x => (hnorm x).symm)
  rw [← integral_tsum_of_summable_integral_norm hint hsum, X1, ← tsum_mul_left]
  congr 1; funext x
  rw [integral_const_mul, kernel_integral]; ring

end Sums

/-! ### thm:bond -/

/-- **thm:bond**, bounds on `X₁` (thm:spatial with `p = 1`), with
`t = e^τ`: `c e^{2τ/3 - CΦ(τ)} ≤ X₁(e^τ) ≤ C e^{2τ/3 + CΦ(τ)}` for `τ ≥ τ₀`. -/
theorem bond_exp (c : LConsts) : ∃ c₀ C τ₀ : ℝ, 0 < c₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (τ : ℝ), τ₀ ≤ τ →
      c₀ * Real.exp (2 / 3 * τ - C * Phi τ) ≤ X1 X (Real.exp τ) ∧
        X1 X (Real.exp τ) ≤ C * Real.exp (2 / 3 * τ + C * Phi τ) := by
  obtain ⟨Cu, hCu, hdep⟩ := departure_upper c
  obtain ⟨A, τ₁, hA0, hlow⟩ := departure_lower c
  obtain ⟨b, hb⟩ : ∃ b, b = c.bL := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact c.bL_pos
  obtain ⟨Ku, hKu⟩ : ∃ Ku : ℝ, Ku = 96 / 43 * (2 * π * Real.sqrt (2 * (Cu + 1))) := ⟨_, rfl⟩
  have hKu0 : 0 ≤ Ku := by rw [hKu]; positivity
  obtain ⟨Kl, hKl⟩ : ∃ Kl : ℝ, Kl = 43 / 384 * b ^ 2 * (2 / π) ^ 3 / 4 / (4 * π) := ⟨_, rfl⟩
  have hKl0 : 0 < Kl := by rw [hKl]; have := Real.pi_pos; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max Ku (max Cu (4 / 3 * A)) := ⟨_, rfl⟩
  have hCKu : Ku ≤ C := hC ▸ le_max_left _ _
  have hCCu : Cu ≤ C := hC ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCA : 4 / 3 * A ≤ C := hC ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kl, C, max 1 τ₁, hKl0, ?_⟩
  intro H _ _ _ X τ hτ
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hττ₁ : τ₁ ≤ τ := (le_max_right _ _).trans hτ
  have hΦ0 := Phi_nonneg τ
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp τ := ⟨_, rfl⟩
  rw [← ht]
  -- the function `f(k) = 1 - C(k,t)`
  obtain ⟨M, hM⟩ : ∃ M, M = (Cu + 1) * Real.exp (4 / 3 * τ + Cu * Phi τ) := ⟨_, rfl⟩
  have hE1 : 1 ≤ Real.exp (4 / 3 * τ + Cu * Phi τ) :=
    Real.one_le_exp (by have := mul_nonneg hCu hΦ0; linarith)
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMk : ∀ k, 1 - Ckt X k t ≤ M * k ^ 2 := by
    intro k
    rw [one_sub_Ckt_eq, ht]
    refine (hdep H X k τ hτ1).trans ?_
    rw [hM]
    have e1 := Dk_sq_le k
    have e2 : 0 ≤ Real.exp (4 / 3 * τ + Cu * Phi τ) := (Real.exp_pos _).le
    calc Cu * Dk k ^ 2 * Real.exp (4 / 3 * τ + Cu * Phi τ)
        ≤ Cu * k ^ 2 * Real.exp (4 / 3 * τ + Cu * Phi τ) := by gcongr
      _ ≤ (Cu + 1) * Real.exp (4 / 3 * τ + Cu * Phi τ) * k ^ 2 := by
          have := mul_nonneg (sq_nonneg k) e2
          nlinarith
  have hmeas : Measurable (fun k => 1 - Ckt X k t) :=
    (continuous_const.sub (continuous_Ckt X t)).measurable
  obtain ⟨hint, hup⟩ := upper_aux hmeas (fun k => one_sub_Ckt_nonneg X k t)
    (fun k => one_sub_Ckt_le_two X k t) hM0 hMk
  have hform := Xp_formula X t
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ k in Ioi 0, (1 - Ckt X k t) / k ^ 2 := ⟨_, rfl⟩
  rw [← hJ] at hform hup
  have hJ0 : 0 ≤ J := hJ ▸ setIntegral_nonneg measurableSet_Ioi
    (fun k _ => div_nonneg (one_sub_Ckt_nonneg X k t) (sq_nonneg k))
  have hX : X1 X t = J / a1 := by rw [← hform]; field_simp [a1_pos.ne']
  constructor
  · -- lower bound
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = kap A τ := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκ]; unfold kap; positivity
    have h2κ : 2 * κ ≤ 1 := by
      rw [hκ, kap]
      have : Real.exp (-(2 / 3) * τ - 2 / 3 * A * Phi τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := mul_nonneg hA0 hΦ0; nlinarith)
      linarith
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 43 / 384 * b ^ 2 * t ^ 2 * (2 / π) ^ 3 := ⟨_, rfl⟩
    have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; have := Real.pi_pos; positivity
    have hl : ∀ k, κ ≤ k → k ≤ 2 * κ → c₀ * k ^ 3 ≤ 1 - Ckt X k t := by
      intro k hk1 hk2
      have hk0 : 0 < k := hκ0.trans_le hk1
      have e1 := hlow H X τ hττ₁ k (hκ ▸ hk1) (hκ ▸ hk2)
      have htt : Real.exp (2 * τ) = t ^ 2 := by rw [ht, sq, ← Real.exp_add]; ring_nf
      rw [← hb, htt, ← ht] at e1
      rw [one_sub_Ckt_eq]
      refine le_trans ?_ e1
      have e2 : 2 / π * k ≤ Dk k := Dk_ge_jordan hk0.le (by linarith [Real.pi_gt_three])
      have e3 : (2 / π * k) ^ 3 ≤ Dk k ^ 3 :=
        pow_le_pow_left₀ (by have := Real.pi_pos; positivity) e2 3
      rw [hc₀]
      have e4 : 0 ≤ 43 / 384 * b ^ 2 * t ^ 2 := by positivity
      calc 43 / 384 * b ^ 2 * t ^ 2 * (2 / π) ^ 3 * k ^ 3
          = 43 / 384 * b ^ 2 * t ^ 2 * (2 / π * k) ^ 3 := by ring
        _ ≤ 43 / 384 * b ^ 2 * t ^ 2 * Dk k ^ 3 := mul_le_mul_of_nonneg_left e3 e4
    have hJl := lower_aux hint (fun k => one_sub_Ckt_nonneg X k t) hκ0 hc₀0 hl
    rw [← hJ] at hJl
    -- `c₀ κ² = Kl · 4π · e^{2τ/3 - (4/3)AΦ(τ)}`
    have hval : c₀ * κ ^ 2 = Kl * (4 * π) * Real.exp (2 / 3 * τ - 4 / 3 * A * Phi τ) := by
      have e1 : t ^ 2 * κ ^ 2 = Real.exp (2 / 3 * τ - 4 / 3 * A * Phi τ) / 4 := by
        rw [hκ, kap, ht, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← mul_div_assoc,
          ← Real.exp_add]
        congr 1
        · congr 1; push_cast; ring
        · norm_num
      have hKl' : Kl * (4 * π) = 43 / 384 * b ^ 2 * (2 / π) ^ 3 / 4 := by
        rw [hKl]; field_simp <;> ring
      rw [hc₀, hKl']
      calc 43 / 384 * b ^ 2 * t ^ 2 * (2 / π) ^ 3 * κ ^ 2
          = 43 / 384 * b ^ 2 * (2 / π) ^ 3 * (t ^ 2 * κ ^ 2) := by ring
        _ = _ := by rw [e1]; ring
    have hJ1 : J / (4 * π) ≤ J / a1 :=
      div_le_div_of_nonneg_left hJ0 a1_pos a1_le
    have hexp : Real.exp (2 / 3 * τ - C * Phi τ) ≤ Real.exp (2 / 3 * τ - 4 / 3 * A * Phi τ) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hCA hΦ0
      linarith
    rw [hX]
    refine le_trans ?_ hJ1
    rw [le_div_iff₀ (by positivity)]
    have e5 := mul_le_mul_of_nonneg_left hexp hKl0.le
    have e6 : Kl * Real.exp (2 / 3 * τ - 4 / 3 * A * Phi τ) * (4 * π) = c₀ * κ ^ 2 := by
      rw [hval]; ring
    have e7 := mul_le_mul_of_nonneg_right e5 (by positivity : (0 : ℝ) ≤ 4 * π)
    linarith
  · -- upper bound
    have hJ1 : J / a1 ≤ J / (43 / 96) := div_le_div_of_nonneg_left hJ0 (by norm_num) a1_ge
    have hsq : Real.sqrt (2 * M) ≤ Real.sqrt (2 * (Cu + 1)) * Real.exp (2 / 3 * τ + C * Phi τ) := by
      have e1 : 2 * M = 2 * (Cu + 1) * Real.exp (4 / 3 * τ + Cu * Phi τ) := by rw [hM]; ring
      rw [e1, Real.sqrt_mul (by positivity), sqrt_exp]
      gcongr
      have := mul_le_mul_of_nonneg_right hCCu hΦ0
      have := mul_nonneg (hCu.trans hCCu) hΦ0
      linarith
    rw [hX]
    refine hJ1.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have e2 : J ≤ 2 * π * (Real.sqrt (2 * (Cu + 1)) * Real.exp (2 / 3 * τ + C * Phi τ)) :=
      hup.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have e3 : Ku * Real.exp (2 / 3 * τ + C * Phi τ) ≤ C * Real.exp (2 / 3 * τ + C * Phi τ) :=
      mul_le_mul_of_nonneg_right hCKu (Real.exp_pos _).le
    have e4 : Ku * Real.exp (2 / 3 * τ + C * Phi τ) * (43 / 96)
        = 2 * π * (Real.sqrt (2 * (Cu + 1)) * Real.exp (2 / 3 * τ + C * Phi τ)) := by
      rw [hKu]; ring
    have e5 := mul_le_mul_of_nonneg_right e3 (by norm_num : (0 : ℝ) ≤ 43 / 96)
    linarith

/-- **thm:bond**, bounds on `X₁`: there are `c > 0`, `C` and `t₀` with
`c t^{2/3} e^{-CΦ(log t)} ≤ X₁(t) ≤ C t^{2/3} e^{CΦ(log t)}` for `t ≥ t₀`. -/
theorem bond (c : LConsts) : ∃ c₀ C t₀ : ℝ, 0 < c₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (t : ℝ), t₀ ≤ t →
      c₀ * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)) ≤ X1 X t ∧
        X1 X t ≤ C * t ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  obtain ⟨c₀, C, τ₀, hc₀, hb⟩ := bond_exp c
  refine ⟨c₀, C, Real.exp τ₀, hc₀, ?_⟩
  intro H _ _ _ X t ht
  have ht0 : 0 < t := (Real.exp_pos _).trans_le ht
  have hτ : τ₀ ≤ Real.log t := by rw [Real.le_log_iff_exp_le ht0]; exact ht
  obtain ⟨h1, h2⟩ := hb H X (Real.log t) hτ
  rw [Real.exp_log ht0] at h1 h2
  have hr : t ^ ((2 : ℝ) / 3) = Real.exp (2 / 3 * Real.log t) := by
    rw [Real.rpow_def_of_pos ht0, mul_comm]
  rw [hr]
  constructor
  · calc c₀ * Real.exp (2 / 3 * Real.log t) * Real.exp (-C * Phi (Real.log t))
        = c₀ * Real.exp (2 / 3 * Real.log t - C * Phi (Real.log t)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ X1 X t := h1
  · calc X1 X t ≤ C * Real.exp (2 / 3 * Real.log t + C * Phi (Real.log t)) := h2
      _ = C * Real.exp (2 / 3 * Real.log t) * Real.exp (C * Phi (Real.log t)) := by
          rw [mul_assoc, ← Real.exp_add]

/-! ### cor:second-moment -/

section Second

variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `X₂(t) = Σ_x x² c_t(x)` (cor:second-moment). -/
def X2 (X : LChain c H) (t : ℝ) : ℝ := ∑' x : ℤ, (x : ℝ) ^ 2 * X.ct t x

/-- Proof of cor:second-moment: `(1 - C(k,t))/k² → X₂(t)/2` as `k → 0`. -/
lemma tendsto_X2 (X : LChain c H) (t : ℝ) :
    Tendsto (fun k => (1 - Ckt X k t) / k ^ 2) (𝓝[≠] 0) (𝓝 (X2 X t / 2)) := X.data.tendsto_second t

end Second

/-- **cor:second-moment**: `X₂(t) ≤ C t^{4/3} e^{CΦ(log t)}` for `t ≥ e`. -/
theorem second_moment (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (t : ℝ), Real.exp 1 ≤ t →
      X2 X t ≤ C * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  obtain ⟨Cu, hCu, hdep⟩ := departure_upper c
  refine ⟨2 * Cu, by positivity, ?_⟩
  intro H _ _ _ X t ht
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.log t := ⟨_, rfl⟩
  have hτ1 : 1 ≤ τ := by rw [hτ, Real.le_log_iff_exp_le ht0]; exact ht
  have htτ : t = Real.exp τ := by rw [hτ, Real.exp_log ht0]
  rw [← hτ]
  obtain ⟨M, hM⟩ : ∃ M, M = Cu * Real.exp (4 / 3 * τ + Cu * Phi τ) := ⟨_, rfl⟩
  have hbound : ∀ᶠ k in 𝓝[≠] (0 : ℝ), (1 - Ckt X k t) / k ^ 2 ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk2 : 0 < k ^ 2 := by have : k ≠ 0 := hk; positivity
    rw [div_le_iff₀ hk2, one_sub_Ckt_eq, htτ]
    refine (hdep H X k τ hτ1).trans ?_
    rw [hM]
    have e1 := Dk_sq_le k
    have e2 := (Real.exp_pos (4 / 3 * τ + Cu * Phi τ)).le
    calc Cu * Dk k ^ 2 * Real.exp (4 / 3 * τ + Cu * Phi τ)
        ≤ Cu * k ^ 2 * Real.exp (4 / 3 * τ + Cu * Phi τ) := by gcongr
      _ = Cu * Real.exp (4 / 3 * τ + Cu * Phi τ) * k ^ 2 := by ring
  have hlim := le_of_tendsto (tendsto_X2 X t) hbound
  have hr : t ^ ((4 : ℝ) / 3) = Real.exp (4 / 3 * τ) := by
    rw [Real.rpow_def_of_pos ht0, ← hτ, mul_comm]
  rw [hr]
  have hΦ0 := Phi_nonneg τ
  have e3 : Real.exp (4 / 3 * τ + Cu * Phi τ) ≤ Real.exp (4 / 3 * τ) * Real.exp (2 * Cu * Phi τ) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_nonneg hCu hΦ0; linarith
  have e4 := mul_le_mul_of_nonneg_left e3 hCu
  rw [hM] at hlim
  nlinarith

end Kpz.LaxChain

/-! ### The chains of Part I -/

namespace Kpz

section PartI

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `Σ_x |x|^m |c_t(x)| < ∞` for `m ≤ 2` (from the field `ct_summable`). -/
lemma summable_ct (X : Chain c H) (t : ℝ) (m : ℕ) (hm : m ≤ 2) :
    Summable (fun x : ℤ => |(x : ℝ)| ^ m * |X.ct t x|) :=
  LaxChain.summable_ct X.toL t m hm

lemma one_sub_Ckt (X : Chain c H) (k t : ℝ) :
    1 - Ckt X k t = ∑' x : ℤ, X.ct t x * (1 - Real.cos (k * x)) :=
  LaxChain.one_sub_Ckt X.toL k t

lemma one_sub_Ckt_eq (X : Chain c H) (k t : ℝ) :
    1 - Ckt X k t = ∫ ω, (1 - Real.cos (ω * t)) ∂(X.S k) :=
  LaxChain.one_sub_Ckt_eq X.toL k t

lemma one_sub_Ckt_nonneg (X : Chain c H) (k t : ℝ) : 0 ≤ 1 - Ckt X k t :=
  LaxChain.one_sub_Ckt_nonneg X.toL k t

lemma one_sub_Ckt_le_two (X : Chain c H) (k t : ℝ) : 1 - Ckt X k t ≤ 2 :=
  LaxChain.one_sub_Ckt_le_two X.toL k t

lemma continuous_Ckt (X : Chain c H) (t : ℝ) : Continuous fun k => Ckt X k t :=
  LaxChain.continuous_Ckt X.toL t

/-- Proof of cor:second-moment: `(1 - C(k,t))/k² → X₂(t)/2` as `k → 0`. -/
lemma tendsto_X2 (X : Chain c H) (t : ℝ) :
    Tendsto (fun k => (1 - Ckt X k t) / k ^ 2) (𝓝[≠] 0) (𝓝 (X2 X t / 2)) :=
  LaxChain.tendsto_X2 X.toL t

end PartI

/-- **thm:bond**, bounds on `X₁`, for a chain of Part I. -/
theorem bond (c : Consts) : ∃ c₀ C t₀ : ℝ, 0 < c₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (t : ℝ), t₀ ≤ t →
      c₀ * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)) ≤ X1 X t ∧
        X1 X t ≤ C * t ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  obtain ⟨c₀, C, t₀, hc₀, h⟩ := LaxChain.bond (LaxChain.toL c)
  exact ⟨c₀, C, t₀, hc₀, fun H _ _ _ X => h H X.toL⟩

/-- **cor:second-moment**, for a chain of Part I. -/
theorem second_moment (c : Consts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (t : ℝ), Real.exp 1 ≤ t →
      X2 X t ≤ C * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  obtain ⟨C, hC0, h⟩ := LaxChain.second_moment (LaxChain.toL c)
  exact ⟨C, hC0, fun H _ _ _ X => h H X.toL⟩

end Kpz
