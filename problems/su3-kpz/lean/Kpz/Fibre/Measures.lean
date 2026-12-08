import Kpz.Setting.Corr
import Kpz.Fibre.SwapMeasures
import Kpz.Setting.Reality
import Kpz.Inputs.Fourier

/-!
# The spectral measures `S_k`, `I_k` for a general bond (def:SI, lem:ward)

For a Hermitian bond `η : Bond d` conserving a Hermitian, traceless, nonzero charge `q`:

* `Bond.corr_real`: `⟨q_x, U_t q_0⟩` is real (lem:symmetries; `U_t` preserves the closed real
  subspace `Kpz.Setting.Hset` of Hermitian vectors, `Bond.U_mem_Hset`). No reflection symmetry of
  the bond is used.
* `Bond.muB η B k`: the finite measure with characteristic function `t ↦ φ^{B,B}_k(t)`
  (lem:measures-everywhere), from Bochner's theorem `Kpz.Inputs.bochner`.
* `Bond.Sk η q k = μ^e_k`, `Bond.Ik η q k = μ^𝗑_k` (def:SI).
* `Bond.Sk_prob` (`S_k(ℝ) = 1`), `Bond.Ik_univ` (`I_k(ℝ) = ι = τ(j²)/χ`, proof of thm:lax-family) and
  `Bond.Sk_fourier` (`∫ cos(ωt) dS_k = Σ_x cos(kx) c_t(x)`), lem:ward, first part.
* `Bond.continuous_SkP` (weak continuity of `k ↦ S_k`, by Lévy's theorem `Kpz.Inputs.levy`) and
  `Bond.Ik_extend` (lem:measures-everywhere, last sentence).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix Filter Topology MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

open Kpz.Setting.AnalyticGen (U_mem_of_invariant)
open Kpz.Fibre (bochnerMeasure charFun_bochnerMeasure charFun_smul'
  continuous_probMeasure_of_charFun ev_mem_L0 inner_ev_Sh_ev ph_re ph_im)

variable {d : ℕ} [NeZero d]

namespace Bond

variable (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### Reality of the charge correlations -/

/-- `iK` maps Hermitian local vectors to Hermitian vectors: `(i[H, A])^* = i[H, A]`. -/
lemma I_Kfun_mem_Hset {x : Hs d} (hx : x ∈ Loc d) (hH : x ∈ Hset) :
    Complex.I • η.Kfun x ∈ Hset := by
  obtain ⟨N, hN⟩ := hx
  rw [η.Kfun_eq hN (b := -(N : ℤ) - 1) (L := 2 * N + 1 + 2) le_rfl (by push_cast; omega),
    KΛ_eq_emb, ← emb_smul]
  apply emb_mem_Hset
  have hM := toMat_hermitian hH (-(N : ℤ) - 1) (2 * N + 1 + 2)
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hM,
    η.HZ_conjTranspose, hI, neg_smul, ← smul_neg, neg_sub]

/-- `U_t` preserves Hermitian vectors (`τ_t(A)^* = τ_t(A^*)` on `ℋ`). -/
theorem U_mem_Hset (t : ℝ) {y : Hs d} (hy : y ∈ Hset) : η.U t y ∈ Hset :=
  η.analytic_Kloc.U_mem_of_invariant isClosed_Hset zero_mem_Hset
    (fun _ _ => add_mem_Hset) (fun c _ => smul_mem_Hset c)
    (fun x hx => η.I_Kfun_mem_Hset x.2 hx) (fun y hy => exists_seq_Hset hy) t y hy

/-- **lem:symmetries, `c_t(x) ∈ ℝ`**: `⟨q_x, U_t q_0⟩` is real. -/
theorem corr_real (hqH : qᴴ = q) (t : ℝ) (x : ℤ) :
    conj ⟪qv q x, η.U t (qv q 0)⟫_ℂ = ⟪qv q x, η.U t (qv q 0)⟫_ℂ :=
  inner_conj_of_Hset (qv_mem_Hset hqH x) (η.U_mem_Hset t (qv_mem_Hset hqH 0))

lemma corr_im (hqH : qᴴ = q) (t : ℝ) (x : ℤ) : (⟪qv q x, η.U t (qv q 0)⟫_ℂ).im = 0 := by
  have := congrArg Complex.im (η.corr_real hqH t x)
  rw [Complex.conj_im] at this; linarith

/-- `c_t(x) = ⟨q_x, U_t q_0⟩/χ`: the correlation is real. -/
theorem ct_eq (hqH : qᴴ = q) (t : ℝ) (x : ℤ) :
    ((η.ct q t x : ℝ) : ℂ) = ⟪qv q x, η.U t (qv q 0)⟫_ℂ / (chi q : ℂ) := by
  unfold ct
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.div_ofReal_re]
  · rw [Complex.ofReal_im, Complex.div_ofReal_im, η.corr_im hqH, zero_div]

/-! ### The measure `μ^B_k` -/

/-- **`μ^B_k`** (lem:measures-everywhere): the measure with Fourier transform
`t ↦ Σ_m e^{-ikm} ⟨B, U_t S^m B⟩`. -/
def muB (B : Hs d) (k : ℝ) : Measure ℝ := bochnerMeasure (fun t => η.phi B B k t)

instance isFiniteMeasure_muB (B : Hs d) (k : ℝ) : IsFiniteMeasure (η.muB B k) := by
  unfold muB; infer_instance

variable {A B : Hs d}

lemma continuous_phi_t (hA : A ∈ L0 d) (hB : B ∈ Loc d) (k : ℝ) :
    Continuous fun t => η.phi A B k t := by
  have h2 : Continuous fun t : ℝ => ((k, t) : ℝ × ℝ) := by fun_prop
  have h := η.continuous_phi hA hB
  have h3 := h.comp h2
  exact h3

lemma continuous_phi_k (hA : A ∈ L0 d) (hB : B ∈ Loc d) (t : ℝ) :
    Continuous fun k => η.phi A B k t := by
  have h2 : Continuous fun k : ℝ => ((k, t) : ℝ × ℝ) := by fun_prop
  have h := η.continuous_phi hA hB
  have h3 := h.comp h2
  exact h3

/-- **lem:measures-everywhere**, Fourier transform of `μ^B_k`, for every `k`. -/
theorem charFun_muB (hB : B ∈ L0 d) (k t : ℝ) : charFun (η.muB B k) t = η.phi B B k t :=
  charFun_bochnerMeasure (η.continuous_phi_t hB hB.1 k) (η.phi_posdef hB k) t

lemma muB_real_univ (hB : B ∈ L0 d) (k : ℝ) :
    (((η.muB B k).real Set.univ : ℝ) : ℂ) = η.phi B B k 0 := by
  rw [← charFun_zero, η.charFun_muB hB]

/-! ### `e` and `𝗑` -/

lemma xv_mem_L0 (hc : η.Conserves q) : η.xv q ∈ L0 d :=
  Submodule.smul_mem _ _ ⟨jv_mem_Loc 0, jv_mem_H0 hc 0⟩

lemma inner_xv_Sh_xv (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (m : ℤ) :
    ⟪η.xv q, Sh m (η.xv q)⟫_ℂ = if m = 0 then ((η.iota q : ℝ) : ℂ) else 0 := by
  have hchi := chi_pos hqH hq0
  rw [xv_eq, map_smul, inner_smul_left, inner_smul_right, conj_inv_sqrt, Sh_jv,
    inner_jv_jv hc, zero_add]
  by_cases h : m = 0
  · rw [if_pos h.symm, if_pos h]
    have := inv_sqrt_mul_inv_sqrt_mul hchi ((η.iota q : ℝ) : ℂ)
    rw [← this]
    unfold iota
    have hne : ((chi q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hchi.ne'
    push_cast
    field_simp
  · rw [if_neg (Ne.symm h), if_neg h]; simp

lemma phi_ev_zero (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    η.phi (ev q) (ev q) k 0 = 1 := by
  unfold phi
  simp_rw [η.U_zero, inner_ev_Sh_ev hqH hq0 hq]
  rw [tsum_eq_single 0 (fun m hm => by rw [if_neg hm, mul_zero]), if_pos rfl, ph_zero, mul_one]

lemma phi_xv_zero (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (k : ℝ) :
    η.phi (η.xv q) (η.xv q) k 0 = ((η.iota q : ℝ) : ℂ) := by
  unfold phi
  simp_rw [η.U_zero, η.inner_xv_Sh_xv hc hqH hq0]
  rw [tsum_eq_single 0 (fun m hm => by rw [if_neg hm, mul_zero]), if_pos rfl, ph_zero, one_mul]

lemma iota_nonneg (hqH : qᴴ = q) (hq0 : q ≠ 0) : 0 ≤ η.iota q := by
  unfold iota jsq
  exact div_nonneg (by positivity) (chi_pos hqH hq0).le

/-! ### def:SI and lem:ward, first part -/

variable (q) in
/-- **`S_k = μ^e_k`**, the charge structure factor (def:SI). -/
def Sk (k : ℝ) : Measure ℝ := η.muB (ev q) k

variable (q) in
/-- **`I_k = μ^𝗑_k`**, the current spectral measure (def:SI). -/
def Ik (k : ℝ) : Measure ℝ := η.muB (η.xv q) k

instance isFiniteMeasure_Sk (k : ℝ) : IsFiniteMeasure (η.Sk q k) := by
  unfold Sk; infer_instance

instance isFiniteMeasure_Ik (k : ℝ) : IsFiniteMeasure (η.Ik q k) := by
  unfold Ik; infer_instance

lemma charFun_Sk (hq : trace q = 0) (k t : ℝ) :
    charFun (η.Sk q k) t = η.phi (ev q) (ev q) k t := η.charFun_muB (ev_mem_L0 hq) k t

lemma charFun_Ik (hc : η.Conserves q) (k t : ℝ) :
    charFun (η.Ik q k) t = η.phi (η.xv q) (η.xv q) k t := η.charFun_muB (η.xv_mem_L0 hc) k t

/-- **`S_k(ℝ) = 1`** (lem:ward). -/
theorem Sk_prob (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    IsProbabilityMeasure (η.Sk q k) := by
  have h := η.muB_real_univ (ev_mem_L0 hq) k
  rw [η.phi_ev_zero hqH hq0 hq] at h
  have h1 : (η.muB (ev q) k).real Set.univ = 1 := by exact_mod_cast h
  constructor
  rw [measureReal_def] at h1
  exact (ENNReal.toReal_eq_one_iff _).1 h1

/-- **`I_k(ℝ) = ι = τ(j²)/χ`** (lem:ward for a Lax family). -/
theorem Ik_univ (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (k : ℝ) :
    η.Ik q k Set.univ = ENNReal.ofReal (η.iota q) := by
  have h := η.muB_real_univ (η.xv_mem_L0 hc) k
  rw [η.phi_xv_zero hc hqH hq0] at h
  have h1 : (η.muB (η.xv q) k).real Set.univ = η.iota q := by exact_mod_cast h
  show η.muB (η.xv q) k Set.univ = _
  rw [← ofReal_measureReal (measure_ne_top _ _), h1]

/-! ### The Fourier transform of `S_k` -/

lemma inner_ev_U_Sh_ev (hqH : qᴴ = q) (hq0 : q ≠ 0) (t : ℝ) (m : ℤ) :
    ⟪ev q, η.U t (Sh m (ev q))⟫_ℂ = ⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ) := by
  have hchi := chi_pos hqH hq0
  have hne : ((chi q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hchi.ne'
  unfold ev
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_inv_sqrt, Sh_qv, zero_add]
  have e : ⟪qv q 0, η.U t (qv q m)⟫_ℂ = ⟪qv q (-m), η.U t (qv q 0)⟫_ℂ := by
    rw [η.inner_qv_U (-m) t, neg_neg, Sh_qv, zero_add]
  rw [e]
  have := inv_sqrt_mul_inv_sqrt_mul hchi (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ))
  rw [mul_div_cancel₀ _ hne] at this
  exact this

/-- `Re φ^{e,e}_k(t) = Σ_x cos(kx) c_t(x)` (lem:ward). -/
theorem re_phi_ev (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k t : ℝ) :
    (η.phi (ev q) (ev q) k t).re = ∑' x : ℤ, Real.cos (k * x) * η.ct q t x := by
  have hphi : η.phi (ev q) (ev q) k t
      = ∑' m : ℤ, ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ)) := by
    unfold phi
    exact tsum_congr fun m => by rw [η.inner_ev_U_Sh_ev hqH hq0]
  have hsum : Summable fun m : ℤ =>
      ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ)) := by
    have := η.phi_summable (ev_mem_L0 hq) (ev_mem_L0 (q := q) hq).1 k t
    refine this.congr fun m => by rw [η.inner_ev_U_Sh_ev hqH hq0]
  have hterm : ∀ m : ℤ, Complex.reCLM (ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ)))
      = Real.cos (k * ((-m : ℤ) : ℝ)) * η.ct q t (-m) := by
    intro m
    show (ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ))).re = _
    rw [Complex.mul_re, ph_re, ph_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      η.corr_im hqH t (-m)]
    unfold ct; push_cast; rw [mul_neg, Real.cos_neg]; ring
  rw [hphi, show ∀ z : ℂ, z.re = Complex.reCLM z from fun z => rfl, Complex.reCLM.map_tsum hsum,
    tsum_congr hterm]
  exact (Equiv.neg ℤ).tsum_eq (fun x : ℤ => Real.cos (k * x) * η.ct q t x)

/-- **`∫ cos(ωt) dS_k = Σ_x cos(kx) c_t(x)`** (lem:ward). -/
theorem Sk_fourier (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k t : ℝ) :
    ∫ ω, Real.cos (ω * t) ∂(η.Sk q k) = ∑' x : ℤ, Real.cos (k * x) * η.ct q t x := by
  have h2 : ∫ ω, Real.cos (ω * t) ∂(η.Sk q k) = (charFun (η.Sk q k) t).re := by
    rw [charFun_apply_real]
    have hint : Integrable (fun ω : ℝ => Complex.exp (t * ω * Complex.I)) (η.Sk q k) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun ω => by rw [Complex.norm_exp]; simp)
    have := Complex.reCLM.integral_comp_comm hint
    rw [show ∀ z : ℂ, z.re = Complex.reCLM z from fun z => rfl, ← this]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show Real.cos (ω * t) = (Complex.exp (↑t * ↑ω * Complex.I)).re
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
  rw [h2, η.charFun_Sk hq, η.re_phi_ev hqH hq0 hq]

/-! ### Weak continuity in `k` and the open-set statement -/

/-- `S_k` as a probability measure. -/
def SkP (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) : ProbabilityMeasure ℝ :=
  ⟨η.Sk q k, η.Sk_prob hqH hq0 hq k⟩

/-- **Weak continuity of `k ↦ S_k`** (lem:measures-everywhere). -/
theorem continuous_SkP (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    Continuous (η.SkP hqH hq0 hq) := by
  refine continuous_probMeasure_of_charFun _ (fun t => ?_)
  have : (fun k => charFun ((η.SkP hqH hq0 hq k : ProbabilityMeasure ℝ) : Measure ℝ) t)
      = fun k => η.phi (ev q) (ev q) k t := by
    funext k; exact η.charFun_Sk hq k t
  rw [this]
  exact η.continuous_phi_k (ev_mem_L0 hq) (ev_mem_L0 (q := q) hq).1 t

lemma scaled_Ik_prob (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hι : 0 < η.iota q) (k : ℝ) :
    IsProbabilityMeasure ((ENNReal.ofReal (η.iota q))⁻¹ • η.Ik q k) := by
  constructor
  rw [Measure.smul_apply, η.Ik_univ hc hqH hq0, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hι).ne' ENNReal.ofReal_ne_top]

/-- `I_k / ι` as a probability measure. -/
def IkP (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hι : 0 < η.iota q) (k : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal (η.iota q))⁻¹ • η.Ik q k, η.scaled_Ik_prob hc hqH hq0 hι k⟩

/-- **Weak continuity of `k ↦ I_k`** (lem:measures-everywhere). -/
theorem continuous_IkP (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hι : 0 < η.iota q) : Continuous (η.IkP hc hqH hq0 hι) := by
  refine continuous_probMeasure_of_charFun _ (fun t => ?_)
  have : (fun k => charFun ((η.IkP hc hqH hq0 hι k : ProbabilityMeasure ℝ) : Measure ℝ) t)
      = fun k => ((((ENNReal.ofReal (η.iota q))⁻¹).toReal : ℝ) : ℂ)
          * η.phi (η.xv q) (η.xv q) k t := by
    funext k
    show charFun ((ENNReal.ofReal (η.iota q))⁻¹ • η.Ik q k) t = _
    rw [charFun_smul', η.charFun_Ik hc]
  rw [this]
  exact continuous_const.mul (η.continuous_phi_k (η.xv_mem_L0 hc) (η.xv_mem_L0 hc).1 t)

/-- **lem:measures-everywhere, last sentence**, for `B = 𝗑`: a bound on `I_k(O)`
for an open `O` and almost every `k` holds for every `k`. -/
theorem Ik_extend (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (O : Set ℝ) (g : ℝ≥0∞)
    (hO : IsOpen O) (hae : ∀ᵐ k, η.Ik q k O ≤ g) (k : ℝ) : η.Ik q k O ≤ g := by
  rcases (η.iota_nonneg hqH hq0).eq_or_lt with h0 | hι
  · have : η.Ik q k Set.univ = 0 := by rw [η.Ik_univ hc hqH hq0, ← h0, ENNReal.ofReal_zero]
    exact (measure_mono (Set.subset_univ O)).trans (by rw [this]; exact bot_le)
  set c : ℝ≥0∞ := ENNReal.ofReal (η.iota q) with hcdef
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hι).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdense : Dense {k : ℝ | η.Ik q k O ≤ g} := Measure.dense_of_ae hae
  obtain ⟨ks, hks, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense k)
  have hw : Tendsto (fun n => η.IkP hc hqH hq0 hι (ks n)) atTop
      (𝓝 (η.IkP hc hqH hq0 hι k)) :=
    ((η.continuous_IkP hc hqH hq0 hι).tendsto k).comp hlim
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hO
  have hval : ∀ k' : ℝ, ((η.IkP hc hqH hq0 hι k' : ProbabilityMeasure ℝ) : Measure ℝ) O
      = c⁻¹ * η.Ik q k' O := by
    intro k'
    show (c⁻¹ • η.Ik q k') O = _
    rw [Measure.smul_apply, smul_eq_mul]
  have hle : liminf
      (fun n => ((η.IkP hc hqH hq0 hι (ks n) : ProbabilityMeasure ℝ) : Measure ℝ) O)
      atTop ≤ c⁻¹ * g := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    rw [hval]
    exact mul_le_mul_right (hks n) _
  have h3 : c⁻¹ * η.Ik q k O ≤ c⁻¹ * g := by
    rw [← hval]; exact hport.trans hle
  have := mul_le_mul_right h3 c
  rwa [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul, one_mul] at this

end Bond

end Kpz.Setting
